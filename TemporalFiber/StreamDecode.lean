module
public import TemporalFiber.GridRun
public import TemporalFiber.PrefixDecode
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace TemporalFiber.StreamDecode
noncomputable section
open PrefixDecode MinimumBox
open scoped Classical
variable {n T : ℕ} (M : Margins n T) (p : Costs.Pins n T)

def flat (X : Panel n T) (k : Fin (n*T)) :=
  X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem serial_eq (X : Panel n T) : serial X = List.ofFn (flat X) := by
  rw [List.ofFn_mul]
  unfold serial
  congr 2
  funext i
  congr 1
  funext j
  unfold flat
  have e : ∀ h, (⟨i.val*T+j.val,h⟩ : Fin (n*T)) = finProdFinEquiv (i,j) := by
    intro h
    apply Fin.ext
    change _ = j.val + T*i.val
    ac_rfl
  simp only [e,Equiv.symm_apply_apply]

/-- Intersect with the prefix, keeping the original restriction even at
already visited positions. -/
def tighten (s : Bits) : Costs.Pins n T := fun i j b =>
  p i j b ∧ ∀ h : (finProdFinEquiv (i,j)).val < s.length,
    b = s[(finProdFinEquiv (i,j)).val]

theorem pinned_iff (s : Bits) (hs : s.length ≤ n*T) (X : Panel n T) :
    RowDP.pinned M (tighten p s) X ↔ RowDP.pinned M p X ∧ s <+: serial X := by
  rw [serial_eq,List.prefix_iff_getElem?]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨hx,fun i j => (h i j).1⟩,?_⟩
    intro k hk
    have hb := hk.trans_le hs
    rw [List.getElem?_ofFn,dite_eq_left hb]
    obtain ⟨⟨i,j⟩,he⟩ := finProdFinEquiv.surjective (⟨k,hb⟩ : Fin (n*T))
    have ev := congrArg Fin.val he
    refine congrArg some ?_
    unfold flat
    rw [← he, Equiv.symm_apply_apply]
    simpa only [ev] using (h i j).2 (by rw [ev]; exact hk)
  · rintro ⟨⟨hx,h⟩,hp⟩
    refine ⟨hx,fun i j => ⟨h i j,fun hj => ?_⟩⟩
    have he := hp _ hj
    rw [List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,j)).isLt] at he
    simpa only [flat, Fin.eta, Equiv.symm_apply_apply, Option.some.injEq] using he

def recount (s : Bits) := GridRun.execute (Costs.targets M) M (greedy M).get (tighten p s)

def query : Query := fun s => if s.length ≤ n*T then (recount M p s).1 else 0

variable (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
include ht h total

theorem query_eq (s : Bits) :
    query M p s = counts (Costs.direct M ht h total p) serial s := by
  rw [counts_actual]
  unfold query
  split
  next hs =>
    unfold recount
    rw [(GridRun.greedy_bounds M (tighten p s) ht h total).1,← Fintype.card_subtype]
    let e := (Equiv.subtypeEquivRight (pinned_iff M p s hs)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (RowDP.pinned M p) (fun X => s <+: serial X)).symm
    exact (Nat.card_congr e).trans Nat.card_eq_fintype_card
  next hs =>
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hl := (Finset.mem_filter.mp hx).2.length_le
    exact hs (by simpa [serial_eq] using hl)

theorem root_eq : (recount M p []).1 = (Costs.direct M ht h total p).count := by
  simpa [query] using query_eq M p ht h total []

omit ht h total in
theorem serial_injective : Function.Injective (serial (n := n) (T := T)) := by
  intro X Y e
  rw [serial_eq,serial_eq] at e
  have he := List.ofFn_injective e
  funext i j
  simpa only [flat,Equiv.symm_apply_apply] using congrFun he (finProdFinEquiv (i,j))

open StreamCost

structure Run where
  output : Bits
  calls : ℕ
  cost : Cost

/-- Reuse the grid workspace after reading the left count. Prefix copying,
pin updates, rank comparison/subtraction and the output write use word charges. -/
def overhead (n T : ℕ) := 16*(n*T+1)*(word n T+1)*(word n T+1)

def step (n T : ℕ) (a : Cost) (b : Bool) (tail : Run) : Run :=
  ⟨b :: tail.output,tail.calls+1,
    ⟨a.time + overhead n T + tail.cost.time, max a.peak tail.cost.peak⟩⟩

def walk : ℕ → Bits → ℕ → Run
  | 0, _, _ => ⟨[],0,⟨0,0⟩⟩
  | k+1, s, i =>
    let leftCount := recount M p (s ++ [false])
    if i < leftCount.1 then step n T leftCount.2 false (walk k (s ++ [false]) i)
    else step n T leftCount.2 true (walk k (s ++ [true]) (i-leftCount.1))

def afterPrefix (s : Bits) : Query := fun t => query M p (s ++ t)
def perBit (n T : ℕ) := GridRun.timeFactor n T + overhead n T

omit ht total in
theorem volume_pos : 1 ≤ Gstar M := by
  obtain ⟨hr,_⟩ := Costs.limits M h _ (select_sublist proj (ordered M))
  exact (RowTableCost.capacity _ n hr).1

theorem walk_spec (k : ℕ) (s : Bits) (i : ℕ) (hs : s.length+k ≤ n*T) :
    let a := walk M p k s i
    a.output = decode k (afterPrefix M p s) i ∧ a.calls = k ∧
      a.cost.time ≤ k*(Gstar M * perBit n T) ∧ a.cost.peak ≤ GridRun.spaceBound n T := by
  induction k generalizing s i with
  | zero => simp [walk,decode]
  | succ k ih =>
    have eq : afterPrefix M p s [false] = (recount M p (s ++ [false])).1 := by
      unfold afterPrefix query
      rw [ite_eq_left (by simp; omega)]
    have ec (b : Bool) : child (afterPrefix M p s) b = afterPrefix M p (s ++ [b]) := by
      funext t; simp [child,afterPrefix]
    have ht' := (GridRun.greedy_bounds M (tighten p (s ++ [false])) ht h total).2
    have bound : (recount M p (s ++ [false])).2.time + overhead n T ≤ Gstar M * perBit n T := by
      rw [perBit,Nat.mul_add]
      exact Nat.add_le_add ht'.1 (Nat.le_mul_of_pos_left _ (volume_pos M h))
    dsimp only
    rw [walk,decode,eq]
    dsimp only
    split
    all_goals
      simp only [ec,step]
      refine ⟨congrArg _ (ih _ _ (by simp; omega)).1,?_,?_,?_⟩
      · exact congrArg Nat.succ (ih _ _ (by simp; omega)).2.1
      · rw [Nat.succ_mul,add_comm (k*_)]
        exact Nat.add_le_add bound (ih _ _ (by simp; omega)).2.2.1
      · exact max_le ht'.2 (ih _ _ (by simp; omega)).2.2.2

def count := (recount M p []).1

def ranking : Fin (count M p) ≃ {X // RowDP.pinned M p X} :=
  (finCongr (root_eq M p ht h total)).trans (Costs.direct M ht h total p).decode

theorem count_eq : count M p = Nat.card (Streaming.solutions M p) := by
  exact Nat.card_fin (count M p) |>.symm.trans (Nat.card_congr (ranking M p ht h total))

theorem empty_iff : count M p = 0 ↔ ¬ ∃ X, RowDP.pinned M p X := by
  let e := ranking M p ht h total
  constructor
  · rintro hz ⟨X,hx⟩
    have hi := (e.symm ⟨X,hx⟩).isLt
    omega
  · intro he
    by_contra hn
    exact he ⟨_,(e ⟨0,Nat.pos_of_ne_zero hn⟩).property⟩

/-- Live prefix/output, current and residual ranks, loop indices and pins.
The grid itself is released before each subsequent query. -/
def live (n T : ℕ) := 4*n*T + 8*word n T + 1

def run (i : ℕ) : Run :=
  let root := recount M p []
  let tail := if i < root.1 then walk M p (n*T) [] i else ⟨[],0,⟨0,0⟩⟩
  ⟨tail.output,tail.calls+1,
    ⟨root.2.time + overhead n T + tail.cost.time,
      max root.2.peak tail.cost.peak + live n T⟩⟩

def deterministic (M : Margins n T) := Gstar M * ((n*T+1)*perBit n T)
def workspace (n T : ℕ) := GridRun.spaceBound n T + live n T

theorem run_spec (i : ℕ) :
    let a := run M p i
    a.calls ≤ n*T+1 ∧ a.cost.time ≤ deterministic M ∧ a.cost.peak ≤ workspace n T ∧
    (∀ hi : i < count M p, a.calls = n*T+1 ∧
      a.output = serial (ranking M p ht h total ⟨i,hi⟩).val) ∧
    (count M p ≤ i → a.calls = 1 ∧ a.output = []) := by
  have hr := (GridRun.greedy_bounds M (tighten p []) ht h total).2
  have hb : (recount M p []).2.time + overhead n T ≤ Gstar M * perBit n T := by
    rw [perBit,Nat.mul_add]
    exact Nat.add_le_add hr.1 (Nat.le_mul_of_pos_left _ (volume_pos M h))
  have he : deterministic M = Gstar M * perBit n T + n*T*(Gstar M * perBit n T) := by
    unfold deterministic; ring
  simp only [run,count,he,workspace]
  split
  next hi =>
    obtain ⟨ho,hc,htime,hpeak⟩ := walk_spec M p ht h total (n*T) [] i (by simp)
    refine ⟨by rw [hc],Nat.add_le_add hb htime,Nat.add_le_add_right (max_le hr.2 hpeak) _,
      fun _ => ⟨by rw [hc],?_⟩,fun hn => False.elim (Nat.not_le.mpr hi hn)⟩
    have eq : afterPrefix M p [] = counts (Costs.direct M ht h total p) serial := by
      funext s; exact query_eq M p ht h total s
    rw [ho,eq]
    exact direct_correct M _ _ (Costs.sufficient M ht h total) p
      (finCongr (root_eq M p ht h total) ⟨i,hi⟩)
  next hi =>
    exact ⟨Nat.add_le_add_right (Nat.zero_le _) _,Nat.add_le_add hb (Nat.zero_le _),
      Nat.add_le_add_right (max_le hr.2 (Nat.zero_le _)) _,
      fun hv => False.elim (hi hv),fun _ => ⟨rfl,rfl⟩⟩

theorem count_bound : count M p ≤ 2^(n*T) :=
  Costs.panel_bound (ranking M p ht h total)

theorem ranked_output (i : Fin (count M p)) :
    (run M p i.val).output = serial (ranking M p ht h total i).val :=
  ((run_spec M p ht h total i.val).2.2.2.1 i.isLt).2

open UniformCost

/-- Probability contribution after exactly k rejected blocks, using the
actual output bits of the left-recount decoder. -/
def drawMass (out : Bits) (k : ℕ) : ℝ :=
  let N := count M p
  (1 - accept N)^k * ((Finset.univ.filter fun w : Word (width N) =>
    (draw N (encode N w)).map (fun i => (run M p i.val).output) = some out).card /
      (capacity N : ℝ))

theorem uniform (hn : 0 < count M p) (x : {X // RowDP.pinned M p X}) :
    HasSum (drawMass M p (serial x.val)) (1 / (count M p : ℝ)) := by
  let e := ranking M p ht h total
  have eq : drawMass M p (serial x.val) = mass e x := by
    funext k
    unfold drawMass mass
    dsimp only
    congr 4
    apply Finset.filter_congr
    intro w _
    cases draw (count M p) (encode (count M p) w) with
    | none => simp
    | some i =>
      simp only [Option.map_some,Option.some.injEq,ranked_output M p ht h total]
      exact ⟨fun he => Subtype.ext (serial_injective he),
        fun he => congrArg (fun y => serial (Subtype.val y)) he⟩
  rw [eq]
  exact one_draw hn e x

def meanTime : ℝ :=
  Costs.rankTime (count M p) +
    (∑ i : Fin (count M p), ((run M p i.val).cost.time : ℝ)) / (count M p : ℝ)

def drawFactor (n T : ℕ) := Costs.retryBound (n*T) + (n*T+1)*perBit n T

theorem expected_time (hn : 0 < count M p) :
    meanTime M p ≤ ((Gstar M * drawFactor n T : ℕ) : ℝ) := by
  have hr := (Costs.rank_bound (count_bound M p ht h total)).1
  have ha : (∑ i : Fin (count M p), ((run M p i.val).cost.time : ℝ)) ≤
      (deterministic M : ℝ) * count M p := by
    calc
      _ ≤ ∑ _ : Fin (count M p), (deterministic M : ℝ) :=
        Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (run_spec M p ht h total i.val).2.1
      _ = _ := by simp [mul_comm]
  rw [meanTime,drawFactor,Nat.mul_add,Nat.cast_add]
  exact add_le_add (hr.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (volume_pos M h))))
    ((div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < count M p)).mpr ha)

/-- Peak over any number of retries, keeping the output and rank registers. -/
def drawPeak (i : ℕ) (blocks : List (Fin (capacity (count M p)))) :=
  max (blocks.foldr (fun x m => max (x.val.size + (count M p).size) m) 0)
    (run M p i).cost.peak

theorem draw_space (i : ℕ) (blocks : List (Fin (capacity (count M p)))) :
    drawPeak M p i blocks ≤ max (n*T + (n*T+1)) (workspace n T) := by
  have hw := (Costs.rank_bound (count_bound M p ht h total)).2
  apply max_le_max _ (run_spec M p ht h total i).2.2.1
  induction blocks with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := UniformCost.workspace (count M p) x
    exact max_le (Nat.add_le_add (a.trans hw) (b.trans (Nat.add_le_add_right hw _))) ih


omit ht h total in
private theorem partition_bit (s x : Bits) (hl : s.length < x.length) :
    (if s <+: x then 1 else 0 : ℕ) =
    (if s ++ [false] <+: x then 1 else 0) + (if s ++ [true] <+: x then 1 else 0) := by
  induction s generalizing x with
  | nil =>
    cases x with
    | nil => simp at hl
    | cons a x => cases a <;> simp
  | cons a s ih =>
    cases x with
    | nil => simp at hl
    | cons b x =>
      by_cases he : a = b
      · subst b
        simpa using ih x (by simpa using hl)
      · simp [he]

theorem split_count (s : Bits) (hs : s.length < n*T) :
    query M p s = query M p (s ++ [false]) + query M p (s ++ [true]) := by
  simp only [query_eq M p ht h total,counts,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply partition_bit
  simpa [serial_eq] using hs

/-- The right subtree requires only subtraction. The residual rank fits
the selected subtree even if the other child is empty. -/
theorem residual (s : Bits) (hs : s.length < n*T) (i : ℕ) (hi : i < query M p s) :
    let a := (recount M p (s ++ [false])).1
    query M p (s ++ [true]) = query M p s - a ∧
    (if i < a then i else i-a) < query M p (s ++ [decide (a ≤ i)]) := by
  have e := split_count M p ht h total s hs
  have ha : query M p (s ++ [false]) = (recount M p (s ++ [false])).1 := by
    unfold query
    rw [ite_eq_left (by simp; omega)]
  dsimp only
  constructor
  · omega
  · split
    next hlt => rw [decide_eq_false (Nat.not_le.mpr hlt)]; omega
    next hge => rw [decide_eq_true (Nat.le_of_not_lt hge)]; omega

theorem count_only :
    (recount M p []).1 = Nat.card (Streaming.solutions M p) ∧
    (recount M p []).2.time ≤ Gstar M * GridRun.timeFactor n T ∧
    (recount M p []).2.peak ≤ GridRun.spaceBound n T :=
  ⟨count_eq M p ht h total,(GridRun.greedy_bounds M (tighten p []) ht h total).2⟩

omit ht h total in
theorem rank_series :
    HasSum (fun k : ℕ => if 1 < count M p then
      (1 - accept (count M p))^k * UniformCost.charge (count M p) else (0 : ℝ))
      (Costs.rankTime (count M p)) := by
  by_cases hn : 1 < count M p
  · simpa [Costs.rankTime,hn] using (PrefixDecode.expected_cost (by omega : 0 < count M p)).1
  · simp [Costs.rankTime,hn]

/-- Invariant at every recursive call, not an extra query in the decoder. -/
def InRange : ℕ → Bits → ℕ → Prop
  | 0,s,i => i < query M p s
  | k+1,s,i =>
    let a := (recount M p (s ++ [false])).1
    i < query M p s ∧
      if i < a then InRange k (s ++ [false]) i else InRange k (s ++ [true]) (i-a)

theorem in_range (k : ℕ) (s : Bits) (i : ℕ) (hs : s.length+k ≤ n*T)
    (hi : i < query M p s) : InRange M p k s i := by
  induction k generalizing s i with
  | zero => exact hi
  | succ k ih =>
    have hr := (residual M p ht h total s (by omega) i hi).2
    rw [InRange]
    refine ⟨hi,?_⟩
    split
    next hlt =>
      rw [ite_eq_left hlt,decide_eq_false (Nat.not_le.mpr hlt)] at hr
      exact ih _ _ (by simp; omega) hr
    next hge =>
      rw [ite_eq_right hge,decide_eq_true (Nat.le_of_not_lt hge)] at hr
      exact ih _ _ (by simp; omega) hr

theorem valid_path (i : Fin (count M p)) :
    InRange M p (n*T) [] i.val ∧
    (run M p i.val).calls = n*T+1 ∧
    (run M p i.val).output = serial (ranking M p ht h total i).val := by
  refine ⟨in_range M p ht h total _ _ _ (by simp) ?_,
    (run_spec M p ht h total i.val).2.2.2.1 i.isLt⟩
  simpa [query,count] using i.isLt

theorem conflict (i : Fin n) (j : Fin T) (hp : ∀ b, ¬p i j b) (k : ℕ) :
    count M p = 0 ∧ (run M p k).calls = 1 ∧ (run M p k).output = [] := by
  have hz : count M p = 0 := (empty_iff M p ht h total).mpr (by
    rintro ⟨X,hx⟩
    exact hp _ (hx.2 i j))
  exact ⟨hz,(run_spec M p ht h total k).2.2.2.2 (by omega)⟩

end
end TemporalFiber.StreamDecode
