module
public import TemporalFiber.TaggedWindows
public import TemporalFiber.LagIdentity
public import TemporalFiber.LiveForward
public import TemporalFiber.ArcCost
public import TemporalFiber.LivePropagation
public import TemporalFiber.ReversalDigits

@[expose] public section
noncomputable section
namespace TemporalFiber.LiveWork
open Finset Groups LiveForward Reversals
open scoped Classical

variable {A n : ℕ}

/-- Zero-size groups are absent from the adjacency-list computation. -/
def support (h : Counts A) := univ.filter fun g => 0 < h g

def bucket (h k u : Counts A) (g : ↥(support h)) : ArcCost.Group :=
  ⟨h g, min (u g) (h g), min (out h k g) (h g), min_le_right _ _, min_le_right _ _,
    (mem_filter.mp g.property).2⟩

def buckets (h k u : Counts A) :=
  (support h).attach.toList.map (bucket h k u)

theorem bucket_rows (h k u : Counts A) :
    ArcCost.rows (buckets h k u) = ∑ g, h g := by
  rw [ArcCost.rows,buckets,List.map_map,sum_map_toList]
  change ∑ g ∈ (support h).attach, h g.val = _
  rw [sum_attach]
  exact sum_subset (filter_subset _ _) (by
    intro g _ hg
    simp [support] at hg
    exact hg)

theorem out_le {h k : Counts A} (hk : ∀ g, k g ≤ h g) (g : Group A) :
    out h k g ≤ h g := by
  unfold out
  split
  · exact Nat.sub_le _ _
  · exact hk g

/-- On actual edges both minima in the total bucket constructor are exact.
Dropping empty groups leaves the local convolution polynomial unchanged. -/
theorem bucket_factor {h k u : Counts A} (hk : ∀ g, k g ≤ h g) (hu : ∀ g, u g ≤ h g) :
    ArcCost.kernel (buckets h k u) = Reversals.factor h k u := by
  rw [ArcCost.kernel,buckets,List.map_map,prod_map_toList]
  let f := fun g => Windows.B (h g) (u g) (out h k g)
  calc
    _ = ∏ g ∈ (support h).attach, f g.val := by
      apply prod_congr rfl
      intro g _
      simp only [Function.comp_apply,bucket,ArcCost.factor,min_eq_left (hu _),
        min_eq_left (out_le hk _),f]
    _ = ∏ g ∈ support h, f g := prod_attach _ _
    _ = _ := by
      unfold Reversals.factor
      apply prod_subset (filter_subset _ _)
      intro g _ hg
      simp at hg
      have eu : u g = 0 := Nat.eq_zero_of_le_zero ((hu g).trans_eq hg)
      have ev : out h k g = 0 := Nat.eq_zero_of_le_zero ((out_le hk g).trans_eq hg)
      simp [f,hg,eu,ev,Windows.B,Windows.ways]

variable (tail bs : List Block) (s : State n A) (b c : Block)

theorem edge_rows {e : Arc A} (he : e ∈ edges tail bs s b) :
    ∑ g, e.1 g = n := by
  obtain ⟨p,hp⟩ := ((edges_iff tail bs s b e).mp he).2
  rw [← hp]
  exact (Reversals.partition _ univ).trans (by simp)

def marks (bs : List Block) (b : Block) (e : Arc A) :=
  history (!bs.isEmpty) b.L e.1 e.2

theorem marks_le {e : Arc A} (he : e ∈ edges tail bs s b) :
    ∀ g, marks bs b e g ≤ dest b e g := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  let z := snoc tail b bs s p.val
  let r := headState (b::tail) bs s z.1
  intro g
  have h := allocation_le (advance r z.2.val b.L)
    (remember (!bs.isEmpty) b.L (flips r z.2.val)) g
  rw [history_eq,hist_advance] at h
  exact h

theorem pair_factor {e f : Arc A} (hp : (e,f) ∈ pairs tail bs s b c) :
    ArcCost.kernel (buckets f.1 f.2 (marks bs b e)) =
      Reversals.factor f.1 f.2 (marks bs b e) := by
  obtain ⟨he,hf,eq⟩ := (mem_pairs tail bs s b c e f).mp hp
  apply bucket_factor (allowed_of_mem _ _ _ _ hf).1.2.1
  rw [← eq]
  exact marks_le _ _ _ _ he


/-- A level stores the arcs entering the current block, and the adjacency
list for the transition to the next one. Empty levels have no work items. -/
structure Level (A : ℕ) where
  index : ℕ
  block : Block
  arcs : Finset (Arc A)
  links : Finset (Arc A × Arc A)

def level (bs : List Block) (s : State n A) (b : Block) (tail : List Block) : Level A :=
  ⟨bs.length,b,edges tail bs s b,match tail with
    | [] => ∅
    | c :: cs => pairs cs bs s b c⟩

def levels (s : State n A) : List Block → List Block → List (Level A)
  | _, [] => []
  | pre, a::post => level pre s a post :: levels s (pre ++ [a]) post

theorem indices :
    (levels s bs tail).map Level.index = List.range' bs.length tail.length := by
  induction tail generalizing bs with
  | nil => rfl
  | cons a post ih => simp [levels,level,ih,List.range']

theorem distinct_levels : ((levels s bs tail).map Level.index).Nodup := by
  rw [indices]
  exact List.nodup_range'

def arcCharge (n T : ℕ) (e : Arc A) :=
  (n+1)^2 + (buckets e.1 e.2 (fun _ => 0)).length + (n*T+1) + 1

def pairCharge (n T : ℕ) (l : Level A) (p : Arc A × Arc A) :=
  let u := history (decide (l.index ≠ 0)) l.block.L p.1.1 p.1.2
  let gs := buckets p.2.1 p.2.2 u
  (gs.map (fun g => g.v+1 + (n*T+1)^2 + 1)).sum + (n*T+1) + 1

def charges (n T : ℕ) (l : Level A) := l.arcs.toList.map (arcCharge n T)
def joins (n T : ℕ) (l : Level A) := l.links.toList.map (pairCharge n T l)

theorem visit_arcs (l : Level A) (T : ℕ) :
    l.arcs.toList.Nodup ∧ (charges n T l).length = l.arcs.card :=
  ⟨l.arcs.nodup_toList,by simp [charges]⟩

theorem visit_pairs (l : Level A) (T : ℕ) :
    l.links.toList.Nodup ∧ (joins n T l).length = l.links.card :=
  ⟨l.links.nodup_toList,by simp [joins]⟩

theorem arc_limit (T : ℕ) (x : ℕ) (hx : x ∈ charges n T (level bs s b tail)) :
    x ≤ ArcCost.arcSlots n T := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have h : e ∈ edges tail bs s b := Finset.mem_toList.mp he
  exact ArcCost.arc_budget _ (by rw [bucket_rows,edge_rows _ _ _ _ h]) le_rfl

theorem pair_limit (T : ℕ) (x : ℕ) (hx : x ∈ joins n T (level bs s b tail)) :
    x ≤ ArcCost.pairSlots n T := by
  obtain ⟨⟨e,f⟩,hp,rfl⟩ := List.mem_map.mp hx
  cases tail with
  | nil => simp [level] at hp
  | cons c cs =>
    have h : (e,f) ∈ pairs cs bs s b c := Finset.mem_toList.mp hp
    have hf := ((mem_pairs cs bs s b c e f).mp h).2.1
    unfold pairCharge
    exact ArcCost.pair_budget _ (by rw [bucket_rows,edge_rows _ _ _ _ hf]) le_rfl


def arcCount (ls : List (Level A)) := (ls.map fun l => l.arcs.card).sum
def pairCount (ls : List (Level A)) := (ls.map fun l => l.links.card).sum

theorem arc_length (ls : List (Level A)) (T : ℕ) :
    (ls.flatMap (charges n T)).length = arcCount ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.length_append,ih,(visit_arcs (n := n) l T).2]
    rfl

theorem pair_length (ls : List (Level A)) (T : ℕ) :
    (ls.flatMap (joins n T)).length = pairCount ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.length_append,ih,(visit_pairs (n := n) l T).2]
    rfl

theorem level_limits (T : ℕ) (l : Level A) (hl : l ∈ levels s bs tail) :
    (∀ x ∈ charges n T l, x ≤ ArcCost.arcSlots n T) ∧
    (∀ x ∈ joins n T l, x ≤ ArcCost.pairSlots n T) := by
  induction tail generalizing bs with
  | nil => simp [levels] at hl
  | cons a post ih =>
    rw [levels,List.mem_cons] at hl
    rcases hl with rfl|h
    · exact ⟨arc_limit post bs s a T,pair_limit post bs s a T⟩
    · exact ih _ h

/-- Slot cost of the arc and adjacency passes, given the live graph.
The extra arc allowance includes the constant result on an empty graph. -/
def graphWork (n T : ℕ) (ls : List (Level A)) :=
  (ArcCost.arcSlots n T + (ls.flatMap (charges n T)).sum +
    (ls.flatMap (joins n T)).sum) * ArcCost.slot n T

theorem graph_bound (T : ℕ) :
    let ls := levels s bs tail
    graphWork n T ls ≤ ((arcCount ls + 1)*ArcCost.arcSlots n T +
      pairCount ls * ArcCost.pairSlots n T) * ArcCost.slot n T := by
  let ls := levels s bs tail
  have h := ArcCost.work (n := n) (T := T) (ls.flatMap (charges n T))
    (ls.flatMap (joins n T)) (by
      intro x hx
      obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hx
      exact (level_limits tail bs s T l hl).1 x hm) (by
      intro x hx
      obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hx
      exact (level_limits tail bs s T l hl).2 x hm)
  rw [arc_length,pair_length] at h
  exact h

def perItem (n T : ℕ) :=
  (ArcCost.arcSlots n T + ArcCost.pairSlots n T) * ArcCost.slot n T

theorem linear_work (T : ℕ) :
    let ls := levels s bs tail
    graphWork n T ls ≤ (1 + arcCount ls + pairCount ls) * perItem n T := by
  refine (graph_bound tail bs s T).trans ?_
  unfold perItem
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

theorem empty_counts (h : completions (bs ++ tail) (hist s) = 0) :
    arcCount (levels s bs tail) = 0 ∧ pairCount (levels s bs tail) = 0 := by
  induction tail generalizing bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a post ih =>
    have hn : completions ((bs ++ [a]) ++ post) (hist s) = 0 := by simpa using h
    obtain ⟨ha,hp⟩ := ih _ hn
    have zero : (edges post bs s a).card = 0 :=
      Nat.eq_zero_of_le_zero ((edges_bound post bs s a).trans_eq hn)
    have none : (level bs s a post).links.card = 0 := by
      cases post with
      | nil => rfl
      | cons c cs =>
        exact Nat.eq_zero_of_le_zero ((pairs_bound cs bs s a c).trans_eq (by simpa using hn))
    rw [levels]
    change (level bs s a post).arcs.card + arcCount _ = 0 ∧
      (level bs s a post).links.card + pairCount _ = 0
    rw [ha,hp,none]
    exact ⟨zero,rfl⟩


open Polynomial

def output :=
  let l := LivePropagation.forward Reversals.factor bs s
  ∑ k ∈ l.keys, l.mass k

theorem output_eq : output bs s = ReversalDigits.initial bs s := by
  rw [output,ReversalDigits.initial,dp_correct]
  exact LivePropagation.uni bs s

variable (hl : ∀ b ∈ bs, 0 < b.L)

def readDigit (j : ℕ) :=
  let N := completions bs (hist s)
  if N = 0 then 0 else ((output bs s).eval (N+1) / (N+1)^j) % (N+1)

include hl in
theorem read_correct (j : ℕ) :
    readDigit bs s j = #{v : Suffix bs s | windows ∅ (boundaries bs s false v) = j} := by
  unfold readDigit
  dsimp only
  split
  next hz =>
    have h := card_le_univ (univ.filter fun v : Suffix bs s =>
      windows ∅ (boundaries bs s false v) = j)
    rw [card_suffix,hz] at h
    exact (Nat.eq_zero_of_le_zero h).symm
  next hn =>
    rw [output_eq]
    exact ReversalDigits.frequency bs s hl (Nat.pos_of_ne_zero hn) j

include hl in
theorem zero_output (hz : completions bs (hist s) = 0) : output bs s = 0 :=
  (output_eq bs s).trans ((ReversalDigits.initial_empty bs s hl).mpr hz)

theorem eval_width (r : Suffix bs s → ℕ) (D : ℕ) (h : ∀ v, r v ≤ D) :
    let N := completions bs (hist s)
    ((Reversals.gen r).eval (N+1)).size ≤ (D+1)*(N+1).size := by
  rw [← card_suffix]
  dsimp only
  apply (ReversalWidth.digit_bound (D := D) (N := Fintype.card (Suffix bs s)) _).2
  simp only [Reversals.gen,eval_finsetSum,eval_pow,eval_X]
  exact (sum_le_sum (s := univ) (fun v _ =>
    Nat.pow_le_pow_right (Nat.succ_pos _) (h v))).trans (by simp)

include hl in
theorem output_width :
    let N := completions bs (hist s)
    ((output bs s).eval (N+1)).size ≤ (n*remaining bs+1)*(N+1).size := by
  rw [output_eq,ReversalDigits.initial,dp_correct]
  exact eval_width bs s _ _ (fun v => ReversalWidth.reversal_bound bs s v hl le_rfl)

/-- Use a uniform stride one larger than the bound on either count. -/
def packed (v : Suffix bs s) :=
  let r := JointReversals.counts bs s v
  r true + (n*remaining bs+1)*r false

include hl in
theorem count_sum (v : Suffix bs s) :
    JointReversals.counts bs s v true + JointReversals.counts bs s v false ≤ n*remaining bs := by
  rw [JointReversals.counts,JointReversals.windows_eq _ _ _ _ _ hl,
    JointReversals.diagonal_count]
  exact ReversalWidth.reversal_bound bs s v hl le_rfl

include hl in
theorem joint_width :
    let N := completions bs (hist s)
    ((Reversals.gen (packed bs s)).eval (N+1)).size ≤
      ((n*remaining bs+1)*(n*remaining bs)+1)*(N+1).size := by
  apply eval_width
  intro v
  have h := count_sum bs s hl v
  refine le_trans ?_ (Nat.mul_le_mul_left (n*remaining bs+1) h)
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _


def jointOutput :=
  let l := LivePropagation.forward JointReversals.factor bs s
  ∑ k ∈ l.keys, l.mass k

include hl in
theorem joint_eval (z : ℕ) :
    ((jointOutput bs s).eval (C (z^(n*remaining bs+1)))).eval z =
      (Reversals.gen (packed bs s)).eval z := by
  have h : jointOutput bs s = JointReversals.gen (JointReversals.counts bs s) :=
    LivePropagation.joint bs s hl
  rw [h]
  simp only [JointReversals.gen,JointReversals.mono,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,Reversals.gen,packed,pow_add,pow_mul]

include hl in
theorem unpack (v : Suffix bs s) :
    let d := n*remaining bs+1
    packed bs s v % d = JointReversals.counts bs s v true ∧
    packed bs s v / d = JointReversals.counts bs s v false := by
  have h := count_sum bs s hl v
  have ht : JointReversals.counts bs s v true < n*remaining bs + 1 := by omega
  simp only [packed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt ht,Nat.zero_add,and_self]

include hl in
theorem joint_digit (j : ℕ) (hn : 0 < completions bs (hist s)) :
    let z := completions bs (hist s) + 1
    (((jointOutput bs s).eval (C (z^(n*remaining bs+1)))).eval z / z^j) % z =
      #{v : Suffix bs s | packed bs s v = j} := by
  dsimp only
  rw [joint_eval bs s hl,ReversalDigits.digit hn,Reversals.coeff_gen]
  intro i
  rw [Reversals.coeff_gen,← card_suffix bs s]
  exact card_le_univ _


theorem prefix_le (past : Bool) (U : Finset (Fin n)) (v : Suffix (bs ++ tail) s) (d : Bool) :
    score tail bs s past U (cut tail bs s v).1 d ≤
      JointReversals.reversals (bs ++ tail) s past U v d := by
  induction bs generalizing s past U with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact Nat.add_le_add_left
      (ih (advance s v.1.val a.L) true (remember past a.L (flips s v.1.val)) v.2)
      (JointReversals.step s v.1.val U d)

def exponent (stride : ℕ) (p : Layer tail bs s) :=
  let r := score tail bs s false ∅ p.val
  r true + stride * r false

/-- At stride 1 this measures total reversals. A stride of nT+1 separates
the two orientations. Any partial merge is bounded by the full solution set. -/
theorem partial_width {K : Type} [DecidableEq K]
    (hlive : ∀ a ∈ bs ++ tail, 0 < a.L)
    (key : Layer tail bs s → K) (ps : Finset (Layer tail bs s)) (ks : Finset K)
    (stride : ℕ) (hs : 0 < stride) :
    let N := completions (bs ++ tail) (hist s)
    let D := stride * (n * remaining (bs ++ tail))
    let z := (∑ k ∈ ks, ReversalWidth.message key (exponent tail bs s stride) ps k).eval (N+1)
    z < (N+1)^(D+1) ∧ z.size ≤ (D+1)*(N+1).size := by
  have bd (p : Layer tail bs s) :
      exponent tail bs s stride p ≤ stride * (n * remaining (bs ++ tail)) := by
    obtain ⟨v,hv⟩ := (viable_iff tail bs s p.val).mp p.property
    have a := prefix_le tail bs s false ∅ v true
    have b := prefix_le tail bs s false ∅ v false
    rw [hv] at a b
    have h := ReversalWidth.reversal_bound (bs ++ tail) s v hlive le_rfl
    rw [← JointReversals.diagonal_count] at h
    refine le_trans ?_ (Nat.mul_le_mul_left stride ((Nat.add_le_add a b).trans h))
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hs) _
  rw [← card_suffix]
  exact ReversalWidth.digit_bound
    (ReversalWidth.eval_bound (live tail bs s) key _ bd ps ks _ (Nat.succ_pos _))

end TemporalFiber.LiveWork

namespace TemporalFiber.LiveWork
open Finset Polynomial
open scoped Classical

/-- Little-endian digits. One division with remainder per output slot,
including zero padding. The charge uses the current dividend width. -/
def scan (b : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, _ => ([],0)
  | k+1, x =>
    let rest := scan b k (x / b)
    (x % b :: rest.1, 32 * (x.size + b.size + 1)^2 + rest.2)

theorem scan_length (b k x : ℕ) : (scan b k x).1.length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [scan,ih]

theorem scan_at (b k x i : ℕ) (hi : i < k) :
    (scan b k x).1[i]? = some (x / b^i % b) := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [scan]
    | succ i =>
      simp only [scan,List.getElem?_cons_succ]
      rw [ih _ _ (by omega),Nat.div_div_eq_div_mul,pow_succ']

theorem scan_cost (b k x w : ℕ) (hx : x.size ≤ w) :
    (scan b k x).2 ≤ k * (32 * (w + b.size + 1)^2) := by
  induction k generalizing x with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,Nat.succ_mul k,add_comm (k * _)]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (ih _ ((Nat.size_le_size (Nat.div_le_self _ _)).trans hx))

def jointDegree (n T : ℕ) := n*T + (n*T+1)*(n*T)

theorem gen_width {ι : Type} [Fintype ι] (r : ι → ℕ) (d : ℕ) (hd : ∀ i, r i ≤ d) :
    let N := Fintype.card ι
    ((Reversals.gen r).eval (N+1)).size ≤ (d+1)*(N+1).size := by
  dsimp only
  apply (ReversalWidth.digit_bound (D := d) (N := Fintype.card ι) _).2
  simp only [Reversals.gen,eval_finsetSum,eval_pow,eval_X]
  exact (sum_le_sum (s := univ) (fun i _ =>
    Nat.pow_le_pow_right (Nat.succ_pos _) (hd i))).trans (by simp)

namespace Tagged
open EndpointPanels EndpointPins Blocks TaggedWindows
open Preprocess (m reduced)
open ReversalCode (count)
variable {n T k : ℕ} (M : Margins n T) (h : 0 < T) (a z : Pin n)
  (L : Layout T (k+1)) (D : Margins (m M) (k+1))

def N := F a z M L D (rows M)
def packedValue := (JointDecode.subst (ReversalCode.U M) (polynomial M a z L D)).eval
  (N M a z L D + 1)
def totalValue := ((polynomial M a z L D).eval X).eval (N M a z L D + 1)

theorem card : Fintype.card (Path M a z L D) = N M a z L D :=
  TaggedGroups.card_suffix _ _

variable (hm : Matches L (reduced M) D) (hp : Pass a z M h L)
include hm hp

theorem base_width : (N M a z L D + 1).size ≤ n*T + 2 := by
  have hc : N M a z L D ≤ 2^(n*T) := by
    rw [← card,Fintype.card_congr (original M h a z L D hm hp)]
    have e := Fintype.card_le_of_injective (fun x : Input M h a z => x.val)
      Subtype.val_injective
    simpa [Panel,Word,Fintype.card_fun,← pow_mul,Nat.mul_comm] using e
  apply ArcCost.width (b := n*T+1)
  rw [pow_succ]
  have := Nat.two_pow_pos (n*T)
  omega

theorem packed_width :
    (packedValue M a z L D).size ≤ (jointDegree n T + 1)*(N M a z L D + 1).size := by
  rw [packedValue,polynomial_eq M h a z L D hm hp,substitution,← card]
  apply gen_width
  intro v
  rw [encoded,tally_eq M h a z L D hm hp,tally_eq M h a z L D hm hp]
  exact ReversalCode.code_bound (original M h a z L D hm hp v).property.1

theorem total_width :
    (totalValue M a z L D).size ≤ (n*T+1)*(N M a z L D + 1).size := by
  rw [totalValue,polynomial_eq M h a z L D hm hp,← card]
  have e : (JointReversals.gen (tally M a z L D)).eval X =
      Reversals.gen (fun v => tally M a z L D v true + tally M a z L D v false) := by
    simp only [JointReversals.gen,Reversals.gen,JointReversals.mono,eval_finsetSum,
      eval_mul,eval_C,eval_pow,eval_X,← pow_add]
  rw [e]
  apply gen_width
  intro v
  rw [tally_eq M h a z L D hm hp,tally_eq M h a z L D hm hp,← LagIdentity.reversal_counts]
  exact (LagIdentity.reversal_bound _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

omit hm hp in
def digits := scan (N M a z L D + 1) (jointDegree n T + 1) (packedValue M a z L D)

omit hm hp in
def totals := scan (N M a z L D + 1) (n*T + 1) (totalValue M a z L D)

omit hm hp in
def readCost (n T d : ℕ) :=
  (d+1) * (32 * ((d+1)*(n*T+2) + (n*T+2) + 1)^2)

omit hm hp in
theorem charge {b x d : ℕ} (hb : b.size ≤ n*T+2) (hx : x.size ≤ (d+1)*b.size) :
    (scan b (d+1) x).2 ≤ readCost n T d := by
  apply (scan_cost b (d+1) x _ hx).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hb) hb) _) _))

theorem read_bound :
    (digits M a z L D).2 + (totals M a z L D).2 ≤
      readCost n T (jointDegree n T) + readCost n T (n*T) :=
  Nat.add_le_add
    (charge (base_width M h a z L D hm hp) (packed_width M h a z L D hm hp))
    (charge (base_width M h a z L D hm hp) (total_width M h a z L D hm hp))

omit hm hp in
def lookup (i j : ℕ) :=
  if Pass a z M h L ∧ i ≤ ReversalCode.U M then
    ((digits M a z L D).1[ReversalCode.code (ReversalCode.U M) i j]?).getD 0
  else 0

omit hp in
theorem lookup_eq (i j : ℕ) :
    lookup M h a z L D i j =
      #{P : Input M h a z | count P.val true = i ∧ count P.val false = j} := by
  unfold lookup
  split
  · next ok =>
    by_cases hi : ReversalCode.code (ReversalCode.U M) i j < jointDegree n T + 1
    · rw [← runJoint_eq M h a z L D hm,runJoint,ite_eq_left ok.1,digits,scan_at _ _ _ _ hi]
      simp only [JointDecode.read,ite_eq_left ok.2]
      rfl
    rw [List.getElem?_eq_none (by rw [digits,scan_length]; omega)]
    change 0 = _
    symm
    rw [card_eq_zero,filter_eq_empty_iff]
    intro P _ hP
    have e := ReversalCode.code_bound P.property.1
    rw [hP.1,hP.2] at e
    exact hi (Nat.lt_succ_of_le e)
  · next bad =>
    rw [← runJoint_eq M h a z L D hm,runJoint]
    split
    · next ok => simp [JointDecode.read,show ¬ i ≤ ReversalCode.U M from fun hi => bad ⟨ok,hi⟩]
    · rfl

omit hm hp in
theorem digit_eq {P : ℕ[X]} {b : ℕ} (hb : ∀ i, P.coeff i ≤ b) (j : ℕ) :
    P.eval (b+1) / (b+1)^j % (b+1) = P.coeff j := by
  by_cases h0 : b = 0
  · subst b
    simp [ReversalDigits.empty hb]
  exact ReversalDigits.digit (Nat.pos_of_ne_zero h0) hb j

omit hm hp in
def lookupTotal (j : ℕ) :=
  if Pass a z M h L then ((totals M a z L D).1[j]?).getD 0 else 0

omit hp in
theorem lookupTotal_eq (j : ℕ) :
    lookupTotal M h a z L D j =
      #{P : Input M h a z | count P.val true + count P.val false = j} := by
  unfold lookupTotal
  split
  · next ok =>
    by_cases hj : j < n*T + 1
    · have e (i : ℕ) : ((polynomial M a z L D).eval X).coeff i =
          #{P : Input M h a z | count P.val true + count P.val false = i} := by
        simpa only [runTotal,ite_eq_left ok] using runTotal_eq M h a z L D hm i
      have hb (i : ℕ) : ((polynomial M a z L D).eval X).coeff i ≤ N M a z L D := by
        rw [e,← card,Fintype.card_congr (original M h a z L D hm ok)]
        exact card_le_univ _
      rw [totals,scan_at _ _ _ _ hj,totalValue,digit_eq hb,e]
      rfl
    rw [List.getElem?_eq_none (by rw [totals,scan_length]; omega)]
    change 0 = _
    symm
    rw [card_eq_zero,filter_eq_empty_iff]
    intro P _ hP
    rw [← LagIdentity.reversal_counts] at hP
    exact hj (Nat.lt_succ_of_le (hP ▸ (LagIdentity.reversal_bound P.val).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
  · next bad => rw [← runTotal_eq M h a z L D hm,runTotal,ite_eq_right bad]

end Tagged
end TemporalFiber.LiveWork

namespace TemporalFiber.LiveWork
open Groups Polynomial
open scoped Classical
variable {n A : ℕ} (bs : List Block) (s : State n A)

theorem rank_width (hl : ∀ b ∈ bs, 0 < b.L) :
    (completions bs (hist s) + 1).size ≤ n * remaining bs + 2 := by
  have hlen : bs.length ≤ remaining bs := by
    induction bs with
    | nil => exact le_rfl
    | cons b bs ih =>
      have h := ih (fun c hc => hl c (by simp [hc]))
      have hb := hl b (by simp)
      simp only [remaining,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  have he (v : Suffix bs s) : ∃ P : Panel n bs.length,
      EndpointPanels.cols P = columns bs s v :=
    EndpointPanels.cols_onto _ (EndpointPanels.fits_length _ _ _ (columns_fit bs s v).1)
  choose P hP using he
  have hi : Function.Injective P := by
    intro v w e
    apply (columnEquiv bs s).injective
    apply Subtype.ext
    exact (hP v).symm.trans ((congrArg EndpointPanels.cols e).trans (hP w))
  have hc : completions bs (hist s) ≤ 2^(n*remaining bs) := by
    rw [← card_suffix]
    refine (Fintype.card_le_of_injective P hi).trans ?_
    have e : Fintype.card (Panel n bs.length) = 2^(n*bs.length) := by
      simp [Panel,Word,← pow_mul,Nat.mul_comm]
    rw [e]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hlen)
  apply ArcCost.width (b := n * remaining bs + 1)
  rw [pow_succ]
  have := Nat.two_pow_pos (n * remaining bs)
  omega

def extended (n T : ℕ) := (n*T+1)*T

theorem extended_slots (n T : ℕ) : n * extended n T = (n*T+1)*(n*T) := by
  unfold extended
  rw [Nat.mul_left_comm]

def scanBoth :=
  let T := remaining bs
  let b := completions bs (hist s) + 1
  (scan b (n*T+1) ((output bs s).eval b),
   scan b ((n*T+1)*(n*T)+1) (((jointOutput bs s).eval (C (b^(n*T+1)))).eval b))

def readBoth (n T : ℕ) :=
  Tagged.readCost n T (n*T) + Tagged.readCost n T ((n*T+1)*(n*T))

theorem both_bound (hl : ∀ b ∈ bs, 0 < b.L) :
    (scanBoth bs s).1.2 + (scanBoth bs s).2.2 ≤ readBoth n (remaining bs) := by
  simp only [scanBoth,joint_eval bs s hl]
  have hb := rank_width bs s hl
  exact Nat.add_le_add (Tagged.charge hb (output_width bs s hl))
    (Tagged.charge hb (joint_width bs s hl))

def fullWork :=
  let ls := levels s [] bs
  let T := remaining bs
  graphWork n T ls + graphWork n (extended n T) ls +
    ((scanBoth bs s).1.2 + (scanBoth bs s).2.2)

theorem full_bound (hl : ∀ b ∈ bs, 0 < b.L) :
    let ls := levels s [] bs
    let T := remaining bs
    fullWork bs s ≤ (1 + arcCount ls + pairCount ls) *
      (perItem n T + perItem n (extended n T) + readBoth n T) := by
  dsimp only [fullWork]
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (linear_work bs [] s _) (linear_work bs [] s _))
    ((both_bound bs s hl).trans (Nat.le_mul_of_pos_left _ (by omega)))

end TemporalFiber.LiveWork

namespace TemporalFiber.TaggedWork
open Finset TaggedGroups TaggedWindows.Propagation
open Groups (Block)
open JointReversals (Poly liftBit)
open scoped Classical
variable {A n : ℕ}

abbrev Edge (A : ℕ) := Counts A × Counts A
abbrev Frontier (A : ℕ) := Layer A Poly

def edge {b : Block} {bs : List Block} (e : Arc A b bs) : Edge A :=
  (e.1.1,digits e.2)

def head (p : Bool) (b : Block) (e : Edge A) : Key A :=
  (nextHist e.1 e.2 b.L,history p b.L e.1 e.2)

def edges (p : Bool) (b : Block) (bs : List Block) (l : Frontier A) :=
  (arcs p b bs l).image edge

def pairs (p : Bool) (b : Block) (es fs : Finset (Edge A)) :=
  (es ×ˢ fs).filter fun ef => (head p b ef.1).1 = ef.2.1

theorem next_keys (p : Bool) (b : Block) (bs : List Block) (l : Frontier A) :
    (push factor p b bs l).keys = (edges p b bs l).image (head p b) := by
  rw [edges,image_image]
  rfl

/-- An element of the next merged frontier can be charged to an actual
ordered pair. Conversely every compatible pair gives such a transfer. -/
theorem transfers (p : Bool) (b c : Block) (bs : List Block) (l : Frontier A) :
    let next := push factor p b (c::bs) l
    (pairs p b (edges p b (c::bs) l) (edges true c bs next)).image
        (fun ef => (head p b ef.1,ef.2)) =
      (arcs true c bs next).image (fun v => (v.1,edge v)) := by
  intro next
  have he : next.keys = _ := next_keys p b (c::bs) l
  ext t
  constructor
  · intro h
    obtain ⟨⟨e,f⟩,hef,rfl⟩ := mem_image.mp h
    obtain ⟨hm,eq⟩ := mem_filter.mp hef
    obtain ⟨ha,hf⟩ := mem_product.mp hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    have hx : head p b e ∈ next.keys := by rw [he]; exact mem_image_of_mem _ ha
    have h1 : (head p b e).1 = v.1.1 := eq
    obtain ⟨⟨h0,u⟩,k⟩ := v
    change (head p b e).1 = h0 at h1
    subst h0
    exact mem_image.mpr ⟨⟨head p b e,k⟩,mem_sigma.mpr ⟨hx,(mem_sigma.mp hv).2⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have hx : v.1 ∈ next.keys := (mem_sigma.mp hv).1
    rw [he] at hx
    obtain ⟨e,ha,eq⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(e,edge v),mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,mem_image_of_mem _ hv⟩,by change (head p b e).1 = v.1.1; rw [eq]⟩,
      Prod.ext eq rfl⟩

def Good (n : ℕ) (l : Frontier A) :=
  ∀ x ∈ l.keys, ∃ (s : State n A) (U : Finset (Fin n)), x = (hist s,allocation s U)

theorem good_seed (bs : List Block) (s : State n A) : Good n (seed bs s) := by
  intro x hx
  simp only [seed] at hx
  split at hx
  · exact ⟨s,∅,mem_singleton.mp hx⟩
  · simp at hx

theorem good_push {l : Frontier A} (hl : Good n l) (p : Bool) (b : Block) (bs : List Block) :
    Good n (push factor p b bs l) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨s,U,hs⟩ := hl e.1 (mem_sigma.mp he).1
  have hh : e.1.1 = hist s := congrArg Prod.fst hs
  obtain ⟨S,hS⟩ := exists_choice s (digits e.2) (by rw [← hh]; exact e.2.property.1)
  refine ⟨advance s S b.L,Reversals.remember p b.L (flips s S),?_⟩
  rw [hist_advance,history_eq,hS,← hh]
  rfl

def Sized (n : ℕ) (es : Finset (Edge A)) :=
  ∀ e ∈ es, (∑ g, e.1 g) = n ∧ ∀ g, e.2 g ≤ e.1 g

theorem sized {l : Frontier A} (hl : Good n l) (p : Bool) (b : Block) (bs : List Block) :
    Sized n (edges p b bs l) := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  obtain ⟨s,U,hs⟩ := hl v.1 (mem_sigma.mp hv).1
  refine ⟨?_,v.2.property.1⟩
  change ∑ g, v.1.1 g = n
  rw [hs]
  exact (TaggedWindows.Propagation.partition s univ).trans (by simp)

def support (h : Counts A) := univ.filter fun g => 0 < h g
def bucket (h k u : Counts A) (g : ↥(support h)) : ArcCost.Group :=
  ⟨h g,min (u g) (h g),min (out h k g) (h g),min_le_right _ _,min_le_right _ _,
    (mem_filter.mp g.property).2⟩

def buckets (h k u : Counts A) :=
  (support h).attach.toList.map (bucket h k u)

theorem rows (h k u : Counts A) :
    ArcCost.rows (buckets h k u) = ∑ g, h g := by
  rw [ArcCost.rows,buckets,List.map_map,sum_map_toList]
  change ∑ g ∈ (support h).attach, h g.val = _
  rw [sum_attach]
  exact sum_subset (filter_subset _ _) (by intro g _ hg; simpa [support] using hg)

theorem local_product {h k u : Counts A} (hk : ∀ g, k g ≤ h g) (hu : ∀ g, u g ≤ h g) :
    (∏ g ∈ (support h).attach, liftBit g.val.1.2 (ArcCost.factor (bucket h k u g))) =
      factor h k u := by
  have hv (g) : out h k g ≤ h g := by unfold out; split; exact Nat.sub_le _ _; exact hk g
  let f := fun g : TaggedGroups.Group A => liftBit g.1.2 (Windows.B (h g) (u g) (out h k g))
  calc
    _ = ∏ g ∈ (support h).attach, f g.val := by
      apply prod_congr rfl
      intro g _
      simp only [bucket,ArcCost.factor,min_eq_left (hu _),min_eq_left (hv _),f]
    _ = ∏ g ∈ support h, f g := prod_attach _ _
    _ = _ := by
      unfold factor
      apply prod_subset (filter_subset _ _)
      intro g _ hg
      simp at hg
      have eu := Nat.eq_zero_of_le_zero ((hu g).trans_eq hg)
      have ev := Nat.eq_zero_of_le_zero ((hv g).trans_eq hg)
      simp [f,hg,eu,ev,Windows.B,Windows.ways]

structure Level (A : ℕ) where
  past : Bool
  block : Block
  es : Finset (Edge A)
  links : Finset (Edge A × Edge A)

def level (p : Bool) (b : Block) (bs : List Block) (l : Frontier A) : Level A :=
  let es := edges p b bs l
  ⟨p,b,es,match bs with
    | [] => ∅
    | c::cs => pairs p b es (edges true c cs (push factor p b bs l))⟩

def levels : List Block → Bool → Frontier A → List (Level A)
  | [], _, _ => []
  | b::bs, p, l => level p b bs l :: levels bs true (push factor p b bs l)

def marks (r : Level A) (e : Edge A) := (head r.past r.block e).2

def ValidLevel (n : ℕ) (r : Level A) :=
  Sized n r.es ∧ ∀ ef ∈ r.links,
    (∑ g, ef.2.1 g) = n ∧ (∀ g, ef.2.2 g ≤ ef.2.1 g) ∧
      ∀ g, marks r ef.1 g ≤ ef.2.1 g

theorem valid (bs : List Block) (p : Bool) (l : Frontier A) (hl : Good n l)
    (r : Level A) (hr : r ∈ levels bs p l) : ValidLevel n r := by
  induction bs generalizing p l with
  | nil => simp [levels] at hr
  | cons b bs ih =>
    rw [levels,List.mem_cons] at hr
    rcases hr with rfl|hr
    · refine ⟨sized hl _ _ _,?_⟩
      intro ef hef
      cases bs with
      | nil => simp [level] at hef
      | cons c cs =>
        have hn := good_push hl p b (c::cs)
        obtain ⟨hmem,eq⟩ := mem_filter.mp hef
        obtain ⟨he,hf⟩ := mem_product.mp hmem
        have h := sized hn true c cs ef.2 hf
        refine ⟨h.1,h.2,?_⟩
        have hx : head p b ef.1 ∈ (push factor p b (c::cs) l).keys := by
          rw [next_keys]
          exact mem_image_of_mem _ he
        obtain ⟨s,U,hs⟩ := hn _ hx
        change ∀ g, (head p b ef.1).2 g ≤ ef.2.1 g
        rw [← eq,hs]
        exact allocation_le s U
    · exact ih _ _ (good_push hl p b bs) hr

theorem factor_link {r : Level A} (hr : ValidLevel n r) {ef : Edge A × Edge A}
    (he : ef ∈ r.links) :
    (∏ g ∈ (support ef.2.1).attach, liftBit g.val.1.2
      (ArcCost.factor (bucket ef.2.1 ef.2.2 (marks r ef.1) g))) =
      factor ef.2.1 ef.2.2 (marks r ef.1) :=
  local_product (hr.2 ef he).2.1 (hr.2 ef he).2.2

def edgeSlots (n T : ℕ) (e : Edge A) :=
  (n+1)^2 + (buckets e.1 e.2 (fun _ => 0)).length + (n*T+1) + 1

def linkSlots (n T : ℕ) (r : Level A) (ef : Edge A × Edge A) :=
  let gs := buckets ef.2.1 ef.2.2 (marks r ef.1)
  (gs.map (fun g => g.v+1 + (n*T+1)^2 + 1)).sum + (n*T+1) + 1

def cost (n T : ℕ) (r : Level A) :=
  ((∑ e ∈ r.es, edgeSlots n T e) + ∑ ef ∈ r.links, linkSlots n T r ef) * ArcCost.slot n T

theorem cost_bound {r : Level A} {m : ℕ} (hr : ValidLevel m r) (hm : m ≤ n) (T : ℕ) :
    cost n T r ≤ (r.es.card + r.links.card) * LiveWork.perItem n T := by
  unfold cost LiveWork.perItem
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.add_mul r.es.card]
  apply Nat.add_le_add
  · rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    exact (ArcCost.arc_budget _ (by rw [rows,(hr.1 e he).1]; exact hm) le_rfl).trans
      (Nat.le_add_right _ _)
  · rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro ef he
    exact (ArcCost.pair_budget _ (by rw [rows,(hr.2 ef he).1]; exact hm) le_rfl).trans
      (Nat.le_add_left _ _)

def items (ls : List (Level A)) := (ls.map fun r => r.es.card + r.links.card).sum
def work (n T : ℕ) (ls : List (Level A)) := (ls.map (cost n T)).sum

theorem linear {m : ℕ} (hm : m ≤ n) (T : ℕ) (ls : List (Level A))
    (hl : ∀ r ∈ ls, ValidLevel m r) :
    work n T ls ≤ items ls * LiveWork.perItem n T := by
  induction ls with
  | nil => simp [work,items]
  | cons r ls ih =>
    simp only [List.forall_mem_cons] at hl
    simp only [work,items,List.map_cons,List.sum_cons]
    rw [Nat.add_mul]
    exact Nat.add_le_add (cost_bound hl.1 hm T) (ih hl.2)

theorem no_items (bs : List Block) (p : Bool) (l : Frontier A) (hl : l.keys = ∅) :
    items (levels bs p l) = 0 := by
  induction bs generalizing p l with
  | nil => rfl
  | cons b bs ih =>
    have he : edges p b bs l = ∅ := by simp [edges,arcs,hl]
    have hn : (push factor p b bs l).keys = ∅ := by simp [next_keys,he]
    have hp : (level p b bs l).links = ∅ := by
      cases bs <;> simp [level,he,pairs]
    rw [levels]
    change (edges p b bs l).card + (level p b bs l).links.card +
      items (levels bs true (push factor p b bs l)) = 0
    rw [he,hp,ih _ _ hn]
    simp

open EndpointPanels EndpointPins Blocks TaggedWindows
open Preprocess (m reduced)
open LiveWork (jointDegree extended perItem)
open LiveWork.Tagged (digits totals readCost lookup lookupTotal)
open ReversalCode (count)

variable {T k : ℕ} (M : Margins n T) (h : 0 < T) (a z : Pin n)
  (L : Layout T (k+1)) (D : Margins (m M) (k+1))

def graph :=
  let bs := problem a M L D
  levels bs false (seed bs (root a z M (TaggedWindows.rows M)))

theorem graph_valid (r) (hr : r ∈ graph M a z L D) : ValidLevel (m M) r :=
  valid _ _ _ (good_seed _ _) r hr

theorem empty_graph (hz : LiveWork.Tagged.N M a z L D = 0) :
    items (graph M a z L D) = 0 := by
  apply no_items
  unfold LiveWork.Tagged.N F at hz
  simp [seed,hz]

def wide (n T : ℕ) := T + extended n T

theorem wide_slots (n T : ℕ) : n * wide n T = jointDegree n T := by
  rw [wide,Nat.mul_add,LiveWork.extended_slots,jointDegree]

def budget (n T : ℕ) :=
  perItem n T + perItem n (wide n T) +
    (readCost n T (jointDegree n T) + readCost n T (n*T)) + 1

/-- Graph already supplied. A failed check or an empty solution set returns
the constant zero distribution without running either digit scan. -/
def expense :=
  if Pass a z M h L ∧ LiveWork.Tagged.N M a z L D ≠ 0 then
    let ls := graph M a z L D
    work n T ls + work n (wide n T) ls +
      ((digits M a z L D).2 + (totals M a z L D).2) + 1
  else 1

variable (hm : Matches L (reduced M) D)
include hm

theorem expense_bound :
    expense M h a z L D ≤ (1 + items (graph M a z L D)) * budget n T := by
  let ls := graph M a z L D
  have hm' : m M ≤ n := by
    simpa only [Preprocess.m,Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun i : {i // Preprocess.keep M i} => i.val)
        Subtype.val_injective)
  have hw (t : ℕ) : work n t ls ≤ items ls * perItem n t :=
    linear hm' t ls (graph_valid M a z L D)
  unfold expense budget
  split
  · next ok =>
    have he := LiveWork.Tagged.read_bound M h a z L D hm ok.1
    rw [Nat.add_mul,one_mul,Nat.mul_add (items _),Nat.mul_add (items _),
      Nat.mul_add (items _)]
    dsimp only [ls] at *
    have h1 := hw T
    have h2 := hw (wide n T)
    omega
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- Simultaneous correctness and cost for all endpoints and all digit queries. -/
theorem distribution_cost (i j : ℕ) :
    let empty := LiveWork.Tagged.N M a z L D = 0
    (if empty then 0 else lookup M h a z L D i j) =
      #{P : Input M h a z | count P.val true = i ∧ count P.val false = j} ∧
    (if empty then 0 else lookupTotal M h a z L D j) =
      #{P : Input M h a z | count P.val true + count P.val false = j} ∧
    expense M h a z L D ≤ (1 + items (graph M a z L D)) * budget n T := by
  dsimp only
  refine ⟨?_,?_,expense_bound M h a z L D hm⟩
  · by_cases hp : Pass a z M h L
    · split
      · next hz =>
        have he : Fintype.card (Input M h a z) = 0 := by
          rw [← Fintype.card_congr (original M h a z L D hm hp),LiveWork.Tagged.card,hz]
        exact (Nat.eq_zero_of_le_zero ((card_le_univ _).trans_eq he)).symm
      · exact LiveWork.Tagged.lookup_eq M h a z L D hm i j
    · rw [← LiveWork.Tagged.lookup_eq M h a z L D hm]
      simp [lookup,hp]
  · by_cases hp : Pass a z M h L
    · split
      · next hz =>
        have he : Fintype.card (Input M h a z) = 0 := by
          rw [← Fintype.card_congr (original M h a z L D hm hp),LiveWork.Tagged.card,hz]
        exact (Nat.eq_zero_of_le_zero ((card_le_univ _).trans_eq he)).symm
      · exact LiveWork.Tagged.lookupTotal_eq M h a z L D hm j
    · rw [← LiveWork.Tagged.lookupTotal_eq M h a z L D hm]
      simp [lookupTotal,hp]

end TemporalFiber.TaggedWork
