module
public import TemporalFiber.Compressed
public import TemporalFiber.Streaming
public import TemporalFiber.Preprocess
public import TemporalFiber.SelectionCost
public import TemporalFiber.RowTableCost
public import TemporalFiber.SparseCost
public import TemporalFiber.StreamCost
public import TemporalFiber.DecodeCost
public import TemporalFiber.UniformCost

/-! Bit costs under the child modules' random-access, schoolbook arithmetic
and pivot contracts. Pins are constant-time predicates on the explicit sites.
Only compressed output is charged on the weighted scale. -/
@[expose] public section
namespace TemporalFiber.Costs
noncomputable section
open MinimumBox Finset
open scoped Classical
variable {n T : ℕ} (M : Margins n T)

def radices (s : List (Cell T)) := s.map (fun k => 1 + cost M k)
def targets (i : Fin (greedy M).length) := cost M ((greedy M).get i)

theorem ordered_unique : (ordered M).Nodup := by
  unfold ordered
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)

theorem limits (h : Local M) (s : List (Cell T)) (hs : s.Sublist (ordered M)) :
    (∀ r ∈ radices M s, 1 ≤ r ∧ r ≤ n+1) ∧ (radices M s).length ≤ 4*T := by
  constructor
  · intro r hr
    obtain ⟨⟨t,a,b⟩,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hl,hr,hs⟩ := h t
    cases a <;> cases b <;> simp [cost] <;> omega
  · have := hs.length_le
    simp [ordered, Cell, Boundary] at this
    simp only [radices,List.length_map]
    omega

theorem degree_bound (h : Local M) : Difference.degree (targets M) ≤ n*(T-1) := by
  have nd := (select_sublist proj (ordered M)).nodup (ordered_unique M)
  have hinj : Function.Injective (greedy M).get := List.nodup_iff_injective_get.mp nd
  calc
    _ = ∑ k ∈ univ.image (greedy M).get, cost M k :=
      (sum_image (fun _ _ _ _ e => hinj e)).symm
    _ ≤ ∑ k, cost M k := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have one (t : Boundary T) : (∑ p : Bool × Bool, cost M (t,p)) = n := by
        obtain ⟨hl,hr,hs⟩ := h t
        simp [Fintype.sum_prod_type, cost]
        omega
      simp [one, Boundary, Nat.mul_comm]

theorem grid_size : (Difference.grid (targets M)).card = Gstar M := by
  change (GridWidth.grid (targets M)).card = _
  rw [StreamCost.grid_card]
  simp only [targets, Nat.add_comm _ 1, Gstar, boxProd]
  rw [← Fin.prod_ofFn]
  have e := congrArg (List.map (fun x => 1 + cost M x)) (List.ofFn_get (greedy M))
  rw [List.map_ofFn] at e
  exact congrArg List.prod e

theorem sufficient (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j) :
    RowDP.Sufficient M (greedy M).get (targets M) := by
  apply RowDP.sufficient_of_span M _ _ (fun i => cell ((greedy M).get i)) _ total
  · intro i w
    rfl
  · exact fun i => target M h _
  · have eq : Set.range (fun i => cell ((greedy M).get i)) =
        cell '' {k | k ∈ greedy M} := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_iff_get]
      constructor
      · exact fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
    rw [eq, Set.image_image]
    exact (theorem_one M ht h).1

abbrev Pins (n T : ℕ) := Fin n → Fin T → Bool → Prop

def direct (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j) (p : Pins n T) :=
  RowDP.direct M _ _ (sufficient M ht h total) p

def streamed (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j) (p : Pins n T) :=
  Streaming.stream (targets M) M _ (sufficient M ht h total) p


theorem same_count (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
    (p : Pins n T) :
    Streaming.recount (targets M) (Streaming.words M p)
      (RowDP.spend (RowDP.tick (greedy M).get) none) = (direct M ht h total p).count := by
  exact Fin.equiv_iff_eq.mp ⟨(streamed M ht h total p).trans (direct M ht h total p).decode.symm⟩

theorem panel_bound {P : Panel n T → Prop} {N : ℕ} (e : Fin N ≃ {X // P X}) :
    N ≤ 2^(n*T) := by
  have b := Fintype.card_le_of_injective (fun i => (e i).val)
    (fun _ _ h => e.injective (Subtype.ext h))
  simpa [Panel, Word, Fintype.card_fun, ← pow_mul, Nat.mul_comm] using b

open RowTableCost in
theorem ordinary (h : Local M)
    (children : Fin (layers n T * Gstar M) → Finset Bool) :
    (∀ a ≤ layers n T * Gstar M, a.size ≤ width n T) ∧
    (∑ i, slot (greedy M).length (width n T) (children i).card) +
      (transfer (width n T) + width n T) ≤ budget n T * Gstar M ∧
    layers n T * Gstar M * (4 * width n T) + ((greedy M).length+12) * width n T ≤
      (layers n T * (4 * width n T) + (4*T+12) * width n T) * Gstar M := by
  obtain ⟨hr,hd⟩ := limits M h _ (select_sublist proj (ordered M))
  obtain ⟨hg,hp⟩ := capacity _ n hr
  simp only [radices,List.length_map] at hd
  exact ⟨fun _ ha => address_width ha hp (by simpa [radices] using hd),
    build_time hg hd _ (fun i => by simpa using card_le_univ (children i)), space hg hd⟩

open StreamCost in
theorem sequential (h : Local M) {k : ℕ} (hk : k ≤ n*T) :
    GridWidth.width n T (Difference.degree (targets M)) ≤ word n T ∧
    (run (pass n T (Gstar M)) (k+1)).time ≤
      Gstar M * ((n*T+1)*(pointTime n T + finishTime n T)) ∧
    (run (pass n T (Gstar M)) (k+1)).peak ≤ space n T := by
  obtain ⟨hr,hd⟩ := limits M h _ (select_sublist proj (ordered M))
  exact (stream_bounds _ hr hd (degree_bound M h) (Nat.succ_le_succ hk)).2

open DecodeCost in
theorem decode_bounds {N w : ℕ} (hn : N ≤ 2^(n*T)) (hw : n*T < w)
    (t : Tree (n*T) N) (i : Fin N) :
    (run (table w w) t i).time ≤ n*T * (table w w).step true ∧
    (run (table w w) t i).peak + n*T ≤ (table w w).work + n*T := by
  have h : N < 2^w := hn.trans_lt (Nat.pow_lt_pow_right (by decide) hw)
  exact ⟨(run_fits (table w w) t i h).2.1, withOutput (table w w) t i h⟩

open UniformCost in
theorem sampling {N h : ℕ} (hn : N ≤ 2^h) (hp : 1 < N) (i : Fin N) :
    width N ≤ h ∧
    HasSum (fun t : ℕ => (1 - accept N)^t *
      ((univ.filter fun w : Word (width N) =>
        draw N (encode N w) = some i).card / (capacity N : ℝ))) (1 / (N : ℝ)) ∧
    HasSum (fun t : ℕ => (1 - accept N)^t * charge N) (charge N / accept N) ∧
    charge N / accept N < 2 * ((h + (h+1) + h + 1 : ℕ) : ℝ) := by
  have hw : width N ≤ h := Nat.size_le.mpr (by omega)
  refine ⟨hw, rank_mass hp i, (expected hp).2.1, (expected hp).2.2.trans_le ?_⟩
  have hc : charge N ≤ h + (h+1) + h + 1 := by unfold charge; omega
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)

open Compressed Blocks

variable (L : Fin T → ℕ)

abbrev retained (j : Fin (chosen L M).length) := cell ((chosen L M).get j)

theorem bit_expansion (hl : ∀ i, 0 < L i) (ht : 0 < T) (a : Fin T) :
    ∃ (c : Fin (chosen L M).length → ℚ) (p : ℚ × ℚ), ∀ w : Word T,
      ((w a).toNat : ℚ) = p.1 + p.2 * weighted L w +
        ∑ j, c j * (retained M L j).val w := by
  have eq : Set.range (fun i => (W L).mkQ (retained M L i)) =
      project L '' {k | k ∈ chosen L M} := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_iff_get]
    constructor
    · exact fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  have hs : (W L).mkQ (bit a) ∈ Submodule.span ℚ
      (Set.range (fun i => (W L).mkQ (retained M L i))) := by
    rw [eq, show Submodule.span ℚ (project L '' {k | k ∈ chosen L M}) = ⊤ from full L hl ht M]
    trivial
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hs
  have hk : bit a - ∑ j, c j • retained M L j ∈ W L := by
    apply (show LinearMap.ker (W L).mkQ ≤ W L by rw [Submodule.ker_mkQ])
    rw [LinearMap.mem_ker, map_sub, map_sum]
    simp only [map_smul, hc, sub_self]
  obtain ⟨p,hp⟩ := hk
  refine ⟨c,p,fun w => ?_⟩
  have e := congrArg (fun f : V T => f.val w) hp
  simp [affine_apply, bit_apply, bitQ, Finset.sum_apply] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

theorem completion (hl : ∀ i, 0 < L i) (ht : 0 < T) :
    ∃ (a : Fin T) (c : Fin (chosen L M).length → ℚ) (b z : ℚ), ∀ w : Word T,
      (weighted L w : ℚ) = b + z * ((w a).toNat : ℚ) +
        ∑ j, c j * (retained M L j).val w := by
  choose c p e using bit_expansion M L hl ht
  by_cases h : ∃ a, (p a).2 ≠ 0
  · obtain ⟨a,ha⟩ := h
    refine ⟨a,fun j => -(p a).2⁻¹ * c a j,-(p a).2⁻¹ * (p a).1,(p a).2⁻¹,fun w => ?_⟩
    simp only [mul_assoc, ← Finset.mul_sum, e a w]
    field_simp
    ring
  · push Not at h
    refine ⟨⟨0,ht⟩,fun j => ∑ i, (L i : ℚ) * c i j, ∑ i, (L i : ℚ) * (p i).1,0,fun w => ?_⟩
    simp only [weighted, Nat.cast_sum, Nat.cast_mul, zero_mul, add_zero, Finset.sum_mul]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j i =>
      (L i : ℚ) * c i j * (retained M L j).val w), ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [e i w, h i, zero_mul, add_zero, mul_add, Finset.mul_sum]
    simp [mul_assoc]

open SparseCost in
theorem sparse (hl : ∀ i, 0 < L i) (ht : 0 < T) (h : Local M) (B : ℕ)
    (s : Fin (n*T+1) → Finset (State (GL L M)))
    (height : Fin (n*T+1) → ℕ) (hh : ∀ i, height i ≤ 2*(s i).card.size+2)
    (witness : ∀ i, ∃ (m : ℕ) (_ : m ≤ n) (rows : State (GL L M) → Panel m T)
      (fixed : Fin (GL L M) → Bool → Fin (chosen L M).length → ℚ) (done : ℕ),
      (∀ x ∈ s i, ∀ j, ∑ k, (retained M L j).val (rows x k) = fixed x.1 x.2.1 j) ∧
      (∀ x ∈ s i, ∑ k, weighted L (rows x k) = done + x.2.2)) :
    (∑ i, (s i).card * visit n T B (height i)) ≤
      GL L M * (factor n T * visit n T B (heightBound n T)) ∧
    (∑ i, (s i).card * (2 * record n T B)) ≤ GL L M * (factor n T * (2 * record n T B)) := by
  obtain ⟨hr,hd⟩ := limits M h _ (select_sublist (project L) (ordered M))
  obtain ⟨a,c,b,z,hb⟩ := completion M L hl ht
  apply sparse_bounds B (fun i => (s i).card) height _ hh (RowTableCost.capacity _ n hr).2 hd
  intro i
  obtain ⟨m,hm,rows,fixed,done,pad,score⟩ := witness i
  exact layer_card _ hm rows L a (fun j => (retained M L j).val) c b z hb fixed pad done score


open SelectionCost in
def candidates : List (Candidate T) :=
  .inl () :: .inr (.inl ()) :: (ordered M).map (fun k => .inr (.inr k))

open SelectionCost in
theorem selection {B : ℕ} (ht : 0 < T) (hT : T ≤ B) (hl : ∀ i, (L i).size ≤ B+1) :
    time (candidates M).length (2*T) (B+1) (trials (matrix L) (candidates M)) ≤
      (timePoly envelope).eval B ∧
    space (candidates M).length (2*T) (B+1) ≤ (spacePoly envelope).eval B := by
  refine (candidate_bounds ht hT L hl (candidates M) ?_).2
  have inj : Function.Injective (fun k : Cell T => (Sum.inr (Sum.inr k) : Candidate T)) :=
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  simp [candidates, (ordered_unique M).map inj]

/- Transfer the actual path-polynomial numerator to the pinned direct count. -/
open Difference Streaming in
theorem numerator (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
    (p : Pins n T) :
    scale (targets M) * (direct M ht h total p).count =
      ∑ a ∈ grid (targets M), signWeight (targets M) a *
        point a (degree (targets M)) M p (RowDP.tick (greedy M).get) univ.toList
          ⟨degree (targets M), by omega⟩ := by
  rw [← same_count M ht h total p, recount_eq]
  exact count_paths _ _ _ _

open DecodeCost StreamCost in
def queryBudget (n T G : ℕ) :=
  recount (word n T) (word n T) (pass n T G).time (space n T)

open DecodeCost StreamCost in
theorem query_bounds (h : Local M) {N : ℕ} (hn : N ≤ 2^(n*T))
    (t : Tree (n*T) N) (i : Fin N) :
    (pass n T (Gstar M)).time + (DecodeCost.run (queryBudget n T (Gstar M)) t i).time ≤
      Gstar M * ((n*T+1)*(pointTime n T + finishTime n T) +
        n*T * (recount (word n T) (word n T) 0 (space n T)).step true) ∧
    (DecodeCost.run (queryBudget n T (Gstar M)) t i).peak + n*T ≤
      space n T + 3 * word n T + 4 * word n T + 1 + n*T := by
  obtain ⟨hr,_⟩ := limits M h _ (select_sublist proj (ordered M))
  have hg : 1 ≤ Gstar M := (RowTableCost.capacity _ n hr).1
  have hw : n*T < word n T := by unfold word buffers; omega
  have fit := run_fits (queryBudget n T (Gstar M)) t i
    (show N < 2^(word n T) from hn.trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  refine ⟨?_, Nat.add_le_add_right fit.2.2 _⟩
  apply (Nat.add_le_add_left fit.2.1 _).trans
  rw [Nat.mul_add (Gstar M)]
  apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left (Gstar M) (le_refl _))
    (Nat.le_mul_of_pos_left _ hg))
  have hp := Nat.mul_le_mul_left (n*T+1) (pass_bounds n T hg).1
  simp only [queryBudget, recount, Budget.step, ite_true]
  linarith only [hp]

/-- Cost of a fresh independent rank. Zero denotes rejection of the empty
fiber or the singleton shortcut. The rank register is reused across retries. -/
def rankTime (N : ℕ) : ℝ :=
  if 1 < N then UniformCost.charge N / UniformCost.accept N else 0

def retryBound (h : ℕ) := 2 * (h + (h+1) + h + 1)

theorem rank_bound {N h : ℕ} (hn : N ≤ 2^h) :
    rankTime N ≤ (retryBound h : ℝ) ∧ UniformCost.width N ≤ h := by
  unfold rankTime retryBound
  split
  · rename_i hp
    obtain ⟨hw,_,_,hc⟩ := sampling hn hp ⟨0,by omega⟩
    exact ⟨by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hc.le,hw⟩
  · have : N-1 = 0 := by omega
    simp [UniformCost.width,this]
    positivity

/-- Candidate and threshold registers, followed by deterministic unranking.
The bound is valid for every rank, hence also after averaging over ranks. -/
def DrawBounds (N h time work : ℕ) (c : DecodeCost.Budget) (initial : ℕ) : Prop :=
  ∀ (t : DecodeCost.Tree h N) (i : Fin N),
    initial + (DecodeCost.run c t i).time ≤ time ∧
    rankTime N + ((initial + (DecodeCost.run c t i).time : ℕ) : ℝ) ≤
      ((retryBound h + time : ℕ) : ℝ) ∧
    (UniformCost.width N + (UniformCost.width N + 1)) +
      ((DecodeCost.run c t i).peak + h) ≤ (h + (h+1)) + work

theorem combine_draw {N h time work initial : ℕ} {c : DecodeCost.Budget}
    (hn : N ≤ 2^h)
    (det : ∀ (t : DecodeCost.Tree h N) (i : Fin N),
      initial + (DecodeCost.run c t i).time ≤ time ∧
      (DecodeCost.run c t i).peak + h ≤ work) :
    DrawBounds N h time work c initial := by
  intro t i
  obtain ⟨ht,hw⟩ := det t i
  obtain ⟨hr,hk⟩ := rank_bound hn
  refine ⟨ht,?_,Nat.add_le_add (by omega) hw⟩
  rw [Nat.cast_add (retryBound h)]
  exact add_le_add hr (by exact_mod_cast ht)

open DecodeCost in
theorem table_draw {N w : ℕ} (hn : N ≤ 2^(n*T)) (hw : n*T < w) :
    DrawBounds N (n*T) (n*T * (table w w).step true)
      ((table w w).work + n*T) (table w w) 0 :=
  combine_draw hn (fun t i => by simpa using decode_bounds hn hw t i)

theorem theorem_two (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
    (p : Pins n T) :
    let r := direct M ht h total p
    let w := RowTableCost.width n T
    (r.count = 0 ↔ ¬ ∃ X, RowDP.pinned M p X) ∧
    DrawBounds r.count (n*T) (n*T * (DecodeCost.table w w).step true)
      ((DecodeCost.table w w).work + n*T) (DecodeCost.table w w) 0 := by
  dsimp only
  exact ⟨RowDP.Ranked.empty _, table_draw (panel_bound (direct M ht h total p).decode)
    (by unfold RowTableCost.width; omega)⟩

open StreamCost in
theorem proposition_three (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
    (p : Pins n T) :
    DrawBounds (direct M ht h total p).count (n*T)
      (Gstar M * ((n*T+1)*(pointTime n T + finishTime n T) +
        n*T * (DecodeCost.recount (word n T) (word n T) 0 (space n T)).step true))
      (space n T + 3 * word n T + 4 * word n T + 1 + n*T)
      (queryBudget n T (Gstar M)) (pass n T (Gstar M)).time := by
  have hn := panel_bound (direct M ht h total p).decode
  exact combine_draw hn (query_bounds M h hn)

def weightedPinned (p : Pins n T) (Y : Panel n T) :=
  (∀ i, weighted L (Y i) = M.r i) ∧ (∀ i j, p i j (Y i j)) ∧
    ∀ k ∈ chosen L M, rowAggregate Y (cell k) = cost M k

theorem compressed_draw (p : Pins n T) (B : ℕ) (hl : ∀ i, (L i).size ≤ B) :
    let w := SparseCost.word n T B
    (∑ i, L i).size ≤ T + B + 1 ∧
    DrawBounds (Fintype.card {Y // weightedPinned M L p Y}) (n*T)
      (n*T * (DecodeCost.table w w).step true) ((DecodeCost.table w w).work + n*T)
      (DecodeCost.table w w) 0 := by
  exact ⟨SparseCost.total_width L B hl, table_draw (panel_bound (Fintype.equivFin _).symm)
    (by unfold SparseCost.word; omega)⟩

theorem compressed_spec {q : ℕ} (layout : Layout T q) (C : Margins n q)
    (hm : Matches layout M C) (hq : 0 < q) (h : Local M)
    (total : ∑ i, C.r i = ∑ j, len layout j * C.c j) (p : Pins n q) :
    GL (len layout) C = Gstar M ∧
    ∀ Y, weightedPinned C (len layout) p Y ↔
      compressed layout C Y ∧ ∀ i j, p i j (Y i j) := by
  refine ⟨volume_all layout hm hq h,fun Y => ?_⟩
  constructor
  · rintro ⟨hr,hp,hc⟩
    exact ⟨⟨hr,(Compressed.decode _ (positive layout) hq (localC layout hm h) total Y hr).mpr hc⟩,hp⟩
  · rintro ⟨⟨hr,hc⟩,hp⟩
    exact ⟨hr,hp,(Compressed.decode _ (positive layout) hq (localC layout hm h) total Y hr).mp hc⟩


/-- The scan budget counts a fixed number of passes over rows, columns,
boundaries and explicit pins. B bounds operand widths, including totals.
Each pass uses at most 32 elementary reads, tests or schoolbook operations
per position at a charge of (B+1)^2 each. -/
def scan (n T B : ℕ) := (n+1)*(T+1)*32*((B+1)*(B+1))

open Preprocess in
theorem precheck (p : Pins n T) :
    (¬ Pass M p → count M p = 0) ∧
    (m M = 0 → count M p ≤ 1) ∧
    (∀ hp : Pass M p, ∀ ht : 2 ≤ T,
      count M p = (direct M ht hp.1.2.2 hp.1.2.1 p).count) := by
  refine ⟨reject M p,fun hm => ?_,fun hp ht => ?_⟩
  · rw [no_rows M p hm]
    split <;> omega
  · exact RowDP.Ranked.card _

open SelectionCost in
def preparation (n T B : ℕ) :=
  scan n T B + (timePoly envelope).eval B + (spacePoly envelope).eval B

/- A single bound for the sum of preprocessing time and peak storage.
The final two charges are the table builder's time and space respectively. -/
open SelectionCost in
theorem prepare {B G u v a b : ℕ} (ht : 0 < T) (hT : T ≤ B)
    (hl : ∀ i, (L i).size ≤ B+1) (hg : 1 ≤ G) (hu : u ≤ a*G) (hv : v ≤ b*G) :
    scan n T B + time (candidates M).length (2*T) (B+1) (trials (matrix L) (candidates M)) +
      space (candidates M).length (2*T) (B+1) + (u+v) ≤
      (preparation n T B + (a+b))*G := by
  obtain ⟨htime,hspace⟩ := selection M L ht hT hl
  rw [Nat.add_mul, Nat.add_mul a]
  exact Nat.add_le_add ((Nat.add_le_add (Nat.add_le_add_left htime _) hspace).trans
    (Nat.le_mul_of_pos_right _ hg)) (Nat.add_le_add hu hv)

end
end TemporalFiber.Costs
