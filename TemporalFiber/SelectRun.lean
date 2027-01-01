module
public import TemporalFiber.SelectBudget
public import TemporalFiber.Blocks
public import TemporalFiber.Preprocess

@[expose] public section
namespace TemporalFiber.SelectRun

variable {n q : ℕ}

/-- Positions are supplied columns or compressed block indices. -/
abbrev Request (n q : ℕ) := Fin n × Fin q × Bool
abbrev Table (n q : ℕ) := Vector (Vector (Bool × Bool) q) n

def allowed (a : Table n q) (i : Fin n) (j : Fin q) (b : Bool) : Bool :=
  if b then a[i][j].2 else a[i][j].1

def pins (a : Table n q) (i : Fin n) (j : Fin q) (b : Bool) : Prop :=
  allowed a i j b = true

variable (r : List (Request n q))

/-- Membership with the number of record comparisons actually performed. -/
def scan (x : Request n q) : List (Request n q) → Bool × ℕ
  | [] => (false, 0)
  | y :: ys =>
    if y = x then (true, 1) else
      let rest := scan x ys
      (rest.1, rest.2 + 1)

theorem scan_spec (x : Request n q) : (scan x r).1 = true ↔ x ∈ r := by
  induction r with
  | nil => simp [scan]
  | cons y ys ih =>
    by_cases h : y = x
    · simp [scan, h]
    · simp [scan, h, ih, Ne.symm h]

def compilePins : Table n q :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (!(scan (i,j,true) r).1, !(scan (i,j,false) r).1)

theorem lookup (i : Fin n) (j : Fin q) (b : Bool) :
    pins (compilePins r) i j b ↔ (i,j,!b) ∉ r := by
  cases b <;> simp [pins, allowed, compilePins, ← Bool.not_eq_true, scan_spec]

def Satisfies (X : Panel n q) :=
  ∀ i j b, (i,j,b) ∈ r → X i j = b

theorem satisfies_iff (X : Panel n q) :
    Satisfies r X ↔ ∀ i j, pins (compilePins r) i j (X i j) := by
  simp only [lookup]
  constructor
  · intro h i j hm
    have e := h i j _ hm
    cases hx : X i j <;> simp [hx] at e
  · intro h i j b hm
    by_contra hn
    apply h i j
    have e : (!X i j) = b := by
      cases hx : X i j <;> cases b <;> simp_all
    exact e.symm ▸ hm

theorem pinned_iff (M : Margins n q) (X : Panel n q) :
    RowDP.pinned M (pins (compilePins r)) X ↔ realizes X M ∧ Satisfies r X := by
  rw [satisfies_iff]
  rfl

def consistent (a : Table n q) : Bool :=
  decide (∀ i j, allowed a i j false = true ∨ allowed a i j true = true)

theorem consistent_iff : consistent (compilePins r) = true ↔ ∃ X, Satisfies r X := by
  unfold consistent
  rw [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i j => allowed (compilePins r) i j true, (satisfies_iff r _).mpr ?_⟩
    intro i j
    unfold pins
    cases he : allowed (compilePins r) i j true
    · exact (h i j).resolve_right (by simp [he])
    · exact he
  · rintro ⟨X,h⟩ i j
    have hx := (satisfies_iff r X).mp h i j
    cases e : X i j <;> rw [e] at hx
    · exact Or.inl hx
    · exact Or.inr hx

theorem probes_le (x : Request n q) : (scan x r).2 ≤ r.length := by
  induction r with
  | nil => simp [scan]
  | cons y ys ih =>
    by_cases h : y = x <;> simp [scan, h, ih]

/-- Charge both membership searches, including when the first one succeeds. -/
def comparisons : ℕ :=
  ∑ i : Fin n, ∑ j : Fin q, ((scan (i,j,true) r).2 + (scan (i,j,false) r).2)

theorem comparisons_le : comparisons r ≤ n * (q * (2 * r.length)) := by
  calc
    comparisons r ≤ ∑ _ : Fin n, ∑ _ : Fin q, 2 * r.length := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [two_mul]
      exact Nat.add_le_add (probes_le r _) (probes_le r _)
    _ = _ := by simp

theorem reject (M : Margins n q) (h : consistent (compilePins r) = false) :
    Preprocess.count M (pins (compilePins r)) = 0 := by
  classical
  have : IsEmpty {X // RowDP.pinned M (pins (compilePins r)) X} := by
    refine ⟨fun X => ?_⟩
    have ht := (consistent_iff r).mpr ⟨X.val, ((pinned_iff r M X.val).mp X.property).2⟩
    simp [h] at ht
  exact Fintype.card_eq_zero

open Blocks

/-- Check a proposed compressed output directly on the supplied positions. -/
def verify (l : Fin q → ℕ) (M : Margins n q) (X : Panel n q) : Bool :=
  let a := compilePins r
  decide ((∀ i, weighted l (X i) = M.r i) ∧
    (∀ j, ∑ i, (X i j).toNat = M.c j) ∧
    (∀ j : Boundary q, ∑ i, (X i (left j) && X i (right j)).toNat = M.d j) ∧
    (∀ i j, allowed a i j (X i j) = true))

theorem verify_layout {T : ℕ} (L : Layout T q) (M : Margins n q) (X : Panel n q) :
    verify r (len L) M X = true ↔ compressed L M X ∧ Satisfies r X := by
  simp only [verify, decide_eq_true_eq, compressed, satisfies_iff, pins, and_assoc]

theorem verify_unit (M : Margins n q) (X : Panel n q) :
    verify r (fun _ => 1) M X = true ↔ RowDP.pinned M (pins (compilePins r)) X := by
  simp only [verify, decide_eq_true_eq, weighted, one_mul, RowDP.pinned, RowDP.valid,
    realizes, weight, pins, and_assoc]

section Single
variable (s : List (Request n 1)) (l : Fin 1 → ℕ) (M : Margins n 1)

def singlePanel : Panel n 1 := fun i _ => decide (M.r i = l 0)

def singleRun : Option (Panel n 1) :=
  let X := singlePanel l M
  if 0 < l 0 && verify s l M X then some X else none

theorem single_unique (hl : 0 < l 0) (X : Panel n 1)
    (h : ∀ i, weighted l (X i) = M.r i) : X = singlePanel l M := by
  funext i j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have e := h i
  simp [weighted] at e
  unfold singlePanel
  rw [← e]
  cases X i 0 <;> simp [Ne.symm hl.ne']

theorem single_spec (X : Panel n 1) :
    singleRun s l M = some X ↔ 0 < l 0 ∧ verify s l M X = true := by
  constructor
  · unfold singleRun
    dsimp only
    split
    · next h =>
      intro he
      cases Option.some.inj he
      simpa using h
    · simp
  · rintro ⟨hl,h⟩
    have hv := h
    simp only [verify, decide_eq_true_eq] at hv
    rw [single_unique l M hl X hv.1] at h ⊢
    simp [singleRun, hl, h]

theorem single_solution (X : Panel n 1) :
    singleRun s l M = some X ↔ 0 < l 0 ∧
      (∀ i, weighted l (X i) = M.r i) ∧
      (∑ i, (X i 0).toNat = M.c 0) ∧ Satisfies s X := by
  rw [single_spec]
  simp [verify, satisfies_iff, pins, Boundary]

private theorem option_count {α : Type} [Fintype α] (o : Option α) (P : α → Prop)
    [DecidablePred P] (h : ∀ x, o = some x ↔ P x) :
    Fintype.card {x // P x} = o.isSome.toNat := by
  cases o with
  | none =>
    have : IsEmpty {x // P x} := ⟨fun x => by cases (h x.val).mpr x.property⟩
    exact Fintype.card_eq_zero
  | some a =>
    let : Unique {x // P x} :=
      ⟨⟨⟨a,(h a).mp rfl⟩⟩, fun x => Subtype.ext (Option.some.inj ((h x.val).mpr x.property)).symm⟩
    exact Fintype.card_unique

theorem single_count (hl : 0 < l 0) :
    Fintype.card {X : Panel n 1 // verify s l M X = true} =
      (singleRun s l M).isSome.toNat := by
  apply option_count
  intro X
  simp [single_spec, hl]

open scoped Classical in
theorem layout_count {T : ℕ} (L : Layout T 1) :
    Fintype.card {X : Panel n 1 // compressed L M X ∧ Satisfies s X} =
      (singleRun s (len L) M).isSome.toNat := by
  apply option_count
  intro X
  rw [single_spec, verify_layout, and_iff_right (positive L 0)]

end Single

/-- Immediate answer when preprocessing removes all rows. -/
def fixedRun (M : Margins n q) : Option (Panel n q) :=
  let X : Panel n q := fun i _ => decide (M.r i = q)
  if verify r (fun _ => 1) M X then some X else none

theorem fixed_count (M : Margins n q) (hm : Preprocess.m M = 0) :
    Preprocess.count M (pins (compilePins r)) = (fixedRun r M).isSome.toNat := by
  classical
  rw [Preprocess.no_rows M _ hm]
  simp only [fixedRun, verify_unit, Preprocess.bit]
  split <;> simp_all

section Explicit
open Preprocess
variable (M : Margins n q)

local instance (i : Fin n) : Decidable (keep M i) := by unfold keep; infer_instance

/-- Compute statistics without enumerating the noncomputable reduced index. -/
def retained (f : Fin n → ℕ) :=
  ∑ i, if keep M i then f i else 0

def removedOnes :=
  ∑ i, if keep M i then 0 else (decide (M.r i = q)).toNat

theorem retained_eq (f : Fin n → ℕ) :
    retained M f = ∑ j, restrict M f j := by
  classical
  unfold retained
  rw [← Fintype.sum_subtype_add_sum_subtype (keep M)]
  have e := (index M).sum_comp (fun i => f i.val)
  simp only [restrict] at *
  rw [e]
  simp [show ∀ i : {i // keep M i}, keep M i from fun i => i.property,
    show ∀ i : {i // ¬ keep M i}, ¬ keep M i from fun i => i.property]

theorem removedOnes_eq : removedOnes M = u M := by
  classical
  unfold removedOnes
  rw [← Fintype.sum_subtype_add_sum_subtype (keep M)]
  simp [show ∀ i : {i // keep M i}, keep M i from fun i => i.property,
    show ∀ i : {i // ¬ keep M i}, ¬ keep M i from fun i => i.property, u, bit]
  congr 2
  exact Subsingleton.elim _ _

theorem retained_rows : retained M (fun _ => 1) = m M := by
  rw [retained_eq]
  simp [restrict]

def checkTotals (rows total : ℕ) (c : Fin q → ℕ) (d : Boundary q → ℕ) : Bool :=
  decide ((∀ t, c t ≤ rows) ∧ total = ∑ t, c t ∧
    ∀ t, d t ≤ c (left t) ∧ d t ≤ c (right t) ∧
      c (left t) + c (right t) ≤ rows + d t)

def checkInput (a : Table n q) : Bool :=
  let z := removedOnes M
  decide (∀ i, M.r i ≤ q) &&
    checkTotals n (∑ i, M.r i) M.c M.d &&
    decide ((∀ i, ¬ (M.r i ≠ 0 ∧ M.r i ≠ q) →
      ∀ j, allowed a i j (decide (M.r i = q)) = true) ∧
      (∀ j, z ≤ M.c j) ∧ (∀ j, z ≤ M.d j)) &&
    checkTotals (retained M (fun _ => 1)) (retained M M.r)
      (fun j => M.c j - z) (fun j => M.d j - z)

theorem checkInput_iff (a : Table n q) :
    checkInput M a = true ↔ Pass M (pins a) := by
  simp only [checkInput, Bool.and_eq_true, decide_eq_true_eq, removedOnes_eq,
    retained_rows, retained_eq M M.r, checkTotals]
  constructor
  · rintro ⟨⟨⟨hr,hc,ht,hd⟩,hs⟩,hc',ht',hd'⟩
    have h : Checks M := ⟨⟨hr,hc⟩,ht,hd⟩
    exact ⟨h,hs,⟨fun i => (remaining_bounds M h i).2.le,hc'⟩,ht',hd'⟩
  · rintro ⟨⟨⟨hr,hc⟩,ht,hd⟩,hs,⟨_,hc'⟩,ht',hd'⟩
    exact ⟨⟨⟨hr,hc,ht,hd⟩,hs⟩,hc',ht',hd'⟩

def preflight : Bool :=
  let a := compilePins r
  consistent a && checkInput M a

theorem preflight_iff :
    preflight r M = true ↔ (∃ X, Satisfies r X) ∧ Pass M (pins (compilePins r)) := by
  simp only [preflight, Bool.and_eq_true, consistent_iff, checkInput_iff]

theorem preflight_reject (h : preflight r M = false) :
    count M (pins (compilePins r)) = 0 := by
  cases hc : consistent (compilePins r) with
  | false => exact SelectRun.reject r M hc
  | true =>
    apply Preprocess.reject
    intro hp
    have ht := (preflight_iff r M).mpr ⟨(consistent_iff r).mp hc,hp⟩
    simp [h] at ht

theorem preflight_count (h : preflight r M = true) :
    count M (pins (compilePins r)) =
      count (reduced M) (restrict M (pins (compilePins r))) :=
  count_eq M _ ((preflight_iff r M).mp h).2.2.1

/-- Return an exact count when preprocessing settles the input.
Only the remaining cases require a counting algorithm. -/
def earlyCount : Option ℕ :=
  if preflight r M then
    if retained M (fun _ => 1) = 0 then some (fixedRun r M).isSome.toNat else none
  else some 0

theorem earlyCount_spec :
    match earlyCount r M with
    | some k => count M (pins (compilePins r)) = k
    | none => 2 ≤ q ∧ 0 < m M ∧ Pass M (pins (compilePins r)) ∧
        count M (pins (compilePins r)) =
          count (reduced M) (restrict M (pins (compilePins r))) := by
  unfold earlyCount
  rw [retained_rows]
  cases h : preflight r M with
  | false => exact preflight_reject r M h
  | true =>
    by_cases hm : m M = 0
    · simp only [hm, ↓reduceIte]
      exact fixed_count r M hm
    · simp only [hm, ↓reduceIte]
      have hp := ((preflight_iff r M).mp h).2
      have hn := Nat.pos_of_ne_zero hm
      obtain ⟨ha,hb⟩ := remaining_bounds M hp.1 ⟨0,hn⟩
      exact ⟨by omega, hn, hp, preflight_count r M h⟩

/-- Original row numbers in input order, omitting the constant rows. -/
def rows := (List.finRange n).filter fun i => decide (keep M i)

theorem mem_rows (i : Fin n) : i ∈ rows M ↔ keep M i := by
  simp [rows]

def rowAt (j : Fin (rows M).length) : {i // keep M i} :=
  ⟨(rows M).get j, (mem_rows M _).mp (List.get_mem _ _)⟩

theorem rowAt_bijective : Function.Bijective (rowAt M) := by
  constructor
  · intro a b h
    have hd : (rows M).Nodup := (List.nodup_finRange n).filter _
    exact (List.nodup_iff_injective_get.mp hd) (congrArg Subtype.val h)
  · intro i
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((mem_rows M _).mpr i.property)
    exact ⟨j,Subtype.ext hj⟩

noncomputable def rowOrder : Fin (rows M).length ≃ Fin (m M) :=
  (Equiv.ofBijective _ (rowAt_bijective M)).trans (index M).symm

theorem rows_length : (rows M).length = m M := by
  simpa using Fintype.card_congr (rowOrder M)

def compact : Margins (rows M).length q :=
  let z := removedOnes M
  ⟨fun j => M.r (rowAt M j).val, fun t => M.c t - z, fun t => M.d t - z⟩

def compactTable (a : Table n q) : Table (rows M).length q :=
  Vector.ofFn fun j => a[(rowAt M j).val]

theorem rowOrder_apply (j : Fin (rows M).length) :
    index M (rowOrder M j) = rowAt M j := by
  simp [rowOrder]

open RowDP

theorem compact_iff (a : Table n q) (Y : Panel (m M) q) :
    pinned (compact M) (pins (compactTable M a)) (Y ∘ rowOrder M) ↔
      pinned (reduced M) (restrict M (pins a)) Y := by
  have cols (t : Fin q) := (rowOrder M).sum_comp (fun i => (Y i t).toNat)
  have edges (t : Boundary q) := (rowOrder M).sum_comp
    (fun i => (Y i (left t) && Y i (right t)).toNat)
  simp only [pinned, realizes, valid, reduced, restrict, compact, removedOnes_eq,
    Function.comp_apply, compactTable, pins, allowed]
  rw [← (rowOrder M).forall_congr_right, ← (rowOrder M).forall_congr_right]
  simp [rowOrder_apply, cols, edges]

def pack (X : Panel n q) : Panel (rows M).length q :=
  fun j => X (rowAt M j).val

def unpack (Y : Panel (rows M).length q) : Panel n q :=
  fun i => if h : i ∈ rows M then
    Y ⟨(rows M).idxOf i, List.idxOf_lt_length_of_mem h⟩
  else fun _ => decide (M.r i = q)

theorem pack_unpack (Y : Panel (rows M).length q) : pack M (unpack M Y) = Y := by
  funext j
  have h := (mem_rows M _).mpr (rowAt M j).property
  unfold pack unpack
  rw [dite_eq_left h]
  apply congrArg Y
  apply (rowAt_bijective M).1
  apply Subtype.ext
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

theorem unpack_pack {X : Panel n q} (h : realizes X M) : unpack M (pack M X) = X := by
  funext i t
  unfold unpack
  split
  next hi =>
    simp only [pack, rowAt, List.get_eq_getElem, List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)]
  next hi => exact (forced M h i (mt (mem_rows M i).mpr hi) t).symm

theorem pack_iff (a : Table n q) (X : Panel n q) :
    pinned (compact M) (pins (compactTable M a)) (pack M X) ↔
      pinned (reduced M) (restrict M (pins a)) (restrict M X) := by
  rw [← compact_iff]
  unfold pack
  simp [Function.comp_def, restrict, rowOrder_apply]

def compactEquiv (a : Table n q) (hs : Safe M (pins a)) :
    {X // pinned M (pins a) X} ≃
      {Y // pinned (compact M) (pins (compactTable M a)) Y} where
  toFun x := ⟨pack M x.val, (pack_iff M a _).mpr (necessary M _ x.property).2⟩
  invFun y := ⟨unpack M y.val, by
    have hy := (pack_iff M a (unpack M y.val)).mp (by rw [pack_unpack]; exact y.property)
    have hr := restored M _ hs hy
    have e : restore M (restrict M (unpack M y.val)) = unpack M y.val := by
      funext i t
      by_cases hi : keep M i
      · simp [restore, hi, restrict]
      · simp [restore, hi, unpack, mem_rows, bit]
    rwa [e] at hr⟩
  left_inv x := Subtype.ext (unpack_pack M x.property.1)
  right_inv y := Subtype.ext (pack_unpack M y.val)

open scoped Classical in
theorem compact_count (h : preflight r M = true) :
    count M (pins (compilePins r)) =
      count (compact M) (pins (compactTable M (compilePins r))) :=
  Fintype.card_congr (compactEquiv M _ ((preflight_iff r M).mp h).2.2.1)

theorem compact_checks (h : preflight r M = true) : Checks (compact M) := by
  have hp := ((preflight_iff r M).mp h).2
  have total := (rowOrder M).sum_comp (reduced M).r
  simp only [reduced, restrict, rowOrder_apply] at total
  refine ⟨⟨fun i => hp.1.1.1 _, ?_⟩, ?_, ?_⟩
  · simp only [compact, removedOnes_eq, rows_length]
    exact hp.2.2.1.2
  · exact total.trans (by simp only [compact, removedOnes_eq]; exact hp.2.2.2.1)
  · simp only [compact, removedOnes_eq, rows_length]
    exact hp.2.2.2.2

end Explicit
section Binary
variable (l : Fin q → ℕ) (M : Margins n q)

/-- The total length is a scalar. No array is indexed by expanded time. -/
def blockCheck : Bool :=
  let a := compilePins r
  let t := ∑ j, l j
  decide (0 < q ∧ ∀ j, 0 < l j) && consistent a &&
    decide (∀ i, M.r i ≤ t ∧
      ((M.r i = 0 ∨ M.r i = t) → ∀ j, allowed a i j (decide (M.r i = t)) = true)) &&
    decide ((∀ j, M.c j ≤ n) ∧ (∑ i, M.r i = ∑ j, l j * M.c j) ∧
      ∀ j, M.d j ≤ M.c (left j) ∧ M.d j ≤ M.c (right j) ∧
        M.c (left j) + M.c (right j) ≤ n + M.d j)

theorem weighted_le (w : Word q) : weighted l w ≤ ∑ j, l j := by
  apply Finset.sum_le_sum
  intro j _
  cases w j <;> simp

theorem weighted_fixed (hl : ∀ j, 0 < l j) (w : Word q)
    (h : weighted l w = 0 ∨ weighted l w = ∑ j, l j) (j : Fin q) :
    w j = decide (weighted l w = ∑ k, l k) := by
  have hj := hl j
  have low : l j * (w j).toNat ≤ weighted l w :=
    Finset.single_le_sum (f := fun k => l k * (w k).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have high : weighted l w + l j * (!w j).toNat ≤ ∑ k, l k := by
    have e : weighted l w + weighted l (fun k => !w k) = ∑ k, l k := by
      unfold weighted
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      cases hk : w k <;> simp [hk]
    rw [← e]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun k => l k * (!w k).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) _
  cases hw : w j <;> simp [hw] at low high ⊢ <;> omega

theorem blockCheck_of_verify (hq : 0 < q) (hl : ∀ j, 0 < l j)
    (X : Panel n q) (h : verify r l M X = true) : blockCheck r l M = true := by
  simp only [verify, decide_eq_true_eq] at h
  obtain ⟨hr,hc,hd,hp⟩ := h
  have hx : realizes X {M with r := fun i => weight (X i)} := ⟨fun _ => rfl,hc,hd⟩
  simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hq,hl⟩,(consistent_iff r).mpr ⟨X,(satisfies_iff r X).mpr hp⟩⟩,?_⟩,
    hx.margin_bounds.2,?_,hx.local_bounds⟩
  · intro i
    rw [← hr i]
    refine ⟨weighted_le l _,fun hi j => ?_⟩
    rw [← weighted_fixed l hl _ hi j]
    exact hp i j
  · simp only [← hr, ← hc, weighted, Finset.mul_sum]
    rw [Finset.sum_comm]

def blockCandidate : Panel n q := fun i _ => decide (M.r i = ∑ j, l j)

def blockEarly : Option ℕ :=
  if blockCheck r l M then
    let t := ∑ j, l j
    if q = 1 ∨ ∀ i, M.r i = 0 ∨ M.r i = t then
      some (verify r l M (blockCandidate l M)).toNat
    else none
  else some 0

theorem block_unique (hl : ∀ j, 0 < l j)
    (hf : q = 1 ∨ ∀ i, M.r i = 0 ∨ M.r i = ∑ j, l j)
    (X : Panel n q) (h : verify r l M X = true) : X = blockCandidate l M := by
  simp only [verify, decide_eq_true_eq] at h
  rcases hf with hq | hf
  · subst q
    rw [single_unique l M (hl 0) X h.1]
    funext i j
    simp [singlePanel, blockCandidate]
  · funext i j
    unfold blockCandidate
    rw [← h.1 i]
    apply weighted_fixed l hl
    rw [h.1 i]
    exact hf i

/-- The count for well-formed binary input, including contradictory pins. -/
theorem blockEarly_count (hq : 0 < q) (hl : ∀ j, 0 < l j) {k : ℕ}
    (hk : blockEarly r l M = some k) :
    Fintype.card {X : Panel n q // verify r l M X = true} = k := by
  unfold blockEarly at hk
  dsimp only at hk
  split at hk
  · split at hk
    next hf =>
      cases Option.some.inj hk
      cases hv : verify r l M (blockCandidate l M) with
      | false =>
        apply Fintype.card_eq_zero_iff.mpr
        refine ⟨fun x => ?_⟩
        have he := x.property
        rw [block_unique r l M hl hf _ he, hv] at he
        contradiction
      | true =>
        let : Unique {X : Panel n q // verify r l M X = true} :=
          ⟨⟨⟨_,hv⟩⟩,fun x => Subtype.ext (block_unique r l M hl hf _ x.property)⟩
        exact Fintype.card_unique
    · contradiction
  · next hc =>
    cases Option.some.inj hk
    exact Fintype.card_eq_zero_iff.mpr
      ⟨fun x => hc (blockCheck_of_verify r l M hq hl x.val x.property)⟩

theorem blockEarly_next (h : blockEarly r l M = none) :
    2 ≤ q ∧ (∀ j, 0 < l j) ∧ (∑ i, M.r i = ∑ j, l j * M.c j) ∧
    ∀ j, M.d j ≤ M.c (left j) ∧ M.d j ≤ M.c (right j) ∧
      M.c (left j) + M.c (right j) ≤ n + M.d j := by
  unfold blockEarly at h
  dsimp only at h
  split at h
  next hc =>
    simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    split at h
    · contradiction
    next hf =>
      have hq := hc.1.1.1.1
      have hn : q ≠ 1 := fun he => hf (Or.inl he)
      exact ⟨by omega,hc.1.1.1.2,hc.2.2⟩
  · contradiction

end Binary

section Preparation
open MinimumBox SelectionCost
variable (l : Fin q → ℕ) (M : Margins n q)

/-- Count represented sites and binary digits, not the sum of the block lengths.
One marker per record also covers zero-valued fields. -/
def scale :=
  1 + n + q + r.length + (∑ i, (M.r i).size) + (∑ j, (M.c j).size) +
    (∑ j, (M.d j).size) + ∑ j, (l j).size

theorem scale_spec :
    n ≤ scale r l M ∧ q ≤ scale r l M ∧ r.length ≤ scale r l M ∧
    (∀ j, (l j).size ≤ scale r l M) ∧ (∀ i, (M.r i).size ≤ scale r l M) ∧
    (∀ j, (M.c j).size ≤ scale r l M) ∧ (∀ j, (M.d j).size ≤ scale r l M) := by
  have h {α : Type} [Fintype α] (f : α → ℕ) (i : α) : (f i).size ≤ ∑ j, (f j).size :=
    Finset.single_le_sum (f := fun j => (f j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold scale
  refine ⟨by omega,by omega,by omega,fun j => (h l j).trans ?_,fun i => (h M.r i).trans ?_,
    fun j => (h M.c j).trans ?_,fun j => (h M.d j).trans ?_⟩ <;> omega

/-- Fixed loop reservations: pin searches (including metering), margin
and overlap scans, row copies and original-index searches. Reserve both tables,
row indices, input fields, candidate output and scalar scratch. -/
def frontSteps (a t p probes : ℕ) :=
  64*(3*probes + (a+1)*(t+1)*(a+t+1) + p + 1)

def frontSlots (a t p : ℕ) := 32*((a+1)*(t+1)+p+1)

def capacity (b : ℕ) := frontSlots b b b + slotsCap b

/-- One addressable word also fits a product of two input fields accumulated
over at most b positions, and every signed elimination temporary. -/
def ramWidth (b : ℕ) := capacity b + 3*b + 8 + width (2*b) b

theorem address_fits {b i : ℕ} (hi : i ≤ capacity b) : i.size ≤ ramWidth b := by
  have h : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold ramWidth
  omega

theorem total_fits {b : ℕ} (hq : q ≤ b) (f g : Fin q → ℕ)
    (hf : ∀ j, (f j).size ≤ b) (hg : ∀ j, (g j).size ≤ b) :
    (∑ j, f j * g j).size ≤ ramWidth b := by
  have h : (∑ j, f j * g j) ≤ 2^(b+b+b) := by
    calc
      _ ≤ ∑ _ : Fin q, 2^b * 2^b := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul (Nat.size_le.mp (hf j)).le (Nat.size_le.mp (hg j)).le
      _ = q * (2^b * 2^b) := by simp
      _ ≤ 2^b * (2^b * 2^b) := Nat.mul_le_mul_right _ (hq.trans (Nat.lt_two_pow_self.le))
      _ = _ := by rw [pow_add,pow_add,mul_assoc]
  exact (BitBounds.count_width h).trans (by unfold ramWidth; omega)

def frontCharge (w : ℕ) : Charge :=
  ⟨frontSteps n q r.length (comparisons r) * scalar w, frontSlots n q r.length * w⟩

def bill (b : ℕ) (work slots : ℕ) : Charge :=
  let w := ramWidth b
  (frontCharge r w).thenRun ⟨work * scalar w, slots * w⟩ (frontSlots n q r.length * w)

/-- Fixed polynomials, common to both input formats. -/
def timeBound (b : ℕ) :=
  (frontSteps b b b (b*(b*(2*b))) + stepsCap b) * scalar (ramWidth b)
def spaceBound (b : ℕ) := capacity b * ramWidth b

theorem bill_bound {b work slots : ℕ} (hn : n ≤ b) (hq : q ≤ b) (hp : r.length ≤ b)
    (ht : work ≤ stepsCap b) (hs : slots ≤ slotsCap b) :
    (bill r b work slots).time ≤ timeBound b ∧ (bill r b work slots).peak ≤ spaceBound b := by
  have h := comparisons_le r
  have ha : comparisons r ≤ b*(b*(2*b)) := h.trans (by gcongr)
  have hf : frontSlots n q r.length ≤ frontSlots b b b := by unfold frontSlots; gcongr
  simp only [bill,Charge.thenRun,frontCharge,timeBound,spaceBound,capacity,← Nat.add_mul]
  constructor
  · unfold frontSteps
    gcongr
  · apply max_le
    · exact Nat.mul_le_mul_right _ (hf.trans (Nat.le_add_right _ _))
    · gcongr

variable {m : ℕ} (C : Margins m q)
/-- Sorting and pivot selection share their outputs with the cost calculation. -/
def paidSelection (b : ℕ) : List (Cell q) × Charge :=
  let a := sortRun C (cells q)
  let xs := seeds q ++ a.1.map tag
  let ys := runRows l xs
  let t := xs.length * (columns q).length + ys.length * (5*area q)
  (ys.filterMap untag, bill r b (32*(rowsN q + 2*q + area q + a.2 + t + 1)) (selectionSlots q))

theorem paid_eq (b : ℕ) :
    paidSelection r l C b = (chooseCells C l, bill r b (selectionSteps C l) (selectionSlots q)) :=
  rfl

abbrev Answer (q : ℕ) := (ℕ ⊕ List (Cell q)) × Charge

def within (b : ℕ) (out : Answer q) :=
  out.2.time ≤ timeBound b ∧ out.2.peak ≤ spaceBound b

def finishEarly (b k : ℕ) : Answer q := (.inl k,bill r b 0 0)

def finishSelection (b : ℕ) : Answer q :=
  let a := paidSelection r l C b
  (.inr a.1,a.2)

theorem early_bound (k : ℕ) : within (scale r l M) (finishEarly r (scale r l M) k) := by
  obtain ⟨hn,hq,hp,_⟩ := scale_spec r l M
  exact bill_bound r hn hq hp (Nat.zero_le _) (Nat.zero_le _)

theorem finish_bound (h : 0 < q) :
    within (scale r l M) (finishSelection r l C (scale r l M)) := by
  obtain ⟨hn,hq,hp,hl,_⟩ := scale_spec r l M
  obtain ⟨ht,hs⟩ := selection_cap C l h hq hl
  exact bill_bound r hn hq hp ht hs

def explicitRun : Answer q :=
  let b := scale r (fun _ => 1) M
  match earlyCount r M with
  | some k => finishEarly r b k
  | none => finishSelection r (fun _ => 1) (compact M) b

open Preprocess in
theorem explicit_spec :
    within (scale r (fun _ => 1) M) (explicitRun r M) ∧
    match (explicitRun r M).1 with
    | .inl k => count M (pins (compilePins r)) = k
    | .inr s =>
      let D := compact M
      2 ≤ q ∧ Checks D ∧ count M (pins (compilePins r)) =
        count D (pins (compactTable M (compilePins r))) ∧
      spanList proj s = ⊤ ∧ s.length = 2*q-2 ∧ boxProd (cost D) s = Gstar D ∧
      ∀ B : List (V q), (∀ f ∈ B, Admissible f) →
        spanList (U q).mkQ B = ⊤ → boxProd (cost D) s ≤ boxProd (counter D) B := by
  have hs := earlyCount_spec r M
  unfold explicitRun
  cases he : earlyCount r M with
  | some k =>
    rw [he] at hs
    exact ⟨early_bound r _ M k,hs⟩
  | none =>
    rw [he] at hs
    obtain ⟨hq,_⟩ := hs
    have hp : preflight r M = true := by
      cases h : preflight r M
      · simp [earlyCount,h] at he
      · rfl
    have hc := compact_checks r M hp
    exact ⟨finish_bound r _ M _ (by omega),hq,hc,compact_count r M hp,
      explicit_optimal _ hq hc.2.2⟩

def binaryRun : Answer q :=
  let b := scale r l M
  match blockEarly r l M with
  | some k => finishEarly r b k
  | none => finishSelection r l M b

open Compressed in
theorem binary_spec (hq : 0 < q) (hl : ∀ j, 0 < l j) :
    within (scale r l M) (binaryRun r l M) ∧
    match (binaryRun r l M).1 with
    | .inl k => Fintype.card {X : Panel n q // verify r l M X = true} = k
    | .inr s =>
      2 ≤ q ∧ Local M ∧ (∑ i, M.r i = ∑ j, l j * M.c j) ∧
      spanList (project l) s = ⊤ ∧ s.length = 2*q-2 ∧ boxProd (cost M) s = GL l M := by
  unfold binaryRun
  cases he : blockEarly r l M with
  | some k => exact ⟨early_bound r l M k,blockEarly_count r l M hq hl he⟩
  | none =>
    obtain ⟨h,_,ht,hc⟩ := blockEarly_next r l M he
    exact ⟨finish_bound r l M M hq,h,hc,ht,choose_span M l hl hq,choose_length M l hl hq,
      choose_volume M l hl hq⟩

theorem pivot_fits {b : ℕ} (hq : q ≤ b) : width (2*q) b ≤ ramWidth b := by
  apply le_trans (b := width (2*b) b)
  · unfold width bits
    gcongr
  · unfold ramWidth
    omega

open ComplexityClasses

def FixedPoly (f : ℕ → ℕ) := ∃ p : Poly, ∀ b, p.eval b = f b

section Polynomial
local infixl:65 " +ₚ " => Poly.add
local infixl:70 " *ₚ " => Poly.mul

theorem preparation_polynomials : FixedPoly timeBound ∧ FixedPoly spaceBound := by
  let x := Poly.size
  let c := Poly.const
  let m := c 4 *ₚ x +ₚ c 2
  let d := c 2 *ₚ x
  let a := m *ₚ d
  let u := x +ₚ c 1
  let front := c 32 *ₚ (u *ₚ u +ₚ x +ₚ c 1)
  let cap := front +ₚ (c 2 *ₚ a +ₚ c 32 *ₚ (m +ₚ d +ₚ c 1))
  let w := cap +ₚ c 3 *ₚ x +ₚ c 8 +ₚ (c 2 *ₚ ((d +ₚ x) *ₚ d) +ₚ c 3)
  let prep := c 64 *ₚ (c 3 *ₚ (x *ₚ (x *ₚ d)) +ₚ u *ₚ u *ₚ (x +ₚ x +ₚ c 1) +ₚ x +ₚ c 1)
  let sel := c 32 *ₚ (m +ₚ d +ₚ a +ₚ m *ₚ m +ₚ (a +ₚ d *ₚ (c 5 *ₚ a)) +ₚ c 1)
  let price := c 32 *ₚ (w +ₚ c 1) *ₚ (w +ₚ c 1)
  exact ⟨⟨(prep +ₚ sel) *ₚ price,fun _ => rfl⟩,⟨cap *ₚ w,fun _ => rfl⟩⟩

end Polynomial
end Preparation

end TemporalFiber.SelectRun
