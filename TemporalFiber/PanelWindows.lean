module
public import TemporalFiber.JointDecode
public import TemporalFiber.EndpointPanels
public import Mathlib.Data.List.Sort
@[expose] public section
noncomputable section
namespace TemporalFiber.PanelWindows
open Blocks Groups EndpointPanels
open scoped Classical
variable {n T q A : ℕ} (L : Layout T q) (C : Margins n q)

def plan : List Block :=
  match q, L, C with
  | 0, _, _ => []
  | _+1, l, c => blocks l c none

def root := Groups.initial (A := ∑ i, C.r i) fun i =>
  ⟨C.r i, Nat.lt_succ_of_le (Finset.single_le_sum (f := C.r)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩

theorem lengths : (plan L C).map Block.L = List.ofFn (len L) := by
  cases q with
  | zero => simp [plan]
  | succ k =>
    rw [List.ofFn_succ]
    simp [plan,blocks,rest,tailBlocks,List.map_ofFn,Function.comp_def]

theorem positive (b : Block) (h : b ∈ plan L C) : 0 < b.L := by
  have e := List.mem_map_of_mem (f := Block.L) h
  rw [lengths,List.mem_ofFn] at e
  obtain ⟨j,hj⟩ := e
  rw [← hj]
  exact Blocks.positive L j

theorem fits (Y : Panel n q) :
    Fits (root C) (plan L C) (cols Y) ↔ compressed L C Y := by
  cases q with
  | zero =>
    simp [root,initial_spec,plan,cols,totals,scoreAt,compressed,weighted]
  | succ k => exact ordinary L C _ (fun _ => rfl) Y

def toColumns : {Y // compressed L C Y} ≃ {ss // Fits (root C) (plan L C) ss} := by
  refine Equiv.ofBijective (fun Y => ⟨cols Y.val,(fits L C _).mpr Y.property⟩) ?_
  constructor
  · exact fun _ _ h => Subtype.ext (cols_inj (congrArg Subtype.val h))
  · intro v
    have e := congrArg List.length (lengths L C)
    simp only [List.length_map,List.length_ofFn] at e
    obtain ⟨Y,hy⟩ := cols_onto v.val ((fits_length _ _ _ v.property.1).trans e)
    exact ⟨⟨Y,(fits L C Y).mp (hy.symm ▸ v.property)⟩,Subtype.ext hy⟩

theorem layout_order :
    (List.ofFn fun j => List.replicate (len L j) j).flatten = List.ofFn L.block := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · rw [List.pairwise_flatten]
    constructor
    · intro l hl
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact List.pairwise_replicate.mpr (.inr le_rfl)
    · rw [List.pairwise_ofFn]
      intro i j hij x hx y hy
      rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
      exact hij.le
  · exact List.pairwise_ofFn.mpr fun _ _ h => L.mono h.le
  · rw [List.perm_iff_count]
    intro j
    rw [List.count_flatten,List.map_ofFn,List.sum_ofFn,List.count_ofFn]
    simp [List.count_replicate,len]

def repeatCols : List ℕ → Columns n → List (Word n)
  | l::ls, S::ss => List.replicate l (fun i => decide (i ∈ S)) ++ repeatCols ls ss
  | _, _ => []

theorem repeat_eq (bs : List Block) (s : State n A) (v : Suffix bs s) :
    JointReversals.expand bs s v = repeatCols (bs.map Block.L) (Groups.columns bs s v) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [JointReversals.expand,Groups.columns,List.map_cons,repeatCols]
    dsimp only
    rw [ih]
    rfl

theorem repeat_panel (l : Fin q → ℕ) (Y : Panel n q) :
    repeatCols (List.ofFn l) (cols Y) =
      (List.ofFn fun j => List.replicate (l j) (fun i => Y i j)).flatten := by
  induction q with
  | zero => simp [cols,repeatCols]
  | succ k ih =>
    have e := ih (fun j => l j.succ) (fun i j => Y i j.succ)
    unfold cols at *
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,repeatCols,e]
    simp

theorem expand_panel (Y : Panel n q) :
    repeatCols (List.ofFn (len L)) (cols Y) = JointDecode.columns (Blocks.expand L Y) := by
  have e := congrArg (List.map (fun j i => Y i j)) (layout_order L)
  rw [repeat_panel]
  simpa [List.map_flatten,List.map_ofFn,Function.comp_def,JointDecode.columns,Blocks.expand] using e

variable {L C} {M : Margins n T} (hm : Matches L M C)

def compressedEquiv := (Groups.columnEquiv (plan L C) (root C)).trans (toColumns L C).symm

def panelEquiv := (compressedEquiv (L := L) (C := C)).trans (fiberEquiv L hm)

def model : JointDecode.Model (plan L C) (root C) M where
  panel v := (panelEquiv hm v).val
  valid v := (panelEquiv hm v).property
  expands v := by
    let Y := compressedEquiv (L := L) (C := C) v
    have e : cols Y.val = Groups.columns (plan L C) (root C) v :=
      congrArg Subtype.val ((toColumns L C).apply_symm_apply
        (Groups.columnEquiv (plan L C) (root C) v))
    rw [repeat_eq,lengths,← e]
    exact expand_panel L Y.val

open ReversalCode (count)
include hm in
theorem joint (a c : ℕ) :
    JointDecode.frequency (plan L C) (root C) M a c =
      (Finset.univ.filter fun P : {P // realizes P M} =>
        count P.val true = a ∧ count P.val false = c).card :=
  JointDecode.fiber (model hm) (positive L C) (panelEquiv hm) (fun _ => rfl) a c

include hm in
theorem total (j : ℕ) :
    (Reversals.dp (plan L C) false (hist (root C)) (allocation (root C) ∅)).coeff j =
      (Finset.univ.filter fun P : {P // realizes P M} =>
        count P.val true + count P.val false = j).card := by
  rw [Reversals.coefficient]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Equiv.sum_comp (panelEquiv hm)]
  apply Finset.sum_congr rfl
  intro v _
  have e (d) : count (panelEquiv hm v).val d =
      JointReversals.reversals (plan L C) (root C) false ∅ v d :=
    (JointDecode.counts_eq (model hm) v d).symm.trans
      (congrFun (JointReversals.windows_eq _ _ _ _ v (positive L C)) d)
  simp only [e,JointReversals.diagonal_count]

include hm in
theorem outside {a : ℕ} (ha : ReversalCode.U M < a) (c : ℕ) :
    JointDecode.frequency (plan L C) (root C) M a c = 0 := by
  rw [joint hm,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro P _ h
  exact ha.not_ge (h.1 ▸ ReversalCode.count_le P.property)

include hm in
theorem empty (h : ¬∃ P, realizes P M) (a c : ℕ) :
    JointDecode.frequency (plan L C) (root C) M a c = 0 := by
  rw [joint hm,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact fun P _ _ => h ⟨_,P.property⟩

end TemporalFiber.PanelWindows
