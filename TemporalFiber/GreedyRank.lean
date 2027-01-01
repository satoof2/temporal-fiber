module
public import TemporalFiber.Core
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Field.Rat

@[expose] public section
namespace TemporalFiber
noncomputable section
open Module Submodule
variable {α β E : Type*} [AddCommGroup E] [Module ℚ E]
variable (v : α → E) (w : α → ℕ)

def spanList (L : List α) := span ℚ (v '' {x | x ∈ L})
def low (u : ℕ) (L : List α) := L.filter fun x => decide (w x ≤ u)
def WeightSorted (L : List α) := L.Pairwise fun x y => w x ≤ w y

open Classical in
def select (L : List α) : List α :=
  L.foldl (fun S x => if v x ∈ spanList v S then S else S ++ [x]) []

theorem spanList_append (L : List α) (x : α) :
    spanList v (L ++ [x]) = spanList v L ⊔ span ℚ {v x} := by
  have h : {y | y ∈ L ++ [x]} = {y | y ∈ L} ∪ ({x} : Set α) := by ext; simp [or_comm]
  rw [spanList, h, Set.image_union, Set.image_singleton, span_union]
  rfl

open Classical in
theorem select_append (L : List α) (x : α) :
    select v (L ++ [x]) = if v x ∈ spanList v (select v L) then select v L
      else select v L ++ [x] := by unfold select; rw [List.foldl_append]; rfl

theorem select_sublist (L : List α) : (select v L).Sublist L := by
  induction L using List.reverseRecOn with
  | nil => exact List.Sublist.refl _
  | append_singleton =>
    rw [select_append]
    split
    · exact (by assumption : (select v _).Sublist _).trans (List.sublist_append_left ..)
    · apply List.Sublist.append_right
      assumption

theorem span_select (L : List α) : spanList v (select v L) = spanList v L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton _ _ ih =>
    rw [select_append, spanList_append, ih]
    split
    · rename_i h
      rw [ih, sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
    · rw [spanList_append, ih]

theorem low_all {L : List α} {u : ℕ} (h : ∀ x ∈ L, w x ≤ u) : low w u L = L := by
  exact List.filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)

theorem low_select (u : ℕ) {L : List α} (hs : WeightSorted w L) :
    low w u (select v L) = select v (low w u L) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton _ _ ih =>
    rename_i L x
    simp [WeightSorted, List.pairwise_append] at hs
    by_cases hx : w x ≤ u
    · have ha : ∀ y ∈ L ++ [x], w y ≤ u := by
        intro y hy
        simp at hy
        rcases hy with h|rfl
        · exact (hs.2 y h).trans hx
        · exact hx
      rw [low_all w ha, low_all w (fun y hy => ha y ((select_sublist v _).subset hy))]
    · rw [select_append]
      split <;> simp [low, hx, show (select v L).filter (fun y => decide (w y ≤ u)) =
        select v (low w u L) from ih hs.1]

variable [FiniteDimensional ℚ E]

theorem finrank_select (L : List α) : finrank ℚ (spanList v L) = (select v L).length := by
  induction L using List.reverseRecOn with
  | nil =>
    have e : {x : α | x ∈ ([] : List α)} = ∅ := by ext; simp
    rw [spanList, e, Set.image_empty, span_empty]
    simp [select]
  | append_singleton _ _ ih =>
    rw [select_append, spanList_append, span_select]
    split
    · rename_i h
      rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h), ih]
    · rename_i h
      rw [finrank_sup_span_singleton h, ih]
      simp

theorem length_low_select (u : ℕ) {L : List α} (hs : WeightSorted w L) :
    (low w u (select v L)).length = finrank ℚ (spanList v (low w u L)) := by
  rw [low_select v w u hs, finrank_select]

variable (c : β → ℕ)

theorem low_empty {u : ℕ} {L : List α} (h : ∀ x ∈ L, u < w x) : low w u L = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  simp [low] at hx
  exact (h x hx.1).not_ge hx.2

theorem weights_of_threshold {L : List α} {B : List β}
    (hs : WeightSorted w L) (hb : WeightSorted c B) (hl : L.length = B.length)
    (hc : ∀ u, (low c u B).length ≤ (low w u L).length) :
    List.Forall₂ (fun x y => w x ≤ c y) L B := by
  induction L generalizing B with
  | nil => cases B <;> simp_all
  | cons x L ih =>
    cases B with
    | nil => simp at hl
    | cons y B =>
      rw [WeightSorted, List.pairwise_cons] at hs
      have hxy : w x ≤ c y := by
        by_contra! h
        have he := low_empty w (u := c y) (L := x :: L) (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact h
          · exact h.trans_le (hs.1 z hz))
        specialize hc (c y)
        rw [he] at hc
        simp [low] at hc
      rw [WeightSorted, List.pairwise_cons] at hb
      refine List.Forall₂.cons hxy (ih hs.2 hb.2 (by simpa using hl) ?_)
      intro u
      specialize hc u
      by_cases hy : c y ≤ u
      · simpa [low, hy, hxy.trans hy] using hc
      · have he := low_empty c (u := u) (L := B) (fun z hz => (lt_of_not_ge hy).trans_le (hb.1 z hz))
        simp [he]

def boxProd (L : List α) := (L.map (fun x => 1 + w x)).prod

theorem boxProd_mono {L : List α} {B : List β}
    (h : List.Forall₂ (fun x y => w x ≤ c y) L B) : boxProd w L ≤ boxProd c B := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih =>
    simp only [boxProd, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.add_le_add_left h _) ih

theorem boxProd_sublist {L S : List α} (h : S.Sublist L) : boxProd w S ≤ boxProd w L := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih =>
    simp only [boxProd, List.map_cons, List.prod_cons, add_mul, one_mul]
    exact ih.trans (Nat.le_add_right ..)
  | cons_cons x _ ih =>
    simp only [boxProd, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul_left _ ih

variable (b : β → E)

theorem select_weights {L : List α} {B : List β}
    (hs : WeightSorted w L) (ht : WeightSorted c B)
    (hL : spanList v L = ⊤) (hB : spanList b B = ⊤)
    (h : ∀ u, spanList b (low c u B) ≤ spanList v (low w u L)) :
    List.Forall₂ (fun x y => w x ≤ c y) (select v L) (select b B) := by
  apply weights_of_threshold w c
  · exact List.Pairwise.sublist (select_sublist v L) hs
  · exact List.Pairwise.sublist (select_sublist b B) ht
  · rw [← finrank_select, ← finrank_select, hL, hB]
  · intro u
    rw [length_low_select v w u hs, length_low_select b c u ht]
    exact Submodule.finrank_mono (h u)

omit [FiniteDimensional ℚ E] in
theorem spanList_perm {L S : List α} (h : L.Perm S) : spanList v L = spanList v S := by
  have e : {x | x ∈ L} = {x | x ∈ S} := by ext; exact h.mem_iff
  rw [spanList, spanList, e]

theorem prod_le_of_threshold_span {L : List α} {B : List β}
    (hs : WeightSorted w L) (hL : spanList v L = ⊤) (hB : spanList b B = ⊤)
    (h : ∀ u, spanList b (low c u B) ≤ spanList v (low w u L)) :
    boxProd w (select v L) ≤ boxProd c B := by
  let le := fun x y => decide (c x ≤ c y)
  let S := B.mergeSort le
  have hp : S.Perm B := List.mergeSort_perm _ _
  have ht : WeightSorted c S := by
    have t := List.pairwise_mergeSort (le := le)
      (fun x y z => by simp [le]; omega)
      (fun x y => by simp [le]; omega) B
    simpa [WeightSorted, S, le] using t
  have he : boxProd c S = boxProd c B := (hp.map (fun x => 1 + c x)).prod_eq
  rw [← he]
  apply le_trans _ (boxProd_sublist c (select_sublist b S))
  apply boxProd_mono w c
  apply select_weights v w c b hs ht hL ((spanList_perm b hp).trans hB)
  intro u
  unfold low
  rw [spanList_perm b (hp.filter _)]
  exact h u

end
end TemporalFiber
