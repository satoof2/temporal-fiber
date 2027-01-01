module
public import TemporalFiber.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace TemporalFiber.UpperRank
noncomputable section
open Finset
variable {N B : ℕ}

/-- Upper-tail rank with the entire tie class counted. -/
def rank (s : Fin N → ℝ) (i : Fin N) : ℕ :=
  #(univ.filter fun j => s i ≤ s j)

def pValue (s : Fin N → ℝ) (i : Fin N) : ℝ := (rank s i : ℝ) / N

def rejected (s : Fin N → ℝ) (a : ℝ) :=
  univ.filter fun i => pValue s i ≤ a

theorem numerator (s : Fin (B+1) → ℝ) :
    rank s 0 = 1 + #(univ.filter fun j : Fin B => s 0 ≤ s j.succ) := by
  simp only [rank, card_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem observed (s : Fin (B+1) → ℝ) :
    pValue s 0 =
      (1 + (#(univ.filter fun j : Fin B => s 0 ≤ s j.succ) : ℝ)) / (B+1 : ℝ) := by
  simp [pValue, numerator]

/-- Any choice of strict predecessors at a tied score gives a smaller
or equal rank. The diagonal is counted regardless of that choice. -/
theorem tie_bound (s : Fin N → ℝ) (i : Fin N)
    (before : Fin N → Fin N → Prop) [DecidableRel before] :
    1 + #(univ.filter fun j => s i < s j ∨
      (s i = s j ∧ j ≠ i ∧ before j i)) ≤ rank s i := by
  let A := univ.filter fun j => s i < s j ∨ (s i = s j ∧ j ≠ i ∧ before j i)
  have hn : i ∉ A := by simp [A]
  rw [Nat.add_comm, ← card_insert_of_notMem hn]
  apply card_le_card
  intro j hj
  rw [mem_filter]
  refine ⟨mem_univ _,?_⟩
  rcases mem_insert.mp hj with rfl | h
  · exact le_rfl
  rcases (mem_filter.mp h).2 with hlt | he
  · exact hlt.le
  · exact he.1.le

theorem rank_perm (s : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    rank (s ∘ π) i = rank s (π i) := by
  simp only [rank, card_filter, Function.comp_apply]
  exact Equiv.sum_comp π (fun j => if s (π i) ≤ s j then 1 else 0)

theorem pValue_perm (s : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    pValue (s ∘ π) i = pValue s (π i) := by rw [pValue,rank_perm,pValue]

/-- A deterministic bound, including an empty rejection set. -/
theorem card_bound (s : Fin N → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ((rejected s a).card : ℝ) ≤ a * N := by
  rcases (rejected s a).eq_empty_or_nonempty with he | hn
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg ha (Nat.cast_nonneg _)
  obtain ⟨i,hi,hmin⟩ := exists_min_image (rejected s a) s hn
  have sub : (rejected s a).card ≤ rank s i :=
    card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,hmin j hj⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  exact (Nat.cast_le.mpr sub).trans ((div_le_iff₀ hN).mp (mem_filter.mp hi).2)

theorem all_tied (s : Fin N → ℝ) (i : Fin N) (h : ∀ j, s j = s i) :
    rank s i = N := by
  have e : (univ.filter fun j => s i ≤ s j) = univ :=
    filter_true_of_mem (fun j _ => (h j).symm.le)
  rw [rank,e,card_univ,Fintype.card_fin]

theorem no_draws (s : Fin 1 → ℝ) : pValue s 0 = 1 := by
  simp [pValue, numerator (B := 0)]

end
end TemporalFiber.UpperRank
