module
public import TemporalFiber.Core
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
namespace TemporalFiber.Windows
open Finset Polynomial

def ways (m u v j : ℕ) : ℕ :=
  if j ≤ v then u.choose j * (m - u).choose (v - j) else 0

theorem count {α : Type*} [DecidableEq α] {S U : Finset α} (hu : U ⊆ S) (v j : ℕ) :
    #((S.powersetCard v).filter fun A => #(A ∩ U) = j) = ways #S #U v j := by
  unfold ways
  split
  next hj =>
    rw [← card_sdiff_of_subset hu, ← card_powersetCard, ← card_powersetCard, ← card_product]
    refine card_bij' (fun A _ => (A ∩ U, A \ U)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro A ha
      simp only [mem_filter, mem_powersetCard] at ha
      simp only [mem_product, mem_powersetCard, card_sdiff, inter_comm U A, ha.1.2, ha.2]
      grind
    · rintro ⟨A,B⟩ hab
      simp only [mem_product, mem_powersetCard] at hab
      have hd : Disjoint A B := by rw [disjoint_left]; grind
      have he : (A ∪ B) ∩ U = A := by ext; grind
      simp only [mem_filter, mem_powersetCard, card_union_of_disjoint hd, he]
      grind
    · intro A _
      ext; grind
    · rintro ⟨A,B⟩ hab
      simp only [mem_product, mem_powersetCard] at hab
      apply Prod.ext <;> ext <;> grind
  next hj =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro A ha
    simp only [mem_filter, mem_powersetCard] at ha
    have : #(A ∩ U) ≤ #A := card_le_card inter_subset_left
    omega

noncomputable def B (m u v : ℕ) : ℕ[X] :=
  ∑ j ∈ range (v + 1), C (ways m u v j) * X ^ j

theorem coeff_B (m u v j : ℕ) : (B m u v).coeff j = ways m u v j := by
  simp only [B, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j ≤ v
  · simp [Nat.lt_succ_of_le hj]
  · simp [hj, ways]

theorem eval_one {m u : ℕ} (hu : u ≤ m) (v : ℕ) :
    (B m u v).eval 1 = m.choose v := by
  have h := Nat.add_choose_eq u (m - u) v
  rw [Nat.add_sub_of_le hu, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  simp only [B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  apply sum_congr rfl
  intro j hj
  exact ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))

end TemporalFiber.Windows
