module
public import TemporalFiber.ConditionalPanel
public import TemporalFiber.ExchangeableTest
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
namespace TemporalFiber.ConditionalTest
noncomputable section
open ConditionalPanel ExchangeableTest Finset

variable {n T : ℕ} {M : Margins n T} (B : ℕ) (q : Fiber M → ℝ)

/-- Observation at zero, followed by B independent uniform draws with replacement. -/
def joint (x : Fin (B + 1) → Fiber M) : ℝ :=
  q (x 0) * ∏ _ : Fin B, (1 / (Fintype.card (Fiber M) : ℝ))

variable (hq : ∀ y, q y = 1 / (Fintype.card (Fiber M) : ℝ))
include hq

theorem joint_eq (x : Fin (B + 1) → Fiber M) :
    joint B q x = 1 / (Fintype.card (Fiber M) : ℝ) ^ (B + 1) := by
  rw [joint, hq, prod_const, card_univ, Fintype.card_fin, ← pow_succ', div_pow, one_pow]

theorem joint_nonneg (x : Fin (B + 1) → Fiber M) : 0 ≤ joint B q x := by
  rw [joint_eq B q hq]
  exact div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)

theorem joint_total (h : Nonempty (Fiber M)) : ∑ x, joint B q x = 1 := by
  have hc : (0 : ℝ) < Fintype.card (Fiber M) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)
  simp only [joint_eq B q hq, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_div_assoc, mul_one, div_self (pow_ne_zero _ hc.ne')]

theorem joint_exchangeable : Exchangeable (joint B q) := by
  intro π x
  rw [joint_eq B q hq, joint_eq B q hq]

/-- Every event on the vector of scores has permutation-invariant probability. -/
theorem score_exchangeable (S : Panel n T → ℝ) (π : Equiv.Perm (Fin (B + 1)))
    (E : Set (Fin (B + 1) → ℝ)) :
    (∑ x : Fin (B + 1) → Fiber M, E.indicator (fun _ => joint B q x)
      ((fun i => S (x i).val) ∘ π)) =
    ∑ x : Fin (B + 1) → Fiber M, E.indicator (fun _ => joint B q x)
      (fun i => S (x i).val) := by
  refine Eq.trans ?_ (Equiv.sum_comp (permute (D := Fiber M) π)
    (fun x => E.indicator (fun _ => joint B q x) (fun i => S (x i).val)))
  apply sum_congr rfl
  intro x _
  simp only [joint_eq B q hq]
  rfl

theorem uniform_level (h : Nonempty (Fiber M)) (S : Panel n T → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ x ∈ univ.filter (fun x : Fin (B + 1) → Fiber M =>
      pMC (fun y => S y.val) x ≤ a), joint B q x) ≤ a :=
  super_uniform (joint_nonneg B q hq) (joint_total B q hq h)
    (joint_exchangeable B q hq) (fun y => S y.val) ha

omit hq in
theorem conditional_level (θ : Parameters n T) (h : 0 < mass θ M)
    (S : Panel n T → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ x ∈ univ.filter (fun x : Fin (B + 1) → Fiber M =>
      pMC (fun y => S y.val) x ≤ a),
      joint B (fun y : Fiber M => prob θ y.val / mass θ M) x) ≤ a :=
  uniform_level B _ (conditional_uniform θ M h) ((mass_pos_iff θ M).mp h) S ha

end
end TemporalFiber.ConditionalTest
