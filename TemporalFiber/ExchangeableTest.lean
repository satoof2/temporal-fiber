module
public import TemporalFiber.UpperRank
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace TemporalFiber.ExchangeableTest
noncomputable section
open Finset UpperRank

variable {D : Type*} [Fintype D] {N B : ℕ}

def Exchangeable (w : (Fin N → D) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) x, w (x ∘ π) = w x

def rejection (w : (Fin N → D) → ℝ) (S : D → ℝ) (a : ℝ) (i : Fin N) :=
  ∑ x, if pValue (S ∘ x) i ≤ a then w x else 0

def permute (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N → D) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem rejection_eq {w : (Fin N → D) → ℝ} (hw : Exchangeable w)
    (S : D → ℝ) (a : ℝ) (i j : Fin N) :
    rejection w S a i = rejection w S a j := by
  let π := Equiv.swap i j
  unfold rejection
  rw [← Equiv.sum_comp (permute (D := D) π) (fun x => if pValue (S ∘ x) i ≤ a then w x else 0)]
  apply sum_congr rfl
  intro x _
  change (if pValue ((S ∘ x) ∘ π) i ≤ a then w (x ∘ π) else 0) = _
  rw [pValue_perm,hw π,show π i = j from Equiv.swap_apply_left i j]

theorem sum_rejection (w : (Fin N → D) → ℝ) (S : D → ℝ) (a : ℝ) :
    ∑ i, rejection w S a i = ∑ x, ((rejected (S ∘ x) a).card : ℝ) * w x := by
  unfold rejection
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem level {w : (Fin N → D) → ℝ} (hn : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (hw : Exchangeable w)
    (S : D → ℝ) {a : ℝ} (ha : 0 ≤ a) (i : Fin N) :
    rejection w S a i ≤ a := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  apply (mul_le_mul_iff_left₀ hN).mp
  calc
    _ = ∑ _ : Fin N, rejection w S a i := by simp [mul_comm]
    _ = ∑ j, rejection w S a j := sum_congr rfl fun j _ => rejection_eq hw S a i j
    _ = _ := sum_rejection w S a
    _ ≤ ∑ x, (a * N) * w x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (card_bound (S ∘ x) ha) (hn x)
    _ = _ := by rw [← mul_sum,ht,mul_one,mul_comm]

/-- Equation (4), with the observed sample at zero and ties counted in full. -/
def pMC (S : D → ℝ) (x : Fin (B+1) → D) : ℝ :=
  (1 + (#(univ.filter fun j : Fin B => S (x 0) ≤ S (x j.succ)) : ℝ)) / (B+1 : ℝ)

theorem super_uniform {w : (Fin (B+1) → D) → ℝ} (hn : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (hw : Exchangeable w) (S : D → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ x ∈ univ.filter (fun x => pMC S x ≤ a), w x) ≤ a := by
  rw [sum_filter]
  have h := level hn ht hw S ha 0
  simp only [rejection, observed, Function.comp_apply] at h
  exact h

end
end TemporalFiber.ExchangeableTest
