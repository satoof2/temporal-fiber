module
public import TemporalFiber.Core
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace TemporalFiber.Difference
open Finset
noncomputable section

def factor (n a : ℕ) : ℤ := (-1 : ℤ) ^ (n-a) * n.choose a
def moment (n j : ℕ) : ℤ := ∑ a ∈ range (n+1), factor n a * (a : ℤ)^j

theorem moment_lt {j n : ℕ} (h : j < n) : moment n j = 0 := by
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  simpa [moment, factor, zsmul_eq_mul] using e

theorem moment_self (n : ℕ) : moment n n = n.factorial := by
  have e := congrFun (fwdDiff_iter_eq_factorial (R := ℤ) (n := n)) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  simpa [moment, factor, zsmul_eq_mul] using e

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (b a j : ι → ℕ)

def grid := Fintype.piFinset fun i => range (b i + 1)
def degree := ∑ i, b i
def signWeight : ℤ := (-1 : ℤ) ^ (degree b - degree a) * ∏ i, (Nat.choose (b i) (a i) : ℤ)
def value : ℤ := ∏ i, (a i : ℤ) ^ j i
def scale : ℤ := ∏ i, ((b i).factorial : ℤ)

theorem signWeight_eq (ha : a ∈ grid b) : signWeight b a = ∏ i, factor (b i) (a i) := by
  have h : ∀ i, a i ≤ b i := by
    simpa [grid, Fintype.mem_piFinset, Nat.lt_succ_iff] using ha
  unfold signWeight degree factor
  rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_tsub_distrib _ (fun i _ => h i)]

theorem grid_moment :
    (∑ a ∈ grid b, signWeight b a * value a j) = ∏ i, moment (b i) (j i) := by
  unfold moment
  rw [prod_univ_sum (fun i => range (b i + 1))
    (fun i x => factor (b i) x * (x : ℤ) ^ j i)]
  apply sum_congr rfl
  intro a ha
  rw [signWeight_eq b a ha, prod_mul_distrib]
  rfl

theorem monomial (h : degree j = degree b) :
    (∑ a ∈ grid b, signWeight b a * value a j) = if j = b then scale b else 0 := by
  rw [grid_moment]
  split
  · subst j
    simp [moment_self, scale]
  · rename_i hn
    have hex : ∃ i, j i < b i := by
      by_contra! he
      apply hn
      funext i
      by_contra ne
      have lt := sum_lt_sum (s := univ) (f := b) (g := j) (fun x _ => he x)
        ⟨i, mem_univ _, lt_of_le_of_ne (he i) (Ne.symm ne)⟩
      exact lt.ne h.symm
    obtain ⟨i, hi⟩ := hex
    exact prod_eq_zero (mem_univ i) (moment_lt hi)

open Polynomial
variable {τ : Type*} (s : Finset τ) (e : τ → ι → ℕ) (c : τ → ℤ)

/-- Coefficient of x^b in a finite expansion. Terms may repeat. -/
def targetCoeff : ℤ := ∑ t ∈ s, if e t = b then c t else 0

/-- Substitute xᵢ = z aᵢ in each term of the expansion. -/
def scaledPolynomial : Polynomial ℤ :=
  ∑ t ∈ s, Polynomial.monomial (degree (e t)) (c t * value a (e t))

theorem weighted_term (m : ℤ) :
    (∑ a ∈ grid b, signWeight b a *
      (Polynomial.monomial (degree j) (m * value a j)).coeff (degree b)) =
      scale b * (if j = b then m else 0) := by
  by_cases h : degree j = degree b
  · simp only [h, coeff_monomial_same]
    simp_rw [mul_left_comm (signWeight b _) m]
    rw [← mul_sum, monomial b j h]
    split <;> simp [mul_comm]
  · have ne : j ≠ b := fun he => h (congrArg degree he)
    simp [coeff_monomial, Ne.symm h, ne]

/-- Equation (6) over the integers, with the factorial denominator cleared. -/
theorem difference_formula :
    scale b * targetCoeff b s e c =
      ∑ a ∈ grid b, signWeight b a *
        (scaledPolynomial a s e c).coeff (degree b) := by
  simp only [targetCoeff, scaledPolynomial, finsetSum_coeff, mul_sum]
  rw [sum_comm (s := grid b)]
  exact sum_congr rfl fun t _ => (weighted_term b (e t) (c t)).symm

end
end TemporalFiber.Difference
