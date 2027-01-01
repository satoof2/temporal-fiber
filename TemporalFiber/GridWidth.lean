module
public import TemporalFiber.BitBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace TemporalFiber.GridWidth
open Finset

variable {ι : Type*} [Fintype ι] {n T K j : ℕ}

theorem degree_bound {β : Type*} [Fintype β] (b : β → ι → ℕ)
    (hb : ∀ t, ∑ i, b t i ≤ n) (ht : Fintype.card β ≤ T-1) :
    ∑ t, ∑ i, b t i ≤ n*(T-1) := by
  calc
    _ ≤ ∑ _t : β, n := sum_le_sum fun t _ => hb t
    _ = n * Fintype.card β := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ht

def coeff (n T j : ℕ) := 2^(n*T) * max 1 n ^ j

theorem monomial (a : Fin j → ℕ) (ha : ∀ i, a i ≤ n) :
    ∏ i, a i ≤ max 1 n ^ j := by
  simpa using (prod_le_prod (s := univ) (f := a) (g := fun _ => max 1 n)
    fun i _ => (ha i).trans (le_max_right _ _))

/-- The terms retained in a row prefix or partial convolution inject into
padded bit strings. Pins and partial accumulation may discard arbitrary terms. -/
theorem partial_coeff {α : Type*} (s : Finset α) (code : α → Word (n*T))
    (inj : Set.InjOn code s) (w : α → ℕ) (hw : ∀ x ∈ s, w x ≤ max 1 n ^ j) :
    ∑ x ∈ s, w x ≤ coeff n T j := by
  have hc : s.card ≤ 2^(n*T) := by
    simpa [Word, Fintype.card_fun] using BitBounds.suffix_count (h := n*T)
      (fun x : ↥s => code x) (fun x y h => Subtype.ext (inj x.property y.property h))
  calc
    _ ≤ ∑ _x ∈ s, max 1 n ^ j := sum_le_sum hw
    _ = s.card * max 1 n ^ j := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

variable [DecidableEq ι]
def grid (b : ι → ℕ) := Fintype.piFinset fun i => range (b i + 1)
def weight (b a : ι → ℕ) := ∏ i, (b i).choose (a i)

theorem mass (b : ι → ℕ) :
    ∑ a ∈ grid b, weight b a = 2^(∑ i, b i) := by
  unfold grid weight
  rw [← prod_univ_sum (fun i => range (b i + 1)) (fun i x => (b i).choose x)]
  simp only [Nat.sum_range_choose, prod_pow_eq_pow_sum]

theorem signed_partial (b : ι → ℕ) (hb : ∑ i, b i = K)
    (s : Finset (ι → ℕ)) (hs : s ⊆ grid b) (v : (ι → ℕ) → ℤ)
    (hv : ∀ a ∈ s, (v a).natAbs ≤ weight b a * coeff n T K) :
    (∑ a ∈ s, v a).natAbs ≤ 2^K * coeff n T K := by
  apply (Int.natAbs_sum_le s v).trans
  apply (sum_le_sum hv).trans
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  rw [← hb, ← mass]
  exact sum_le_sum_of_subset hs

omit [DecidableEq ι] in
theorem denominator (b : ι → ℕ) (hb : ∑ i, b i = K) :
    1 ≤ ∏ i, (b i).factorial ∧ (∏ i, (b i).factorial) ≤ 2^(K*K) := by
  constructor
  · simpa using (prod_le_prod (s := univ) (f := fun _ : ι => 1)
      (g := fun i => (b i).factorial) fun i _ => Nat.factorial_pos _)
  calc
    _ ≤ ∏ i, (2^K : ℕ) ^ b i := by
      apply prod_le_prod
      intro i _
      have hi : b i ≤ K := hb ▸ single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact (b i).factorial_le_pow.trans (Nat.pow_le_pow_left (hi.trans K.lt_two_pow_self.le) _)
    _ = _ := by rw [prod_pow_eq_pow_sum, hb, ← pow_mul]

def width (n T K : ℕ) := K + n*T + n*K + K*K + 1

theorem numerator_width {x : ℕ} (hx : x ≤ 2^K * coeff n T K) :
    x.size ≤ width n T K := by
  have hm : max 1 n ≤ 2^n := max_le (Nat.one_le_pow _ _ (by decide)) n.lt_two_pow_self.le
  have h := hx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm K)))
  rw [← pow_mul, ← pow_add, ← pow_add] at h
  have := BitBounds.count_width h
  unfold width
  omega

theorem divisor_width {x : ℕ} (hx : x ≤ 2^(K*K)) (n T : ℕ) :
    x.size ≤ width n T K := by
  have := BitBounds.count_width hx
  unfold width
  omega

theorem division_width (x : ℤ) (d : ℕ) (hx : x.natAbs ≤ 2^K * coeff n T K) :
    (x.natAbs / d).size ≤ width n T K :=
  numerator_width ((Nat.div_le_self _ _).trans hx)

theorem term_bound {a : ℕ} {z : ℤ} (hz : z.natAbs ≤ coeff n T K) (e : ℕ) :
    ((-1 : ℤ)^e * (a : ℤ) * z).natAbs ≤ a * coeff n T K := by
  simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.mul_le_mul_left a hz

theorem coeff_width {x : ℕ} (hx : x ≤ coeff n T j) (hj : j ≤ K) :
    x.size ≤ width n T K := by
  apply numerator_width
  exact hx.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (le_max_left 1 n) hj)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

theorem polynomial_width (hk : K ≤ n*(T-1)) :
    width n T K ≤ width n T (n*T) := by
  have h := hk.trans (Nat.mul_le_mul_left n (Nat.sub_le T 1))
  have h₁ := Nat.mul_le_mul_left n h
  have h₂ := Nat.mul_le_mul h h
  unfold width
  omega

end TemporalFiber.GridWidth
