module
public import TemporalFiber.Core
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TemporalFiber
noncomputable section
open Module
variable {T : ℕ}

abbrev FeatureCoeffs (T : ℕ) := ℚ × (Fin T → ℚ) × (Boundary T → ℚ)
def bitQ (a : Bool) : ℚ := a.toNat
def features (T : ℕ) : FeatureCoeffs T →ₗ[ℚ] (Word T → ℚ) where
  toFun c w := c.1 + (∑ i, c.2.1 i * bitQ (w i)) +
    ∑ t, c.2.2 t * (bitQ (w (left t)) * bitQ (w (right t)))
  map_add' := by
    intros
    funext w
    simp [add_mul, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intros
    funext w
    simp [mul_add, Finset.mul_sum, mul_assoc]

def zeroWord (T : ℕ) : Word T := fun _ => false
def singleWord (i : Fin T) : Word T := fun j => decide (j = i)
def pairWord (t : Boundary T) : Word T := fun j => decide (j = left t ∨ j = right t)

variable (c : FeatureCoeffs T)

@[simp] theorem features_zero : features T c (zeroWord T) = c.1 := by
  simp [features, zeroWord, bitQ]

theorem features_single (i : Fin T) :
    features T c (singleWord i) - features T c (zeroWord T) = c.2.1 i := by
  have h (t : Boundary T) :
      bitQ (singleWord i (left t)) * bitQ (singleWord i (right t)) = 0 := by
    by_cases e : left t = i
    · have ne : right t ≠ i := by rw [← e]; unfold right left; simp
      simp [singleWord, ne, bitQ]
    · simp [singleWord, e, bitQ]
  rw [features_zero]
  simp only [features, LinearMap.coe_mk, AddHom.coe_mk, h, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp [bitQ, singleWord]
  · intro j _ hj
    simp [bitQ, singleWord, hj]
  · simp

theorem features_pair (t : Boundary T) :
    features T c (pairWord t) - features T c (singleWord (left t)) -
    features T c (singleWord (right t)) + features T c (zeroWord T) = c.2.2 t := by
  have h (u : Boundary T) : bitQ (pairWord t (left u)) * bitQ (pairWord t (right u)) =
      if u = t then 1 else 0 := by
    rcases lt_trichotomy u t with e|e|e
    · have a : left u ≠ left t := by simp only [left, ne_eq, Fin.mk.injEq]; simp only [Fin.lt_def] at e; omega
      have b : left u ≠ right t := by simp only [left, right, ne_eq, Fin.mk.injEq]; simp only [Fin.lt_def] at e; omega
      simp [pairWord, bitQ, a, b, e.ne]
    · subst u; simp [pairWord, bitQ]
    · have a : right u ≠ left t := by simp only [left, right, ne_eq, Fin.mk.injEq]; simp only [Fin.lt_def] at e; omega
      have b : right u ≠ right t := by simp only [right, ne_eq, Fin.mk.injEq]; simp only [Fin.lt_def] at e; omega
      simp [pairWord, bitQ, a, b, e.ne']
  have g (i : Fin T) : bitQ (pairWord t i) =
      (if i = left t then 1 else 0) + (if i = right t then 1 else 0) := by
    have ne : left t ≠ right t := by unfold left right; simp
    by_cases a : i = left t
    · subst i; simp [pairWord, bitQ, ne]
    by_cases b : i = right t <;> simp [pairWord, bitQ, a, b, ne.symm]
  rw [sub_eq_iff_eq_add.mp (features_single c (left t)),
    sub_eq_iff_eq_add.mp (features_single c (right t)), features_zero]
  simp only [features, LinearMap.coe_mk, AddHom.coe_mk, h]
  simp [g, mul_add, Finset.sum_add_distrib, mul_ite]
  ring

def extractFeatures (f : Word T → ℚ) : FeatureCoeffs T :=
  (f (zeroWord T), fun i => f (singleWord i) - f (zeroWord T),
    fun t => f (pairWord t) - f (singleWord (left t)) -
      f (singleWord (right t)) + f (zeroWord T))

theorem extract_features : extractFeatures (features T c) = c := by
  exact Prod.ext (features_zero c) (Prod.ext (funext (features_single c)) (funext (features_pair c)))

theorem features_injective (T : ℕ) : Function.Injective (features T) :=
  Function.LeftInverse.injective (fun c => extract_features c)

abbrev V (T : ℕ) := LinearMap.range (features T)
def affineScore (T : ℕ) : (ℚ × ℚ) →ₗ[ℚ] V T :=
  (features T).rangeRestrict.comp
    (show (ℚ × ℚ) →ₗ[ℚ] FeatureCoeffs T from
    { toFun := fun p => (p.1, fun _ => p.2, 0)
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl })

abbrev U (T : ℕ) := LinearMap.range (affineScore T)
abbrev Q (T : ℕ) := V T ⧸ U T

theorem finrank_V (h : 2 ≤ T) : finrank ℚ (V T) = 2*T := by
  rw [V, LinearMap.finrank_range_of_inj (features_injective T)]
  simp [FeatureCoeffs, finrank_prod, Boundary]
  omega

theorem finrank_U (h : 2 ≤ T) : finrank ℚ (U T) = 2 := by
  have inj : Function.Injective (affineScore T) := by
    intro x y e
    have a := @features_injective T (x.1, fun _ => x.2, 0) (y.1, fun _ => y.2, 0) (congrArg Subtype.val e)
    exact Prod.ext (congrArg (fun p : FeatureCoeffs T => p.1) a) (congrArg (fun p : FeatureCoeffs T => p.2.1 ⟨0, by omega⟩) a)
  rw [U, LinearMap.finrank_range_of_inj inj]
  simp [finrank_prod]

theorem finrank_Q (h : 2 ≤ T) : finrank ℚ (Q T) = 2*T-2 := by
  have a := (U T).finrank_quotient_add_finrank
  rw [finrank_U h, finrank_V h] at a
  unfold Q
  omega

theorem affineScore_apply (p : ℚ × ℚ) (w : Word T) :
    (affineScore T p).val w = p.1 + p.2 * (weight w : ℚ) := by
  change features T (p.1, fun _ => p.2, 0) w = _
  simp [features, bitQ, weight, Finset.mul_sum]

theorem integral_features (z : Word T → ℤ)
    (h : ∀ w, features T c w = z w) :
    (∃ k : ℤ, c.1 = k) ∧ (∀ i, ∃ k : ℤ, c.2.1 i = k) ∧
    (∀ t, ∃ k : ℤ, c.2.2 t = k) := by
  refine ⟨⟨z (zeroWord T), (features_zero c).symm.trans (h _)⟩, ?_, ?_⟩
  · intro i
    refine ⟨z (singleWord i) - z (zeroWord T), ?_⟩
    rw [← features_single c i, h, h, Int.cast_sub]
  · intro t
    refine ⟨z (pairWord t) - z (singleWord (left t)) -
      z (singleWord (right t)) + z (zeroWord T), ?_⟩
    rw [← features_pair c t, h, h, h, h, Int.cast_add, Int.cast_sub, Int.cast_sub]

theorem features_edges (h : 2 ≤ T) :
    ∃ q : Boundary T → Bool → Bool → ℚ, ∀ w, features T c w =
      ∑ t, q t (w (left t)) (w (right t)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  let t₀ : Boundary (n+2) := ⟨0, by omega⟩
  refine ⟨fun t a b => (if t = t₀ then c.1 + c.2.1 (left t) * bitQ a else 0) +
    c.2.1 (right t) * bitQ b + c.2.2 t * (bitQ a * bitQ b), fun w => ?_⟩
  simp only [features, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ (fun i : Fin (n+2) => c.2.1 i * bitQ (w i)), ← add_assoc]
  rfl

theorem edge_mem_V (t : Boundary T) (q : Bool → Bool → ℚ) :
    (fun w : Word T => q (w (left t)) (w (right t))) ∈ V T := by
  refine ⟨(q false false, fun i =>
    (if i = left t then q true false - q false false else 0) +
    (if i = right t then q false true - q false false else 0),
    fun u => if u = t then q true true - q true false - q false true + q false false else 0), ?_⟩
  funext w
  simp [features, add_mul, ite_mul, Finset.sum_add_distrib]
  cases w (left t) <;> cases w (right t) <;> simp [bitQ]
  ring

theorem mem_V_iff_edges (h : 2 ≤ T) (f : Word T → ℚ) :
    f ∈ V T ↔ ∃ q : Boundary T → Bool → Bool → ℚ,
      ∀ w, f w = ∑ t, q t (w (left t)) (w (right t)) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact features_edges d h
  · rintro ⟨q, hq⟩
    have e : f = ∑ t, fun w : Word T => q t (w (left t)) (w (right t)) := by
      funext w
      simp [Finset.sum_apply, hq]
    rw [e]
    exact Submodule.sum_mem _ fun t _ => edge_mem_V t (q t)

end
end TemporalFiber
