module
public import TemporalFiber.Features
public import TemporalFiber.Transitions

@[expose] public section
namespace TemporalFiber
noncomputable section
variable {n T : ℕ} (M : Margins n T) (X : Panel n T)

def featureEquiv (T : ℕ) : FeatureCoeffs T ≃ₗ[ℚ] V T :=
  LinearEquiv.ofInjective (features T) (features_injective T)

def coeffTarget : FeatureCoeffs T →ₗ[ℚ] ℚ where
  toFun c := c.1 * n + (∑ t, c.2.1 t * M.c t) + ∑ t, c.2.2 t * M.d t
  map_add' := by
    intros
    simp [add_mul, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intros
    simp [mul_add, Finset.mul_sum, mul_assoc]

def D : V T →ₗ[ℚ] ℚ := (coeffTarget M).comp (featureEquiv T).symm.toLinearMap

def rowAggregate : V T →ₗ[ℚ] ℚ where
  toFun f := ∑ i, f.val (X i)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

theorem D_features (c : FeatureCoeffs T) :
    D M (featureEquiv T c) =
      c.1 * n + (∑ t, c.2.1 t * M.c t) + ∑ t, c.2.2 t * M.d t := by
  simp [D, coeffTarget]

theorem bitQ_and (a b : Bool) : bitQ a * bitQ b = ((a && b).toNat : ℚ) := by
  cases a <;> cases b <;> simp [bitQ]

theorem aggregate_features (c : FeatureCoeffs T) :
    rowAggregate X (featureEquiv T c) =
      c.1 * n + (∑ t, c.2.1 t * (↑(∑ i, (X i t).toNat) : ℚ)) +
      ∑ t, c.2.2 t * (↑(∑ i, (X i (left t) && X i (right t)).toNat) : ℚ) := by
  change (∑ i, features T c (X i)) = _
  simp only [features, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
    bitQ_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (n : ℚ), Finset.sum_comm (s := Finset.univ (α := Fin n))
    (t := Finset.univ (α := Fin T)), Finset.sum_comm (s := Finset.univ (α := Fin n))
    (t := Finset.univ (α := Boundary T))]
  simp [bitQ, Finset.mul_sum]

variable {X M}

theorem realizes.aggregate (h : realizes X M) : rowAggregate X = D M := by
  apply LinearMap.ext
  intro f
  obtain ⟨c, rfl⟩ := (featureEquiv T).surjective f
  rw [D_features, aggregate_features]
  simp only [h.2.1, h.2.2]

theorem realizes_iff_aggregate (hr : ∀ i, weight (X i) = M.r i) :
    realizes X M ↔ rowAggregate X = D M := by
  refine ⟨realizes.aggregate, fun h => ⟨hr, ?_, ?_⟩⟩
  · intro t
    have e := D_features M (0, fun j => if j = t then 1 else 0, 0)
    rw [← h, aggregate_features] at e
    apply Nat.cast_injective (R := ℚ)
    simpa [ite_mul] using e
  · intro t
    have e := D_features M (0, 0, fun j => if j = t then 1 else 0)
    rw [← h, aggregate_features] at e
    apply Nat.cast_injective (R := ℚ)
    simpa [ite_mul] using e

theorem aggregate_affine (hr : ∀ i, weight (X i) = M.r i)
    (ht : ∑ i, M.r i = ∑ t, M.c t) (p : ℚ × ℚ) :
    rowAggregate X (affineScore T p) = D M (affineScore T p) := by
  change (∑ i, (affineScore T p).val (X i)) =
    D M (featureEquiv T (p.1, fun _ => p.2, 0))
  rw [D_features]
  have e := congrArg (Nat.cast : ℕ → ℚ) ht
  simp only [Nat.cast_sum] at e
  simp [affineScore_apply, hr, Finset.sum_add_distrib, ← Finset.mul_sum, e, mul_comm]

theorem realizes_iff_targets (S : Set (V T))
    (hs : U T ⊔ Submodule.span ℚ S = ⊤)
    (hr : ∀ i, weight (X i) = M.r i) (ht : ∑ i, M.r i = ∑ t, M.c t) :
    realizes X M ↔ ∀ f ∈ S, rowAggregate X f = D M f := by
  rw [realizes_iff_aggregate hr]
  refine ⟨fun h f _ => by rw [h], fun h => ?_⟩
  have hk : U T ⊔ Submodule.span ℚ S ≤ LinearMap.ker (rowAggregate X - D M) := by
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (aggregate_affine hr ht p))
    · apply Submodule.span_le.mpr
      intro f hf
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h f hf))
  rw [hs] at hk
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk))

theorem span_with_U {S : Set (V T)}
    (hs : Submodule.span ℚ ((U T).mkQ '' S) = ⊤) :
    U T ⊔ Submodule.span ℚ S = ⊤ := by
  rw [← Submodule.map_span] at hs
  have h := congrArg (Submodule.comap (U T).mkQ) hs
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, Submodule.comap_top, sup_comm] at h
  exact h

theorem realizes_iff_quotient_targets {S : Set (V T)}
    (hs : Submodule.span ℚ ((U T).mkQ '' S) = ⊤)
    (hr : ∀ i, weight (X i) = M.r i) (ht : ∑ i, M.r i = ∑ t, M.c t) :
    realizes X M ↔ ∀ f ∈ S, (∑ i, f.val (X i)) = D M f :=
  realizes_iff_targets S (span_with_U hs) hr ht

end
end TemporalFiber
