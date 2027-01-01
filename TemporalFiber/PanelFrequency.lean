module
public import TemporalFiber.Frequencies
public import TemporalFiber.RowDP

@[expose] public section
namespace TemporalFiber.PanelFrequency
open Frequency Finset

variable {I : Type*} [Fintype I] {n T : ℕ}

/-- Multiplicity of each word in a labelled family. -/
def occ (X : I → Word T) : Frequency T := fun w => Fintype.card {i // X i = w}

theorem regroup (X : I → Word T) (f : Word T → ℕ) :
    ∑ w, occ X w * f w = ∑ i, f (X i) := by
  rw [← sum_fiberwise_of_maps_to' (g := X) (t := univ) (fun _ _ => mem_univ _) f]
  simp [occ, Fintype.card_subtype]

theorem score_occ (X : I → Word T) (j : ℕ) :
    score id (occ X) j = Fintype.card {i // weight (X i) = j} := by
  simp only [score, id_eq]
  rw [regroup X (fun w => if weight w = j then 1 else 0)]
  simp [Fintype.card_subtype]

theorem col_occ (X : I → Word T) (t : Fin T) :
    col id (occ X) t = ∑ i, (X i t).toNat :=
  regroup X (fun w => (w t).toNat)

theorem overlap_occ (X : I → Word T) (t : Boundary T) :
    overlap id (occ X) t = ∑ i, (X i (left t) && X i (right t)).toNat :=
  regroup X (fun w => (w (left t) && w (right t)).toNat)

variable {M : Margins n T} {z : Frequency T}

theorem score_outside (z : Frequency T) {j : ℕ} (hj : T < j) : score id z j = 0 := by
  apply sum_eq_zero
  intro w _
  have h : weight w ≠ j := ne_of_lt (lt_of_le_of_lt (RowDP.weight_le w) hj)
  simp [h]

/-- Matching all natural scores rules out prescribed row sums beyond T. -/
theorem row_bound (hs : ∀ j : ℕ, score id z j = Fintype.card {i // M.r i = j})
    (i : Fin n) : M.r i ≤ T := by
  by_contra! h
  have hp : 0 < Fintype.card {k // M.r k = M.r i} :=
    Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
  rw [← hs, score_outside z h] at hp
  exact (lt_irrefl 0) hp

theorem realizes_iff {X : Panel n T} (hx : occ X = z)
    (hc : col id z = M.c) (hd : overlap id z = M.d) :
    realizes X M ↔ ∀ i, weight (X i) = M.r i := by
  subst z
  exact ⟨fun h => h.1, fun hr => ⟨hr,
    fun t => (col_occ X t).symm.trans (congrFun hc t),
    fun t => (overlap_occ X t).symm.trans (congrFun hd t)⟩⟩

end TemporalFiber.PanelFrequency
