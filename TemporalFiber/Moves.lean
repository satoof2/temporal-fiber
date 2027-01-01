module
public import TemporalFiber.Frequencies
public import Mathlib.Logic.Relation

@[expose] public section
namespace TemporalFiber.Moves

variable {I S : Type*}

def diff (x y : I → ℕ) : I → ℤ := fun i => (y i : ℤ) - x i

theorem diff_swap (x y : I → ℕ) : diff y x = -diff x y := by
  funext i
  simp [diff]

/-- Equality of these summaries defines the word-count fiber. -/
def summary [Fintype I] {T : ℕ} (w : I → Word T) (z : I → ℕ) :=
  (Frequency.score w z, Frequency.col w z, Frequency.overlap w z)

variable (F : (I → ℕ) → S) (M : Set (I → ℤ))

def Step (x y : I → ℕ) : Prop :=
  F x = F y ∧ (diff x y ∈ M ∨ diff y x ∈ M)

abbrev Path := Relation.ReflTransGen (Step F M)

def Connects : Prop := ∀ x y, F x = F y → Path F M x y

variable {F M} {x y : I → ℕ}

theorem two_point_step (hne : x ≠ y)
    (only : ∀ z, F z = F x → z = x ∨ z = y) (path : Path F M x y) :
    Step F M x y := by
  have aux : ∀ z, Path F M x z → F z = F x ∧ (z = x ∨ Step F M x y) := by
    intro z hz
    induction hz with
    | refl => exact ⟨rfl, Or.inl rfl⟩
    | @tail a b _ hab ih =>
      have hb := hab.1.symm.trans ih.1
      refine ⟨hb, ?_⟩
      rcases only b hb with h | rfl
      · exact Or.inl h
      right
      rcases ih.2 with rfl | h
      · exact hab
      · exact h
  exact ((aux y path).2).resolve_left (Ne.symm hne)

variable [Fintype I]

def degree (v : I → ℤ) : ℕ := ∑ i, (v i).toNat

def Bounded (F : (I → ℕ) → S) (k : ℕ) : Prop :=
  ∃ M, Connects F M ∧ ∀ v ∈ M, degree v ≤ k

theorem degree_balance (h : ∑ i, x i = ∑ i, y i) :
    degree (diff x y) = degree (diff y x) := by
  have e : degree (diff x y) + ∑ i, x i = degree (diff y x) + ∑ i, y i := by
    unfold degree diff
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    omega
  omega

theorem degree_disjoint (hd : ∀ i, x i = 0 ∨ y i = 0) :
    degree (diff x y) = ∑ i, y i := by
  apply Finset.sum_congr rfl
  intro i _
  unfold diff
  have := hd i
  omega

theorem two_point_lower {k : ℕ} (hc : Connects F M) (bound : ∀ v ∈ M, degree v ≤ k)
    (hne : x ≠ y) (same : F x = F y) (only : ∀ z, F z = F x → z = x ∨ z = y)
    (mass : ∑ i, x i = ∑ i, y i) (hd : ∀ i, x i = 0 ∨ y i = 0) :
    ∑ i, y i ≤ k := by
  rw [← degree_disjoint hd]
  rcases (two_point_step hne only (hc x y same)).2 with h | h
  · exact bound _ h
  · rw [degree_balance mass]
    exact bound _ h

theorem bounded_lower {k : ℕ} (hk : Bounded F k)
    (hne : x ≠ y) (same : F x = F y) (only : ∀ z, F z = F x → z = x ∨ z = y)
    (mass : ∑ i, x i = ∑ i, y i) (hd : ∀ i, x i = 0 ∨ y i = 0) :
    ∑ i, y i ≤ k := by
  obtain ⟨_, hc, bound⟩ := hk
  exact two_point_lower hc bound hne same only mass hd

omit [Fintype I] in
theorem diff_kernel {G : Type*} [AddCommGroup G] (A : (I → ℤ) →+ G)
    (same : A (fun i => (x i : ℤ)) = A (fun i => (y i : ℤ))) :
    A (diff x y) = 0 := by
  change A ((fun i => (y i : ℤ)) - (fun i => (x i : ℤ))) = 0
  rw [map_sub, same, sub_self]

end TemporalFiber.Moves
