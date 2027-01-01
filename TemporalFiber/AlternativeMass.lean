module
public import TemporalFiber.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TemporalFiber.AlternativeMass

variable {Ω α : Type*}

/-- Eventwise characterization of a total variation bound on a common output space. -/
def TVLe (P Q : Set Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ E, |P E - Q E| ≤ ε

theorem event_bounds {P Q : Set Ω → ℝ} {ε : ℝ} (h : TVLe P Q ε) (E : Set Ω) :
    Q E - ε ≤ P E ∧ P E ≤ Q E + ε := by
  obtain ⟨hl, hu⟩ := abs_le.mp (h E)
  constructor <;> linarith

variable (S : Finset α) (obs : α)

/-- None represents failure. Only a different, valid output is accepted. -/
def accept : Set (Option α) := {o | ∃ a ∈ S, a ≠ obs ∧ o = some a}

@[simp] theorem reject_failure : none ∉ accept S obs := by simp [accept]

@[simp] theorem accept_some (a : α) :
    some a ∈ accept S obs ↔ a ∈ S ∧ a ≠ obs := by
  simp [accept]

theorem unique_reject (ho : obs ∈ S) (hc : S.card = 1) :
    accept S obs = ∅ := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  subst S
  simp only [Finset.mem_singleton] at ho
  subst a
  ext o
  simp [accept]

theorem unique_mass (ho : obs ∈ S) (hc : S.card = 1)
    (P : Set (Option α) → ℝ) (hP : P ∅ = 0) : P (accept S obs) = 0 := by
  rw [unique_reject S obs ho hc, hP]

open scoped Classical in
noncomputable def uniform (E : Set (Option α)) : ℝ :=
  ((S.filter fun a => some a ∈ E).card : ℝ) / S.card

theorem uniform_accept (ho : obs ∈ S) :
    uniform S (accept S obs) = ((S.card : ℝ) - 1) / S.card := by
  classical
  have h : (S.filter fun a => some a ∈ accept S obs) = S.erase obs := by
    ext a
    simp [and_comm]
  unfold uniform
  rw [h, Finset.card_erase_of_mem ho, Nat.cast_sub (Finset.card_pos.mpr ⟨obs,ho⟩),
    Nat.cast_one]

theorem half (ho : obs ∈ S) (hc : 2 ≤ S.card) :
    1 / 2 ≤ uniform S (accept S obs) := by
  rw [uniform_accept S obs ho]
  have h : (2 : ℝ) ≤ S.card := by exact_mod_cast hc
  apply (le_div_iff₀ (by linarith : (0 : ℝ) < S.card)).mpr
  linarith

theorem quarter (ho : obs ∈ S) (hc : 2 ≤ S.card)
    {P : Set (Option α) → ℝ} (htv : TVLe P (uniform S) (1 / 4)) :
    1 / 4 ≤ P (accept S obs) := by
  have h := (event_bounds htv (accept S obs)).1
  linarith [half S obs ho hc]

end TemporalFiber.AlternativeMass
