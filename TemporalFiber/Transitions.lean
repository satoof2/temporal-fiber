module
public import TemporalFiber.Core
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace TemporalFiber

variable {n T : ℕ} {X : Panel n T} {M : Margins n T}

def transitionCount (P : Panel n T) (t : Boundary T) (a b : Bool) : ℕ :=
  ∑ i, ((P i (left t) == a) && (P i (right t) == b)).toNat

theorem realizes.total_eq (h : realizes X M) : ∑ i, M.r i = ∑ t, M.c t := by
  simp only [← h.1, ← h.2.1, weight]
  exact Finset.sum_comm

private theorem bitSum_le {k : ℕ} (f : Fin k → Bool) :
    ∑ i, (f i).toNat ≤ k := by
  calc
    _ ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum fun i _ => by cases f i <;> decide
    _ = k := by simp

theorem realizes.margin_bounds (h : realizes X M) :
    (∀ i, M.r i ≤ T) ∧ (∀ t, M.c t ≤ n) := by
  simp only [← h.1, ← h.2.1, weight]
  exact ⟨fun i => bitSum_le (X i), fun t => bitSum_le (fun i => X i t)⟩

/-- Additive identities avoid truncation in the four cell formulas. -/
theorem realizes.transition_sums (h : realizes X M) (t : Boundary T) :
    transitionCount X t true true = M.d t ∧
    transitionCount X t true false + M.d t = M.c (left t) ∧
    transitionCount X t false true + M.d t = M.c (right t) ∧
    transitionCount X t false false + M.c (left t) + M.c (right t) = n + M.d t := by
  simp only [transitionCount, ← h.2.2, ← h.2.1, ← Finset.sum_add_distrib]
  have hn : n = ∑ _ : Fin n, (1 : ℕ) := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    try rw [congrArg (fun z => z + ∑ i, (X i (left t) && X i (right t)).toNat) hn,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases X i (left t) <;> cases X i (right t) <;> decide

theorem realizes.local_bounds (h : realizes X M) (t : Boundary T) :
    M.d t ≤ M.c (left t) ∧ M.d t ≤ M.c (right t) ∧
    M.c (left t) + M.c (right t) ≤ n + M.d t := by
  obtain ⟨_, hl, hr, hz⟩ := h.transition_sums t
  omega

/-- Equation (2), in the order 00, 01, 10, 11. -/
theorem realizes.transition_cells (h : realizes X M) (t : Boundary T) :
    transitionCount X t false false = n + M.d t - (M.c (left t) + M.c (right t)) ∧
    transitionCount X t false true = M.c (right t) - M.d t ∧
    transitionCount X t true false = M.c (left t) - M.d t ∧
    transitionCount X t true true = M.d t := by
  obtain ⟨hd, hl, hr, hz⟩ := h.transition_sums t
  omega

end TemporalFiber
