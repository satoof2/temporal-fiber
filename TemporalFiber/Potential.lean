module
public import TemporalFiber.Core
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace TemporalFiber

abbrev EdgeCosts (n : ℕ) := Fin n → Bool → Bool → ℤ
variable {n T : ℕ}

def pathCost (q : EdgeCosts n) (w : Word (n+1)) : ℤ :=
  ∑ i, q i (w i.castSucc) (w i.succ)

def tailCosts (q : EdgeCosts (n+1)) : EdgeCosts n := fun i => q i.succ

theorem pathCost_cons (q : EdgeCosts (n+1)) (w : Word (n+2)) :
    pathCost q w = q 0 (w 0) (w (Fin.succ 0)) + pathCost (tailCosts q) (fun i => w i.succ) := by
  unfold pathCost
  rw [Fin.sum_univ_succ]
  rfl

theorem backStep (f : Bool → ℤ) :
    ∃ b, ∀ a, f b ≤ f a := by
  rcases le_total (f false) (f true) with h|h
  · exact ⟨false, fun a => by cases a <;> omega⟩
  · exact ⟨true, fun a => by cases a <;> omega⟩

/-- The suffix potential is attained at each starting bit. -/
theorem suffixPotential (q : EdgeCosts n) :
    ∃ (p : Bool → ℤ) (r : EdgeCosts n),
      (∀ i a b, 0 ≤ r i a b) ∧
      (∀ w, pathCost q w = p (w 0) + pathCost r w) ∧
      ∀ a : Bool, ∃ w : Word (n+1), w 0 = a ∧ pathCost q w = p a := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, q, fun i => Fin.elim0 i, ?_, ?_⟩
    · simp
    · intro a
      exact ⟨fun _ => a, rfl, by simp [pathCost]⟩
  | succ n ih =>
    obtain ⟨p, r, hr, he, ha⟩ := ih (tailCosts q)
    obtain ⟨best, hb⟩ := Classical.axiomOfChoice (fun a => backStep (fun b => q 0 a b + p b))
    let d := fun a => q 0 a (best a) + p (best a)
    let s : EdgeCosts (n+1) := Fin.cons (fun a b => q 0 a b + p b - d a) r
    have hs : tailCosts s = r := by funext i; simp [tailCosts, s]
    refine ⟨d, s, ?_, ?_, ?_⟩
    · intro i a b
      cases i using Fin.cases with
      | zero =>
        simp only [s, Fin.cons_zero, d]
        have := hb a b
        omega
      | succ i => simpa [s] using hr i a b
    · intro w
      rw [pathCost_cons, pathCost_cons s, hs, he]
      simp only [s, Fin.cons_zero]
      omega
    · intro a
      obtain ⟨w, hw, hc⟩ := ha (best a)
      refine ⟨Fin.cons a w, by simp, ?_⟩
      rw [pathCost_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, hw, hc, d]

theorem reweightPath (q : EdgeCosts (n+1)) (h : ∀ w, 0 ≤ pathCost q w) :
    ∃ r : EdgeCosts (n+1), (∀ i a b, 0 ≤ r i a b) ∧ ∀ w, pathCost q w = pathCost r w := by
  obtain ⟨p, r, hr, he, ha⟩ := suffixPotential (tailCosts q)
  let s : EdgeCosts (n+1) := Fin.cons (fun a b => q 0 a b + p b) r
  have hs : tailCosts s = r := by funext i; simp [tailCosts, s]
  refine ⟨s, ?_, ?_⟩
  · intro i a b
    cases i using Fin.cases with
    | zero =>
      obtain ⟨w, hw, hc⟩ := ha b
      have hw' := h (Fin.cons a w)
      rw [pathCost_cons] at hw'
      simpa only [s, Fin.cons_zero, Fin.cons_succ, hw, hc] using hw'
    | succ i => simpa [s] using hr i a b
  · intro w
    rw [pathCost_cons, pathCost_cons s, hs, he]
    simp only [s, Fin.cons_zero, add_assoc]

theorem reweightEdges (hT : 2 ≤ T) (q : Boundary T → Bool → Bool → ℤ)
    (h : ∀ w : Word T, 0 ≤ ∑ i, q i (w (left i)) (w (right i))) :
    ∃ r : Boundary T → Bool → Bool → ℤ, (∀ i a b, 0 ≤ r i a b) ∧
      ∀ w : Word T, (∑ i, q i (w (left i)) (w (right i))) =
        ∑ i, r i (w (left i)) (w (right i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact reweightPath (n := n) q h

end TemporalFiber
