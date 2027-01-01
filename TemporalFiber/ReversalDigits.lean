module
public import TemporalFiber.Reversals
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section
noncomputable section
namespace TemporalFiber.ReversalDigits
open Finset Polynomial Groups Reversals
open scoped Classical

variable {N n A : ℕ} {P : ℕ[X]}

theorem split_eval (P : ℕ[X]) (b : ℕ) :
    P.eval b = P.coeff 0 + b * P.divX.eval b := by
  have h := congrArg (Polynomial.eval b) (X_mul_divX_add P)
  simpa [add_comm] using h.symm

theorem digit (hN : 0 < N) (h : ∀ i, P.coeff i ≤ N) (j : ℕ) :
    (P.eval (N+1) / (N+1)^j) % (N+1) = P.coeff j := by
  have hb : P.coeff 0 < N+1 := Nat.lt_succ_of_le (h 0)
  induction j generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one, split_eval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  | succ j ih =>
    have hd (i : ℕ) : P.divX.coeff i ≤ N := by rw [coeff_divX]; exact h _
    have hq : P.eval (N+1) / (N+1) = P.divX.eval (N+1) := by
      rw [split_eval, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hq, ih hd (Nat.lt_succ_of_le (hd 0)), coeff_divX]

theorem empty (h : ∀ i, P.coeff i ≤ 0) : P = 0 := by
  ext i
  rw [coeff_zero]
  exact Nat.eq_zero_of_le_zero (h i)

/-- Evaluation commutes with the sum over incoming arcs and the outgoing product. -/
theorem eval_messages {E : Type*} [Fintype E] (b : ℕ) (p q : E → ℕ[X]) :
    (∑ i, p i * q i).eval b = ∑ i, (p i).eval b * (q i).eval b := by
  simp [eval_finsetSum]

theorem merge {E : Type*} (I : Finset E) (b : ℕ) (p : E → ℕ[X])
    (h k u : Counts A) (historyOf : E → Counts A)
    (hu : ∀ i ∈ I, historyOf i = u) :
    (∑ i ∈ I, p i * factor h k (historyOf i)).eval b =
      (∑ i ∈ I, (p i).eval b) * (factor h k u).eval b := by
  rw [eval_finsetSum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul, hu i hi]

def initial (bs : List Block) (s : State n A) := dp bs false (hist s) (allocation s ∅)

theorem bound (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) (j : ℕ) :
    (initial bs s).coeff j ≤ completions bs (hist s) := by
  rw [initial, distribution bs s hl, ← card_suffix bs s]
  exact card_le_univ _

theorem frequency (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L)
    (hN : 0 < completions bs (hist s)) (j : ℕ) :
    let b := completions bs (hist s) + 1
    ((initial bs s).eval b / b^j) % b =
      #{v : Suffix bs s | windows ∅ (boundaries bs s false v) = j} := by
  exact (digit hN (bound bs s hl) j).trans (distribution bs s hl j)

theorem initial_empty (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) :
    initial bs s = 0 ↔ completions bs (hist s) = 0 := by
  constructor
  · intro h
    rw [← total bs s, ← initial, h, eval_zero]
  · intro h
    exact empty fun j => (bound bs s hl j).trans h.le

end TemporalFiber.ReversalDigits
