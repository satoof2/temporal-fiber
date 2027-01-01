module
public import TemporalFiber.Core
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
namespace TemporalFiber.ThreeTrials
open Fintype

def cut (m n : ℕ) : Word (m+n) ≃ Word m × Word n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def blocks (n : ℕ) : Word (n+n+n) ≃ (Word n × Word n) × Word n :=
  (cut (n+n) n).trans ((cut n n).prodCongr (Equiv.refl _))

variable {n : ℕ} (p : Word n → Prop)

def accept (w : Word (n+n+n)) : Prop :=
  p (blocks n w).1.1 ∨ p (blocks n w).1.2 ∨ p (blocks n w).2

theorem reject_all (h : ∀ x, ¬p x) (w : Word (n+n+n)) : ¬accept p w := by
  simp [accept, h]

abbrev Fail := {x // ¬p x}

def failures : {w // ¬accept p w} ≃ (Fail p × Fail p) × Fail p where
  toFun w :=
    ((⟨(blocks n w.val).1.1, fun h => w.property (.inl h)⟩,
      ⟨(blocks n w.val).1.2, fun h => w.property (.inr (.inl h))⟩),
      ⟨(blocks n w.val).2, fun h => w.property (.inr (.inr h))⟩)
  invFun z := ⟨(blocks n).symm ((z.1.1.val, z.1.2.val), z.2.val), by
    simp [accept, z.1.1.property, z.1.2.property, z.2.property]⟩
  left_inv w := Subtype.ext ((blocks n).symm_apply_apply w.val)
  right_inv z := by
    apply Prod.ext
    · apply Prod.ext <;> apply Subtype.ext <;> simp
    · apply Subtype.ext
      simp

open scoped Classical in
theorem failure_cube :
    card {w // ¬accept p w} = card {x // ¬p x} ^ 3 := by
  rw [card_congr (failures p)]
  simp [Fail, pow_succ]

open scoped Classical in
/-- Uniform coin words, with probabilities expressed by cross multiplication. -/
theorem amplify (h : card (Word n) ≤ 4 * card {x // p x}) :
    37 * card (Word (n+n+n)) ≤ 64 * card {w // accept p w} := by
  have hf : 4 * card {x // ¬p x} ≤ 3 * card (Word n) := by
    rw [card_subtype_compl]
    omega
  have hc := Nat.pow_le_pow_left hf 3
  rw [mul_pow, mul_pow] at hc
  have he : card (Word (n+n+n)) = card (Word n) ^ 3 := by
    rw [card_congr (blocks n)]
    simp [pow_succ]
  rw [← failure_cube p, ← he, card_subtype_compl] at hc
  omega

/-- Sequential runs, charging one step per copied bit and two OR gates. -/
theorem polynomial_bounds (q t : Polynomial ℕ) (s time : ℕ)
    (hq : n ≤ q.eval s) (ht : time ≤ t.eval s) :
    n+n+n ≤ (q+q+q).eval s ∧
    3*time + (n+n+n) + 2 ≤
      (t+t+t+(q+q+q)+Polynomial.C 2).eval s := by
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

end TemporalFiber.ThreeTrials
