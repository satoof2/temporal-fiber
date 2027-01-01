module
public import TemporalFiber.Core
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace TemporalFiber

abbrev Frequency (T : ℕ) := Word T → ℕ

namespace Frequency
variable {T : ℕ} {I : Type*} [Fintype I]

/-- Use the identity map for word counts, or a restricted alphabet. -/
def score (w : I → Word T) (z : I → ℕ) (j : ℕ) :=
  ∑ i, z i * (if weight (w i) = j then 1 else 0)

def col (w : I → Word T) (z : I → ℕ) (t : Fin T) :=
  ∑ i, z i * (w i t).toNat

def overlap (w : I → Word T) (z : I → ℕ) (t : Boundary T) :=
  ∑ i, z i * (w i (left t) && w i (right t)).toNat

def runs : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | n+1, w => (w 0).toNat + ∑ t : Fin n, (!w t.castSucc && w t.succ).toNat

theorem runs_add (w : Word T) :
    runs w + ∑ t : Boundary T, (w (left t) && w (right t)).toNat = weight w := by
  cases T with
  | zero => simp [runs, weight, Boundary]
  | succ n =>
    change runs w + (∑ t : Fin n, (w t.castSucc && w t.succ).toNat) = _
    rw [runs, weight, Fin.sum_univ_succ, Nat.add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    cases w t.castSucc <;> cases w t.succ <;> decide

theorem total_runs (w : I → Word T) (z : I → ℕ) :
    (∑ i, z i * runs (w i)) + ∑ t, overlap w z t = ∑ t, col w z t := by
  unfold overlap col
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Boundary T)))]
  conv => rhs; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_add_distrib, ← Nat.mul_add, runs_add, weight]

structure Interval (T : ℕ) where
  a : ℕ
  b : ℕ
  valid : a + b < T

instance : Fintype (Interval T) :=
  Fintype.ofEquiv {q : Fin T × Fin T // q.1.val + q.2.val < T}
    { toFun := fun q => ⟨q.val.1, q.val.2, q.property⟩
      invFun := fun p => ⟨(⟨p.a, by have := p.valid; omega⟩, ⟨p.b, by have := p.valid; omega⟩), p.valid⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def word (p : Interval T) : Word T :=
  fun t => decide (p.a ≤ t.val ∧ t.val + p.b < T)

theorem word_weight (p : Interval T) : weight (word p) = T - (p.a + p.b) := by
  have aux (n : ℕ) : (∑ t : Fin n, (decide (p.a ≤ t.val ∧ t.val + p.b < T)).toNat)
      = min n (T - p.b) - p.a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      by_cases h : p.a ≤ n ∧ n + p.b < T <;> simp [h] <;> omega
  unfold weight word
  rw [aux]
  omega

variable {n : ℕ} (p : I → Interval (n+1)) (z : I → ℕ)

def starts (t : Fin (n+1)) := ∑ i, z i * (if (p i).a = t.val then 1 else 0)
def ends (t : Fin (n+1)) := ∑ i, z i * (if (p i).b = n - t.val then 1 else 0)
def lengths (j : ℕ) := ∑ i, z i * (if n+1 - ((p i).a + (p i).b) = j then 1 else 0)

theorem length_score : lengths p z = score (word ∘ p) z := by
  funext j
  simp [lengths, score, word_weight]

private theorem bit (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
theorem first : starts p z 0 = col (word ∘ p) z 0 := by
  apply Finset.sum_congr rfl
  intro i _
  have := (p i).valid
  by_cases h : (p i).a = 0
  · simp [word, h, show (p i).b < n+1 by omega]
  · simp [word, h]

theorem last : ends p z (Fin.last n) = col (word ∘ p) z (Fin.last n) := by
  apply Finset.sum_congr rfl
  intro i _
  have := (p i).valid
  simp only [Function.comp_apply, word, bit, decide_eq_true_eq, Fin.val_last]
  congr 1; split_ifs <;> omega

theorem incoming (t : Fin n) :
    starts p z t.succ + overlap (word ∘ p) z t = col (word ∘ p) z t.succ := by
  unfold starts overlap col
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  have := (p i).valid
  simp only [Function.comp_apply, word, left, right, Fin.val_succ, bit,
    Bool.and_eq_true, decide_eq_true_eq]
  congr 1; split_ifs <;> omega

theorem outgoing (t : Fin n) :
    ends p z t.castSucc + overlap (word ∘ p) z t = col (word ∘ p) z t.castSucc := by
  unfold ends overlap col
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  have := (p i).valid
  simp only [Function.comp_apply, word, left, right, Fin.val_castSucc, bit,
    Bool.and_eq_true, decide_eq_true_eq]
  congr 1; split_ifs <;> omega

theorem projections (y : I → ℕ) :
    (score (word ∘ p) z = score (word ∘ p) y ∧
      col (word ∘ p) z = col (word ∘ p) y ∧
      overlap (word ∘ p) z = overlap (word ∘ p) y) ↔
    (lengths p z = lengths p y ∧ starts p z = starts p y ∧ ends p z = ends p y) := by
  rw [length_score, length_score]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hc, hd⟩
    constructor
    · funext t
      cases t using Fin.cases with
      | zero => rw [first, first, hc]
      | succ i =>
        apply Nat.add_right_cancel (m := overlap (word ∘ p) z i)
        rw [incoming, hd, incoming, hc]
    · funext t
      cases t using Fin.lastCases with
      | last => rw [last, last, hc]
      | cast i =>
        have hz := outgoing p z i
        rw [hc, hd] at hz
        exact Nat.add_right_cancel (hz.trans (outgoing p y i).symm)
  · rintro ⟨hs, he⟩
    have step (i : Fin n) (h : col (word ∘ p) z i.castSucc = col (word ∘ p) y i.castSucc) :
        overlap (word ∘ p) z i = overlap (word ∘ p) y i := by
      have hz := outgoing p z i
      rw [he, h] at hz
      exact Nat.add_left_cancel (hz.trans (outgoing p y i).symm)
    have hc : col (word ∘ p) z = col (word ∘ p) y := by
      funext t
      induction t using Fin.induction with
      | zero => rw [← first, ← first, hs]
      | succ i ih => rw [← incoming, ← incoming, hs, step i ih]
    exact ⟨hc, funext fun i => step i (congrFun hc _)⟩

end Frequency
end TemporalFiber
