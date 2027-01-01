module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace TemporalFiber

abbrev Word (T : ℕ) := Fin T → Bool
abbrev Panel (n T : ℕ) := Fin n → Word T
abbrev Boundary (T : ℕ) := Fin (T - 1)

def left {T : ℕ} (t : Boundary T) : Fin T := ⟨t.val, by omega⟩
def right {T : ℕ} (t : Boundary T) : Fin T := ⟨t.val + 1, by omega⟩

def weight {T : ℕ} (w : Word T) : ℕ := ∑ t, (w t).toNat

structure Margins (n T : ℕ) where
  r : Fin n → ℕ
  c : Fin T → ℕ
  d : Boundary T → ℕ

def realizes {n T : ℕ} (X : Panel n T) (M : Margins n T) : Prop :=
  (∀ i, weight (X i) = M.r i) ∧
  (∀ t, ∑ i, (X i t).toNat = M.c t) ∧
  (∀ t : Boundary T, ∑ i, (X i (left t) && X i (right t)).toNat = M.d t)

end TemporalFiber
