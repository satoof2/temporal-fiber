module
public import TemporalFiber.Core
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace TemporalFiber.Rectangles

structure Rect where
  u : ℕ
  v : ℕ
  l : ℕ
  r : ℕ
  deriving DecidableEq

def Rect.cell (R : Rect) (i j : ℕ) : ℤ :=
  if R.u ≤ i ∧ i < R.v ∧ R.l ≤ j ∧ j < R.r then 1 else 0

def delta (a i : ℕ) : ℤ := if i = a then 1 else 0

def Rect.corner (R : Rect) (i j : ℕ) : ℤ :=
  (delta R.u i - delta R.v i) * (delta R.l j - delta R.r j)

/-- X, D, Y, Z, E, F in each stage, then the final singleton (none). -/
abbrev Layer (m : ℕ) := Option (Fin m × Fin 6)
variable {m : ℕ}

def index : Layer m → ℕ
  | some (h, s) => 6 * h.val + s.val
  | none => 6 * m

def stage (t : ℕ) : Fin 6 → Rect
  | 0 => ⟨0, 3, t - 1, t + 1⟩
  | 1 => ⟨1, 2, t, t + 1⟩
  | 2 => ⟨0, 2, t, t + 2⟩
  | 3 => ⟨1, 3, t, t + 2⟩
  | 4 => ⟨0, 1, t + 1, t + 2⟩
  | 5 => ⟨2, 3, t + 1, t + 2⟩

def rect : Layer m → Rect
  | some (h, s) => stage (2 * h.val) s
  | none => ⟨1, 2, 2 * m - 1, 2 * m⟩

def coeff : Layer m → ℤ
  | none => 2 ^ m
  | some (h, s) =>
    if s.val < 2 ∨ (4 ≤ s.val ∧ h.val + 1 = m) then 2 ^ h.val else -(2 ^ h.val)

theorem bounds (hm : 0 < m) (k : Layer m) :
    (rect k).u < (rect k).v ∧ (rect k).v ≤ 3 ∧
    (rect k).l < (rect k).r ∧ (rect k).r ≤ 2 * m := by
  rcases k with _ | ⟨h, s⟩
  · simp [rect]; omega
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [rect, stage]; omega

theorem one_stage :
    rect (m := 1) (some (0, 0)) = ⟨0, 3, 0, 1⟩ ∧
    rect (m := 1) none = ⟨1, 2, 1, 2⟩ ∧
    (∀ s : Fin 6, coeff (m := 1) (some (0, s)) =
      if s.val = 2 ∨ s.val = 3 then -1 else 1) ∧ coeff (m := 1) none = 2 := by
  decide

theorem coeff_abs (h : Fin m) (s : Fin 6) :
    (coeff (some (h, s))).natAbs = 2 ^ h.val := by
  simp only [coeff]
  split <;> simp

theorem sum_abs (m : ℕ) :
    ∑ k : Layer m, (coeff k).natAbs = 6 * (2 ^ m - 1) + 2 ^ m := by
  have geom : ∑ h : Fin m, 2 ^ h.val = (2 : ℕ) ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
      have hp : 0 < (2 : ℕ) ^ m := Nat.two_pow_pos m
      omega
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [coeff_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, geom]
  simp [coeff, Nat.add_comm]

end TemporalFiber.Rectangles
