module
public import TemporalFiber.Core
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TemporalFiber.SamplerCutoff
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → ℕ} {P : ℕ}

theorem timeout (hp : 0 < P) (hint : Integrable (fun x => (T x : ℝ)) μ)
    (he : (∫ x, (T x : ℝ) ∂μ) ≤ P) :
    μ.real {x | 4 * P < T x} ≤ 1/4 := by
  have h := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => Nat.cast_nonneg (T x)) hint (4 * P)).trans he
  have sub : {x | 4 * P < T x} ⊆ {x | (4:ℝ) * P ≤ T x} := by
    intro x hx
    change (4:ℝ) * P ≤ T x
    exact_mod_cast (Nat.le_of_lt (show 4 * P < T x from hx))
  refine (measureReal_mono (μ := μ) sub).trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * P by positivity)
  linarith

/-- No independence between success and running time is needed. -/
theorem event_loss (hp : 0 < P) (hint : Integrable (fun x => (T x : ℝ)) μ)
    (he : (∫ x, (T x : ℝ) ∂μ) ≤ P) (A : Set Ω) :
    μ.real A - 1/4 ≤ μ.real (A ∩ {x | T x ≤ 4 * P}) := by
  have hs : A ⊆ (A ∩ {x | T x ≤ 4 * P}) ∪ {x | 4 * P < T x} := by
    intro x hx
    exact (le_or_gt (T x) (4 * P)).imp (fun h => ⟨hx, h⟩) id
  exact sub_le_iff_le_add.mpr ((measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (timeout hp hint he))))

abbrev Tape := ℕ → Bool

/-- Halted states idle. A deterministic step consumes no coin. -/
structure Machine (S : Type*) where
  start : S
  reads : S → Bool
  step : S → Option Bool → S
  accepts : S → Prop

variable {S : Type*} (m : Machine S)

def run (x : Tape) : ℕ → S × ℕ
  | 0 => (m.start, 0)
  | k+1 =>
    let z := run x k
    if m.reads z.1 then (m.step z.1 (some (x z.2)), z.2+1)
    else (m.step z.1 none, z.2)

theorem cursor (x : Tape) (k : ℕ) : (run m x k).2 ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [run]
    split <;> simp only <;> omega

theorem prefix_run {x y : Tape} (k : ℕ) (h : ∀ i < k, x i = y i) :
    run m x k = run m y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih (fun i hi => h i (by omega)),
      h _ (Nat.lt_succ_of_le (cursor m y k))]

def prefixWord (k : ℕ) (x : Tape) : Word k := fun i => x i.val

def test {k : ℕ} (w : Word k) : Prop :=
  m.accepts (run m (fun i => if h : i < k then w ⟨i,h⟩ else false) k).1

theorem test_prefix (x : Tape) (k : ℕ) :
    test m (prefixWord k x) ↔ m.accepts (run m x k).1 := by
  unfold test
  rw [prefix_run m k (y := x) (by intro i hi; simp [hi, prefixWord])]

open scoped Classical in
/-- Fair prefixes and a faithful simulation turn the event bound into the
finite counting hypothesis for ThreeTrials.amplify. -/
theorem quarter (hp : 0 < P) (hint : Integrable (fun x => (T x : ℝ)) μ)
    (he : (∫ x, (T x : ℝ) ∂μ) ≤ P) (A : Set Ω) (ha : 1/2 ≤ μ.real A)
    (bits : Ω → Tape)
    (fair : ∀ p : Word (4*P) → Prop,
      μ.real {x | p (prefixWord (4*P) (bits x))} * Fintype.card (Word (4*P)) =
        (Fintype.card {w // p w} : ℝ))
    (sim : ∀ x, m.accepts (run m (bits x) (4*P)).1 ↔ x ∈ A ∧ T x ≤ 4*P) :
    Fintype.card (Word (4*P)) ≤ 4 * Fintype.card {w : Word (4*P) // test m w} := by
  have hf := fair (test m)
  have hs : {x | test m (prefixWord (4*P) (bits x))} = A ∩ {x | T x ≤ 4*P} := by
    ext x
    exact (test_prefix m _ _).trans (sim x)
  rw [hs] at hf
  have hb : 1/4 ≤ μ.real (A ∩ {x | T x ≤ 4*P}) := by
    linarith [event_loss hp hint he A]
  have h := mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Word (4*P))))
  rw [hf] at h
  have hr : (Fintype.card (Word (4*P)) : ℝ) ≤
      4 * (Fintype.card {w : Word (4*P) // test m w} : ℝ) := by linarith
  exact_mod_cast hr

/-- Per-step bound includes the clock and coin access. Setup and final
verification are charged separately. -/
theorem simulation_bounds (p c v : Polynomial ℕ) (s cost overhead : ℕ)
    (hp : P ≤ p.eval s) (hc : cost ≤ c.eval s) (hv : overhead ≤ v.eval s) :
    4*P ≤ (Polynomial.C 4 * p).eval s ∧
    4*P*cost + overhead ≤ (Polynomial.C 4 * p * c + v).eval s := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have h := Nat.mul_le_mul_left 4 hp
  exact ⟨h, Nat.add_le_add (Nat.mul_le_mul h hc) hv⟩

end TemporalFiber.SamplerCutoff
