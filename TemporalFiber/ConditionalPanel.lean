module
public import TemporalFiber.Core
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace TemporalFiber.ConditionalPanel

structure Parameters (n T : ℕ) where
  α : Fin n → ℝ
  β : Fin T → ℝ
  γ : Boundary T → ℝ

variable {n T : ℕ} (θ : Parameters n T)

def statistics (X : Panel n T) : Margins n T where
  r i := weight (X i)
  c t := ∑ i, (X i t).toNat
  d t := ∑ i, (X i (left t) && X i (right t)).toNat

def exponent (M : Margins n T) : ℝ :=
  (∑ i, θ.α i * M.r i) + (∑ t, θ.β t * M.c t) + ∑ t, θ.γ t * M.d t

def partition : ℝ := ∑ X : Panel n T, Real.exp (exponent θ (statistics X))

theorem partition_pos : 0 < partition θ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

def prob (X : Panel n T) : ℝ := Real.exp (exponent θ (statistics X)) / partition θ

theorem prob_pos (X : Panel n T) : 0 < prob θ X :=
  div_pos (Real.exp_pos _) (partition_pos θ)

theorem total : ∑ X, prob θ X = 1 := by
  unfold prob
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (partition_pos θ).ne'

variable (M : Margins n T)

abbrev Fiber := {X : Panel n T // realizes X M}

open scoped Classical in
noncomputable instance fiberFintype : Fintype (Fiber M) := Fintype.ofFinite _

theorem statistics_eq (x : Fiber M) : statistics x.val = M := by
  obtain ⟨hr, hc, hd⟩ := x.property
  unfold statistics
  rw [funext hr, funext hc, funext hd]

def mass : ℝ := ∑ x : Fiber M, prob θ x.val

theorem mass_eq : mass θ M =
    Fintype.card (Fiber M) * (Real.exp (exponent θ M) / partition θ) := by
  simp only [mass, prob, statistics_eq M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem mass_pos_iff : 0 < mass θ M ↔ Nonempty (Fiber M) := by
  rw [mass_eq, mul_pos_iff_of_pos_right (div_pos (Real.exp_pos _) (partition_pos θ)),
    Nat.cast_pos, Fintype.card_pos_iff]

theorem conditional_uniform (h : 0 < mass θ M) (x : Fiber M) :
    prob θ x.val / mass θ M = 1 / (Fintype.card (Fiber M) : ℝ) := by
  rw [div_eq_div_iff h.ne' (Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ((mass_pos_iff θ M).mp h))).ne',
    one_mul, mass_eq, prob, statistics_eq M x, mul_comm]

end TemporalFiber.ConditionalPanel
