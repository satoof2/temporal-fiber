module
public import TemporalFiber.Hardness
public import TemporalFiber.Selector
public import TemporalFiber.AlternativeMass
public import TemporalFiber.SamplerCutoff
public import TemporalFiber.ThreeTrials

@[expose] public section
namespace TemporalFiber.Observed
open ComplexityClasses Hardness AlternativeMass MeasureTheory
open scoped Classical
noncomputable section

variable {S : Code → Type} {M : Model}

/-- The two encoding interfaces include malformed inputs (unsatisfiable).
No algorithm for the inverse assignment map is required. -/
structure Bridge (S : Code → Type) where
  vars : Code → ℕ
  expr : (x : Code) → Selector.Expr (Fin (vars x))
  models : ∀ x, (expr x).Models ≃ S x
  selected : Code → Code
  compile : ∀ x, (expr x).Solutions ≃ S (selected x)
  g : StrongMatching.Spec S

namespace Bridge
variable (b : Bridge S) (x : Code)

abbrev Point := {P // realizes P (Fiber.output b.g (b.selected x))}
def obs : b.Point x := Fiber.forward b.g _ (b.compile x ((b.expr x).encode none))
def event := accept (Finset.univ : Finset (b.Point x)) (b.obs x)

theorem size : Fintype.card (b.Point x) = 1 + number S x := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Fiber.equiv b.g (b.selected x)),
    ← Nat.card_congr (b.compile x), Selector.Expr.count, Nat.card_congr (b.models x)]
  rfl

theorem no (h : ¬ support (number S) x) : b.event x = ∅ := by
  apply unique_reject _ _ (Finset.mem_univ _)
  rw [Finset.card_univ, b.size]
  unfold support at h
  omega

theorem yes (h : support (number S) x) :
    2 ≤ (Finset.univ : Finset (b.Point x)).card := by
  rw [Finset.card_univ, b.size]
  unfold support at h
  omega

end Bridge

def triple {q : Poly} (p : Test q) : Test ((q.add q).add q) :=
  fun x => ThreeTrials.accept (p x)

/-- Uniform implementation includes construction of the observation,
simulation, validation and the two OR gates. -/
def Implemented (M : Model) {q : Poly} (p : Test q) :=
  ∃ t, M.verify (triple p) t

theorem collapse (hard : DecisionHard M S) {q : Poly} (p : Test q)
    (impl : Implemented M p)
    (yes : ∀ x, support (number S) x → Fintype.card (Word (q.eval x.length)) ≤ 4 * hits (p x))
    (no : ∀ x, ¬support (number S) x → hits (p x) = 0) :
    NP M = RP M := by
  have sat : RP M (support (number S)) := by
    obtain ⟨t,ht⟩ := impl
    refine ⟨_,t,triple p,ht,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
    · have h := ThreeTrials.amplify (p x) (yes x hx)
      unfold hits triple
      simp only [Poly.eval]
      exact (show ∀ a b : ℕ, 37*a ≤ 64*b → a ≤ 2*b by intros; omega) _ _ h
    · have hz := no x hx
      unfold hits at hz
      have hf : ∀ w, ¬p x w := by
        intro w hw
        have : Nonempty {w // p x w} := ⟨w,hw⟩
        exact (Fintype.card_pos_iff.mpr this).ne' hz
      unfold hits
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun w => ThreeTrials.reject_all (p x) hf w.val w.property⟩
  funext L
  apply propext
  refine ⟨fun h => ?_, RP.np⟩
  obtain ⟨r⟩ := hard L h
  have he : L = support (number S) ∘ r.program.run :=
    funext fun x => propext (r.correct x)
  rw [he]
  exact sat.preimage r.program.impl r.program.bound

variable (b : Bridge S) {q : Poly}

/-- Invalid outputs and timeouts are represented by none. Unused suffix
bits in the fixed polynomial coin budget are ignored by the sampler. -/
abbrev Draw (q : Poly) := (x : Code) → Word (q.eval x.length) → Option (b.Point x)

def trial (draw : Draw b q) : Test q := fun x w => draw x w ∈ b.event x

def law (draw : Draw b q) (x : Code) (E : Set (Option (b.Point x))) : ℝ :=
  (hits (fun w => draw x w ∈ E) : ℝ) / Fintype.card (Word (q.eval x.length))

theorem observed_tv (hard : DecisionHard M S) (draw : Draw b q)
    (tv : ∀ x, TVLe (law b draw x) (uniform Finset.univ) (1/4))
    (impl : Implemented M (trial b draw)) : NP M = RP M := by
  apply collapse hard (trial b draw) impl
  · intro x hx
    have h : 1/4 ≤ law b draw x (b.event x) :=
      AlternativeMass.quarter _ _ (Finset.mem_univ _) (b.yes x hx) (tv x)
    have hp : (0:ℝ) < Fintype.card (Word (q.eval x.length)) := by
      exact_mod_cast Fintype.card_pos
    have he := (le_div_iff₀ hp).mp h
    have hr : (Fintype.card (Word (q.eval x.length)) : ℝ) ≤
        4 * (hits (trial b draw x) : ℝ) := by
      unfold trial
      linarith
    exact_mod_cast hr
  · intro x hx
    simp [hits,trial,b.no x hx]

open SamplerCutoff

def limit (p : Poly) := (Poly.const 4).mul p

variable {Ω State : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def stopped (p : Poly) (machine : Code → Machine State) : Test (limit p) :=
  fun x => test (machine x)

/-- The exact law and the runtime are on the same sample space.
The simulator must accept precisely a timely, valid alternative. -/
theorem observed_expected (hard : DecisionHard M S)
    (p : Poly) (pos : ∀ x : Code, 0 < p.eval x.length)
    (machine : Code → Machine State) (bits : Code → Ω → Tape)
    (out : (x : Code) → Ω → Option (b.Point x)) (T : Code → Ω → ℕ)
    (hint : ∀ x, Integrable (fun u => (T x u : ℝ)) μ)
    (mean : ∀ x, (∫ u, (T x u : ℝ) ∂μ) ≤ p.eval x.length)
    (exactLaw : ∀ x E, μ.real {u | out x u ∈ E} = uniform Finset.univ E)
    (fair : ∀ x (a : Word (4*p.eval x.length) → Prop),
      μ.real {u | a (prefixWord _ (bits x u))} * Fintype.card (Word (4*p.eval x.length)) =
        (Fintype.card {w // a w} : ℝ))
    (sim : ∀ x u, (machine x).accepts (run (machine x) (bits x u) (4*p.eval x.length)).1 ↔
      out x u ∈ b.event x ∧ T x u ≤ 4*p.eval x.length)
    (impl : Implemented M (stopped p machine)) : NP M = RP M := by
  apply collapse hard (stopped p machine) impl
  · intro x hx
    have ha : 1/2 ≤ μ.real {u | out x u ∈ b.event x} := by
      rw [exactLaw]
      exact AlternativeMass.half _ _ (Finset.mem_univ _) (b.yes x hx)
    exact SamplerCutoff.quarter (machine x) (pos x) (hint x) (mean x) _ ha
      (bits x) (fair x) (sim x)
  · intro x hx
    have h := fair x (test (machine x))
    have e : {u | test (machine x) (prefixWord (4*p.eval x.length) (bits x u))} = ∅ := by
      ext u
      simp [test_prefix,sim,b.no x hx]
    rw [e,measureReal_empty,zero_mul] at h
    have hz : Fintype.card {w : Word (4*p.eval x.length) // test (machine x) w} = 0 := by
      exact_mod_cast h.symm
    exact hz

end
end TemporalFiber.Observed
