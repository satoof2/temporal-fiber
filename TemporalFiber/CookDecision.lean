module
public import TemporalFiber.CookReduction
public import TemporalFiber.Observed
public import TemporalFiber.PositiveStage

@[expose] public section
namespace TemporalFiber.CookDecision
open ComplexityClasses Hardness StandardClasses PositiveSAT Observed
open AlternativeMass MeasureTheory SamplerCutoff
open scoped Classical
noncomputable section

theorem decisionHard : DecisionHard standard ThreeSol :=
  decision_of_counting CookReduction.cookLevin

theorem sat_iff (x : Code) :
    support (number ThreeSol) x ↔ ∃ v, threeSat (source x) v := by
  rw [support,number,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨w⟩,_⟩
    exact ⟨_,(sourceEquiv x w).property⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨(sourceEquiv x).symm ⟨v,hv⟩⟩,inferInstance⟩

theorem invalid {x : Code} (h : decodeThree x = none) :
    ¬ support (number ThreeSol) x := by
  let _ := invalidThree h
  simp [support,number]

theorem empty_clauses (n : ℕ) :
    support (number ThreeSol) (encodeThree ⟨n,[],by simp [ThreeOK]⟩) := by
  rw [sat_iff,source,decodeThree_encode]
  exact ⟨fun _ => false,fun _ hc => (List.not_mem_nil hc).elim⟩

def expr (x : Code) := Selector.Expr.fromCNF (source x).clauses

/-- The selector introduces one known solution even for a malformed input. -/
def bridge (g : StrongMatching.Spec ThreeSol) : Bridge ThreeSol where
  vars x := (source x).vars
  expr := expr
  models x := (Equiv.subtypeEquivRight (fun v =>
    Selector.Expr.fromCNF_eval v (source x).clauses)).trans (sourceEquiv x).symm
  selected x := selectorCode (expr x)
  compile x := selectorEquiv (expr x)
  g := g

theorem known (g : StrongMatching.Spec ThreeSol) (x : Code) :
    (bridge g).obs x = Fiber.forward g (selectorCode (expr x)) (selectorKnown (expr x)) :=
  rfl

theorem invalid_unique (g : StrongMatching.Spec ThreeSol) {x : Code}
    (h : decodeThree x = none) : Fintype.card ((bridge g).Point x) = 1 := by
  let _ := invalidThree h
  rw [Bridge.size]
  simp [number]

variable (b : Bridge ThreeSol) {q : Poly}

/-- The remaining implementation premise covers observation construction,
sampling, validation and the three independent trials. -/
theorem observed_tv (draw : Draw b q)
    (tv : ∀ x, TVLe (law b draw x) (uniform Finset.univ) (1/4))
    (impl : Implemented standard (trial b draw)) : NP standard = RP standard :=
  Observed.observed_tv b decisionHard draw tv impl

variable {Ω State : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Exact uniformity and the runtime bound refer to the same random run.
The clocked implementation rejects invalid outputs and timeouts. -/
theorem observed_expected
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
    (impl : Implemented standard (stopped p machine)) : NP standard = RP standard :=
  Observed.observed_expected b μ decisionHard p pos machine bits out T hint mean exactLaw fair sim impl

end
end TemporalFiber.CookDecision
