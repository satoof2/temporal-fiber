module
public import TemporalFiber.StandardHardness
public import TemporalFiber.CookDecision
public import TemporalFiber.SelectorProgram
public import TemporalFiber.SamplerProgram

@[expose] public section
noncomputable section
namespace TemporalFiber.StandardObserved
open ComplexityClasses Hardness StandardClasses PositiveSAT
open SamplerProgram PanelCodec AlternativeMass MeasureTheory
open scoped ENNReal Classical

/-- On the encoded observation only another valid panel can be accepted. -/
theorem language_iff {n T : ℕ} (M : Margins n T) (X : Panel n T)
    (hr : PanelVerifier.Restricted M) (hx : realizes X M) :
    language (observation M X) ↔ ∃ Y, realizes Y M ∧ Y ≠ X := by
  constructor
  · rintro ⟨w,hw⟩
    cases h : readPanel n T w with
    | none => simp [other,h] at hw
    | some Y =>
      rw [Fast.readPanel_sound h] at hw
      obtain ⟨_,_,hy,hd⟩ := (other_iff M X Y).mp hw
      exact ⟨Y,hy,(PanelVerifier.different_iff _ _).mp hd⟩
  · rintro ⟨Y,hy,hd⟩
    exact ⟨panel Y,(other_iff M X Y).mpr ⟨hr,hx,hy,(PanelVerifier.different_iff _ _).mpr hd⟩⟩

open SelectorProgram
def supplied (x : Code) :=
  observation (Fiber.output StandardHardness.spec (selector x))
    (Fiber.forward StandardHardness.spec (selector x) (known x)).val

theorem supplied_program : ∃ p : StrongMatching.Program standard, ∀ x, p.run x = supplied x := by
  obtain ⟨t,h⟩ := SelectorProgram.known_program
  obtain ⟨p,hp⟩ := StandardHardness.known_program
  let q : StrongMatching.Program standard := ⟨observed,t,t,h.length,h⟩
  exact ⟨q.seq p,fun x => hp (selector x) (known x)⟩

theorem supplied_iff (x : Code) :
    language (supplied x) ↔ support (number ThreeSol) x := by
  unfold supplied
  rw [language_iff _ _ (StandardHardness.restricted _) (Fiber.forward _ _ _).property,
    StandardHardness.alternative_iff,SelectorProgram.alternative_iff,
    support,number,Nat.card_pos_iff]
  exact ⟨fun h => ⟨h,inferInstance⟩,And.left⟩

theorem supplied_count (x : Code) :
    PanelVerifier.count PanelCodec.parse (StandardHardness.three_to_panel.f (selector x)) =
      Nat.card (ThreeSol x) + 1 := by
  rw [← StandardHardness.preserves,← Nat.card_congr (extension x)]
  let _ := Fintype.ofFinite (ThreeSol x)
  simp [Nat.card_eq_fintype_card]

theorem collapse (h : RP standard language) : NP standard = RP standard := by
  obtain ⟨p,hp⟩ := supplied_program
  have e : support (number ThreeSol) = language ∘ p.run := by
    funext x
    exact propext (by simp only [Function.comp_apply,hp,supplied_iff])
  have sat : RP standard (support (number ThreeSol)) := by
    rw [e]
    exact h.preimage p.impl p.bound
  funext L
  apply propext
  refine ⟨fun hl => ?_, RP.np⟩
  obtain ⟨r⟩ := CookDecision.decisionHard L hl
  have he : L = support (number ThreeSol) ∘ r.program.run :=
    funext fun x => propext (r.correct x)
  rw [he]
  exact sat.preimage r.program.impl r.program.bound

variable {Q W : Type} [Fintype Q] [Fintype W] (m : Sampler Q W) (q : Poly)

theorem exact_expected_implies_np_eq_rp
    (spec : ∀ {n T} (M : Margins n T) (X : Panel n T), PanelVerifier.Restricted M → realizes X M →
      0 < q.eval (observation M X).length ∧
      (∫⁻ t, duration m (observation M X) t ∂fair) ≤ q.eval (observation M X).length ∧
      law m n T (observation M X) = uniform (solutions M)) :
    NP standard = RP standard :=
  collapse (expected_rp m q spec)

theorem tv_quarter_implies_np_eq_rp
    (spec : ∀ {n T} (M : Margins n T) (X : Panel n T), PanelVerifier.Restricted M → realizes X M →
      (∀ t, halted m (observation M X) t (q.eval (observation M X).length)) ∧
      TVLe (law m n T (observation M X)) (uniform (solutions M)) (1/4)) :
    NP standard = RP standard :=
  collapse (tv_rp m q spec)

end TemporalFiber.StandardObserved
