module
public import TemporalFiber.StrongMatching
public import TemporalFiber.MatchingTransport

@[expose] public section
namespace TemporalFiber.Hardness
open ComplexityClasses StrongMatching PanelVerifier
variable {S : Code → Type} {M : Model} {read : Parser}

/-- S x is the type of satisfying assignments of the encoded 3SAT instance.
A concrete formula encoding is a parameter of the reduction. -/
noncomputable def number (S : Code → Type) (x : Code) := Nat.card (S x)
def support (F : Code → ℕ) (x : Code) := 0 < F x

structure ManyOne (M : Model) (L K : Code → Prop) where
  program : Program M
  correct : ∀ x, L x ↔ K (program.run x)

def positive {F G : Code → ℕ} (r : Reduction M F G) :
    ManyOne M (support F) (support G) :=
  ⟨⟨r.f,r.time,r.len,r.bound,r.program⟩, r.support⟩

def ParsimoniousComplete (M : Model) (F : Code → ℕ) :=
  SharpP M F ∧ ∀ G, SharpP M G → Nonempty (Reduction M G F)

def NPComplete (M : Model) (K : Code → Prop) :=
  NP M K ∧ ∀ L, NP M L → Nonempty (ManyOne M L K)

/-- External parsimonious Cook–Levin assumption, separate from decision hardness. -/
def CookLevin (M : Model) (S : Code → Type) :=
  ∀ F, SharpP M F → Nonempty (Reduction M F (number S))

def DecisionHard (M : Model) (S : Code → Type) :=
  ∀ L, NP M L → Nonempty (ManyOne M L (support (number S)))

theorem decision_of_counting (cl : CookLevin M S) : DecisionHard M S := by
  rintro L ⟨F,hf,hl⟩
  obtain ⟨r⟩ := cl F hf
  exact ⟨(positive r).program, fun x => (hl x).trans (r.support x)⟩

/- Semantic part of the reduction. It uses the same ordered blocks for
the observed solution and for the complete fiber. -/
namespace Fiber
variable (g : Spec S) (x : Code)

def output := (MatchingTransport.data (g.out x) (g.ready x)).output

theorem restricted : Restricted (output g x) :=
  MatchingTransport.output_ok _ _

noncomputable def equiv : S x ≃ {P // realizes P (output g x)} :=
  (g.equiv x).trans (MatchingTransport.transport _ (g.ready x))

def forward (s : S x) : {P // realizes P (output g x)} :=
  ⟨MatchingTransport.send _ (g.ready x) (g.forward x s),
    MatchingTransport.send_valid _ _ _⟩

theorem forward_eq (s : S x) : forward g x s = equiv g x s := rfl

theorem different (s : S x) :
    (∃ P, realizes P (output g x) ∧ P ≠ (forward g x s).val) ↔
    ∃ t : S x, t ≠ s := by
  constructor
  · rintro ⟨P,hp,hne⟩
    obtain ⟨t,ht⟩ := (equiv g x).surjective ⟨P,hp⟩
    exact ⟨t, fun e => hne (by subst t; exact congrArg Subtype.val ht.symm)⟩
  · rintro ⟨t,ht⟩
    exact ⟨_, (forward g x t).property, fun e =>
      ht ((equiv g x).injective (Subtype.ext e))⟩

theorem work_bound :
    MatchingTransport.visits (g.out x).n
      (∑ j, (MatchingTransport.data (g.out x) (g.ready x)).size j) *
        (32*((MatchingTransport.scale g.rows g.target).eval x.length)^2)^2 ≤
      (MatchingTransport.time g.rows g.target).eval x.length :=
  MatchingTransport.budget _ (g.ready x) (g.row_bound x) (g.target_bound x)

end Fiber

/-- Instance programs for the numeric stage and panel stage. Intermediate
strings may include padding to cover the strong bounds on the original input. -/
structure Build (M : Model) (read : Parser) (g : Spec S) where
  numeric : Program M
  panel : Program M
  parses : ∀ x, ∃ hn ht, read (panel.run (numeric.run x)) =
    some ⟨_,_,Fiber.output g x,hn,ht⟩

variable {g : Spec S}

def reduce (b : Build M read g) : Reduction M (number S) (count read) where
  f := (b.numeric.seq b.panel).run
  len := (b.numeric.seq b.panel).len
  time := (b.numeric.seq b.panel).time
  bound := (b.numeric.seq b.panel).bound
  program := (b.numeric.seq b.panel).impl
  preserves x := by
    obtain ⟨hn,ht,e⟩ := b.parses x
    exact (g.count x).trans (MatchingTransport.parsed_count _ (g.ready x) _ _ hn ht e)

variable {src : WitnessCode S} {inst : MatchingBounds.Input → Code} {dst : OutputCode}

/-- Specialization to TF-69. Counting alone need not supply witness programs. -/
def ofCost (c : Cost M g src inst dst) (panel : Program M)
    (parse : ∀ x, ∃ hn ht, read (panel.run (inst (g.out x))) =
      some ⟨_,_,Fiber.output g x,hn,ht⟩) : Build M read g where
  numeric := c.build
  panel := panel
  parses x := by rw [c.builds]; exact parse x

/-- An observed instance consists of its margins and the supplied valid panel.
No counting-hardness assumption or inverse implementation occurs here. -/
theorem known_program (c : Cost M g src inst dst) (send : Program M)
    (write : ∀ x, {P // realizes P (Fiber.output g x)} → Code)
    (correct : ∀ x s, send.run (dst (g.out x) (g.forward x s)) =
      write x (Fiber.forward g x s)) :
    ∃ p : Program M, ∀ x s, p.run (src x s) = write x (Fiber.forward g x s) := by
  refine ⟨c.send.seq send, fun x s => ?_⟩
  change send.run (c.send.run (src x s)) = _
  rw [c.correct,correct]

theorem sharp_complete (b : Build M read g) (cl : CookLevin M S)
    (parse unit : Poly) (impl : M.verify (verify read) (time parse unit)) :
    ParsimoniousComplete M (count read) := by
  refine ⟨(membership M read parse unit impl).1, ?_⟩
  intro F hf
  obtain ⟨r⟩ := cl F hf
  exact ⟨r.trans (reduce b)⟩

theorem np_complete (b : Build M read g) (hard : DecisionHard M S)
    (parse unit : Poly) (impl : M.verify (verify read) (time parse unit)) :
    NPComplete M (support (count read)) := by
  refine ⟨(membership M read parse unit impl).2, ?_⟩
  intro L hl
  obtain ⟨r⟩ := hard L hl
  let v := positive (reduce b)
  exact ⟨⟨r.program.seq v.program,fun x => (r.correct x).trans (v.correct _)⟩⟩

theorem theorem_six (b : Build M read g) (cl : CookLevin M S)
    (parse unit : Poly) (impl : M.verify (verify read) (time parse unit)) :
    NPComplete M (support (count read)) ∧ ParsimoniousComplete M (count read) :=
  ⟨np_complete b (decision_of_counting cl) parse unit impl,
    sharp_complete b cl parse unit impl⟩

end TemporalFiber.Hardness
