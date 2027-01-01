module
public import TemporalFiber.PositiveGadget
public import TemporalFiber.Selector

@[expose] public section
namespace TemporalFiber.PositiveSAT
open ComplexityClasses StrongMatching

def impossible : Three := ⟨0,[[]],by simp [ThreeOK]⟩

def source (x : Code) : Three := (decodeThree x).getD impossible

def sourceEquiv (x : Code) : ThreeSol x ≃ {v // threeSat (source x) v} := by
  unfold ThreeSol source
  cases decodeThree x with
  | some F => exact Equiv.refl _
  | none =>
    change Empty ≃ {v // threeSat impossible v}
    have h (v : {v // threeSat impossible v}) : False := by
      have := v.property [] (List.mem_cons_self ..)
      simp at this
    exact ⟨Empty.elim,fun v => (h v).elim,(fun a => nomatch a),fun v => (h v).elim⟩

def build (x : Code) := encodePos (PositiveGadget.compile (source x))

def firstLength : Poly :=
  let n := (Poly.const 14).add ((Poly.const 12).mul .size)
  let m := (Poly.const 12).add ((Poly.const 10).mul .size)
  ((n.add m).add (.const 2)).add (((Poly.const 3).mul m).mul n)

theorem first_bound (x : Code) : (build x).length ≤ firstLength.eval x.length := by
  have hs : (source x).vars ≤ x.length ∧ (source x).clauses.length ≤ x.length+1 := by
    unfold source
    cases h : decodeThree x with
    | none => simp [impossible]
    | some F =>
      have hb := three_bounds h
      exact ⟨hb.1, Nat.le.step hb.2⟩
  apply (pos_length (PositiveGadget.compile (source x))).2.trans
  rw [(PositiveGadget.compile_size _).2, (PositiveGadget.compile_size _).1]
  simp only [firstLength,Poly.eval]
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

def first : Stage ThreeSol PosSol where
  run := build
  len := firstLength
  bound := first_bound
  equiv x := ((sourceEquiv x).trans (PositiveGadget.modelsEquiv (source x))).trans
    (posEquiv _).symm

theorem first_count (x : Code) : Nat.card (ThreeSol x) = Nat.card (PosSol (first.run x)) :=
  Nat.card_congr (first.equiv x)

def send (s : Code) : Code :=
  match readThreeWitness s with
  | none => []
  | some ⟨x,v⟩ => posWitness (first.run x) (first.equiv x v)

theorem send_correct (x : Code) (v : ThreeSol x) :
    send (threeWitness x v) = posWitness (first.run x) (first.equiv x v) := by
  rw [send,three_round]

/-- The original instance is supplied separately to the reverse map. -/
def project (x s : Code) : Code :=
  match readPosWitness s with
  | none => []
  | some ⟨y,w⟩ =>
    if h : y = first.run x then threeWitness x ((first.equiv x).symm (h ▸ w)) else []

theorem project_correct (x : Code) (v : PosSol (first.run x)) :
    project x (posWitness (first.run x) v) = threeWitness x ((first.equiv x).symm v) := by
  simp [project,pos_round]

def route (graph : Code → Gadget) (edges : Poly)
    (bound : ∀ x, (graph x).n ≤ edges.eval x.length)
    (second : Stage PosSol (fun x => (graph x).graph.Partition)) : Route ThreeSol PosSol :=
  ⟨graph,edges,bound,first,second⟩

def result (graph : Code → Gadget) (edges : Poly)
    (bound : ∀ x, (graph x).n ≤ edges.eval x.length)
    (second : Stage PosSol (fun x => (graph x).graph.Partition)) : Spec ThreeSol :=
  (route graph edges bound second).result

open Selector

def auxIndex {α : Type} : (e : Expr α) → e.Aux ≃ Fin e.nodes
  | .lit .. | .const .. => Equiv.ofUnique Unit (Fin 1)
  | .gate _ l r =>
    (Equiv.optionCongr ((Equiv.sumCongr (auxIndex l) (auxIndex r)).trans
      finSumFinEquiv)).trans (finSuccEquiv _).symm

variable {n : ℕ} (e : Expr (Fin n))

def selectorIndex : e.select.Var ≃ Fin ((n+1)+(3+e.select.nodes)) :=
  (Equiv.sumCongr (finSuccEquiv n).symm
    ((Equiv.sumCongr (Equiv.refl _) (auxIndex e.select)).trans finSumFinEquiv)).trans
      finSumFinEquiv

def literals (c : Selector.Clause e.select.Var) : Clause ((n+1)+(3+e.select.nodes)) :=
  [(selectorIndex e c.a,!c.x),(selectorIndex e c.b,!c.y),(selectorIndex e c.c,!c.z)]

def selectorFormula : Three :=
  ⟨_,e.select.cnf.map (literals e),by simp [ThreeOK,literals]⟩

theorem selector_iff (v : Word (selectorFormula e).vars) :
    threeSat (selectorFormula e) v ↔ Selector.Sat (fun i => v (selectorIndex e i)) e.select.cnf := by
  have flip (a b : Bool) : a = (!b) ↔ a ≠ b := by cases a <;> cases b <;> decide
  change (∀ c ∈ e.select.cnf.map (literals e), ∃ l ∈ c, v l.1 = l.2) ↔ _
  rw [List.forall_mem_map]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  simp only [literals,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
    flip]
  tauto

def selectorAssignments : e.Solutions ≃ {v // threeSat (selectorFormula e) v} where
  toFun w := ⟨fun i => w.val ((selectorIndex e).symm i),
    (selector_iff e _).mpr (by simpa using w.property)⟩
  invFun v := ⟨fun i => v.val (selectorIndex e i),(selector_iff e _).mp v.property⟩
  left_inv w := by apply Subtype.ext; funext i; simp
  right_inv v := by
    apply Subtype.ext
    funext i
    exact congrArg v.val ((selectorIndex e).apply_symm_apply i)

def selectorCode := encodeThree (selectorFormula e)

def selectorEquiv : e.Solutions ≃ ThreeSol (selectorCode e) :=
  (selectorAssignments e).trans (threeEquiv _).symm

def selectorKnown : ThreeSol (selectorCode e) := selectorEquiv e (e.encode none)

def selected : Option e.Models ≃ ThreeSol (selectorCode e) :=
  e.equivalence.trans (selectorEquiv e)

theorem selected_none : selected e none = selectorKnown e := rfl

def unsome {α β : Type} (f : Option α ≃ β) (w : {y // y ≠ f none}) : α :=
  (f.symm w.val).get (by
    cases h : f.symm w.val with
    | some => rfl
    | none => exact False.elim (w.property ((f.apply_symm_apply _).symm.trans (congrArg f h))))

def otherEquiv {α β : Type} (f : Option α ≃ β) : α ≃ {y // y ≠ f none} where
  toFun x := ⟨f (some x),fun h => (show some x ≠ (none : Option α) by simp) (f.injective h)⟩
  invFun := unsome f
  left_inv x := by simp [unsome]
  right_inv w := by
    apply Subtype.ext
    change f (some (unsome f w)) = w.val
    unfold unsome
    rw [Option.some_get, Equiv.apply_symm_apply]

def alternatives : e.Models ≃
    {w : ThreeSol (selectorCode e) // w ≠ selected e none} :=
  otherEquiv (selected e)

def afterFirst {α : Type} (x : Code) (f : Option α ≃ ThreeSol x) :
    α ≃ {w : PosSol (first.run x) // w ≠ first.equiv x (f none)} :=
  otherEquiv (f.trans (first.equiv x))

end TemporalFiber.PositiveSAT
