module
public import TemporalFiber.TriangleCode
public import TemporalFiber.TriangleEquiv

@[expose] public section
noncomputable section
namespace TemporalFiber.TriangleStage
open ComplexityClasses StrongMatching PositiveSAT TriangleGlue

/-- Every variable occurs in exactly three of these four clauses. -/
def impossible : PositiveSAT.Pos :=
  ⟨4, [(0,1,2), (0,1,3), (0,2,3), (1,2,3)], by decide⟩

theorem impossible_unsat (w : Word impossible.vars) : ¬ posSat impossible w := by
  intro h
  change Word 4 at w
  change ∀ c ∈ ([(0,1,2), (0,1,3), (0,2,3), (1,2,3)] : List (Triple 4)),
    (w c.1).toNat + (w c.2.1).toNat + (w c.2.2).toNat = 1 at h
  have a := h (0,1,2) (by decide)
  have b := h (0,1,3) (by decide)
  have c := h (0,2,3) (by decide)
  have d := h (1,2,3) (by decide)
  dsimp only at a b c d
  have e : 3 * ((w 0).toNat + (w 1).toNat + (w 2).toNat + (w 3).toNat) = 4 := by
    omega
  omega

def source (x : Code) : PositiveSAT.Pos := (decodePos x).getD impossible

theorem empty_invalid : decodePos [] = none := by
  cases h : decodePos [] with
  | none => rfl
  | some F =>
    have e := (pos_length F).1
    rw [pos_canonical h] at e
    simp at e

def sourceEquiv (x : Code) : PosSol x ≃ TriangleEquiv.Solution (source x) := by
  unfold PosSol source
  cases decodePos x with
  | some F => exact Equiv.refl _
  | none =>
    change Empty ≃ {v // posSat impossible v}
    have bad (s : {v // posSat impossible v}) := impossible_unsat s.val s.property
    exact ⟨Empty.elim, fun s => (bad s).elim, (fun a => nomatch a), fun s => (bad s).elim⟩

def build (x : Code) := TriangleCode.encode (buildGadget (source x))

@[simp] theorem decode_build (x : Code) :
    TriangleCode.decode (build x) = buildGadget (source x) :=
  TriangleCode.decode_encode _

theorem decode_valid {x : Code} {F : PositiveSAT.Pos} (h : decodePos x = some F) :
    TriangleCode.decode (build x) = buildGadget F := by
  simp [source, h]

theorem decode_invalid {x : Code} (h : decodePos x = none) :
    TriangleCode.decode (build x) = buildGadget impossible := by
  simp [source, h]

def edgePoly : Poly :=
  let side := (Poly.const 12).mul (.add .size (.const 5))
  (Poly.size.add (.const 4)).mul (side.mul side)

def tablePoly : Poly :=
  ((Poly.const 4).mul (edgePoly.add (.const 1))).add
    ((Poly.const 6).mul (edgePoly.mul edgePoly))

theorem source_bounds (x : Code) :
    (source x).vars ≤ x.length+4 ∧ (source x).clauses.length ≤ x.length+4 := by
  unfold source
  cases h : decodePos x with
  | none => simp [impossible]
  | some F =>
    obtain ⟨hv,hc⟩ := pos_bounds h
    simp only [Option.getD_some]
    omega

theorem edge_bound (x : Code) :
    (TriangleCode.decode (build x)).n ≤ edgePoly.eval x.length := by
  rw [decode_build]
  obtain ⟨hv,hc⟩ := source_bounds x
  apply (n_bound (source x)).trans
  simp only [edgePoly, Poly.eval, pow_two]
  have hs := Nat.mul_le_mul_left 12 (show (source x).clauses.length+1 ≤ x.length+5 by omega)
  exact Nat.mul_le_mul hv (Nat.mul_le_mul hs hs)

theorem table_bound (x : Code) : (build x).length ≤ tablePoly.eval x.length := by
  have h := edge_bound x
  rw [decode_build] at h
  exact (TriangleCode.encode_length _).trans (Nat.add_le_add
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right h 1))
    (Nat.mul_le_mul_left 6 (Nat.mul_le_mul h h)))

def transport (D : Gadget) : D.graph.Partition ≃ TriangleCode.Part (TriangleCode.encode D) :=
  Equiv.cast (congrArg (fun G : Gadget => G.graph.Partition)
    (TriangleCode.decode_encode D).symm)

def second : Stage PosSol TriangleCode.Part where
  run := build
  len := tablePoly
  bound := table_bound
  equiv x := ((sourceEquiv x).trans (TriangleEquiv.assignmentEquiv (source x))).trans
    (transport (buildGadget (source x)))

def spec : Spec PosSol := second.thenSpec TriangleCode.numeric

theorem count (x : Code) : Nat.card (PosSol x) = Nat.card (spec.out x).Sol :=
  spec.count x

theorem invalid_count {x : Code} (h : decodePos x = none) :
    Nat.card (spec.out x).Sol = 0 := by
  let _ := invalidPos h
  rw [← count]
  simp

theorem empty_count : Nat.card (spec.out []).Sol = 0 :=
  invalid_count empty_invalid

abbrev forward := spec.forward

theorem recover (x : Code) (s : PosSol x) :
    (spec.equiv x).symm (forward x s) = s := by
  unfold forward
  exact spec.recover x s

def route {S : Code → Type} (first : Stage S PosSol) : Route S PosSol :=
  TriangleCode.route first second

theorem route_result {S : Code → Type} (first : Stage S PosSol) :
    (route first).result = first.thenSpec spec := rfl

end TemporalFiber.TriangleStage
