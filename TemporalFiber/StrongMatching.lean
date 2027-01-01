module
public import TemporalFiber.ComplexityClasses
public import TemporalFiber.TriangleNumbers
public import TemporalFiber.MatchingBounds

@[expose] public section
namespace TemporalFiber.StrongMatching
open ComplexityClasses TriangleNumbers MatchingBounds

/-- Equal edge counts use Graph.lengths. The gadget contract includes removal
of isolated vertices and a nonempty edge family. -/
structure Gadget where
  u : ℕ
  v : ℕ
  w : ℕ
  n : ℕ
  graph : Graph u v w n n n
  positive : 0 < n
  balanced : graph.balance
  covered : graph.covered

namespace Gadget
variable (D : Gadget)

def q := Graph.base D.u D.v D.w

def raw : Input :=
  ⟨D.n, D.graph.Xnum D.q, D.graph.Ynum D.q, D.graph.Znum D.q, Graph.target D.q⟩

theorem valid : D.raw.Valid := by
  have h := Graph.radix D.positive D.graph
  have ord (i j k) : 0 < D.raw.X i ∧ D.raw.X i < D.raw.Y j ∧
      D.raw.Y j < D.raw.Z k ∧ D.raw.Z k < D.raw.B := D.graph.ordered h i j k
  constructor
  · intro i
    obtain ⟨a,b,c,_⟩ := ord i i i
    exact ⟨a,a.trans b,(a.trans b).trans c⟩
  rintro ⟨t,i⟩ ⟨s,j⟩ e
  have xy := (ord i j j).2.1
  have yz := (ord i i j).2.2.1
  have xz := (ord i j j).2.1.trans (ord i j j).2.2.1
  have yx := (ord j i i).2.1
  have zy := (ord j j i).2.2.1
  have zx := (ord j i i).2.1.trans (ord j i i).2.2.1
  fin_cases t <;> fin_cases s <;> simp at e ⊢
  · exact D.graph.injX h e
  · exact (xy.ne e).elim
  · exact (xz.ne e).elim
  · exact (yx.ne e.symm).elim
  · exact D.graph.injY h e
  · exact (yz.ne e).elim
  · exact (zx.ne e.symm).elim
  · exact (zy.ne e.symm).elim
  · exact D.graph.injZ h e

theorem raw_total : D.raw.total = D.raw.n * D.raw.B :=
  D.graph.total (Graph.radix D.positive D.graph) D.balanced

def solutions : D.graph.Partition ≃ D.raw.normalize.Sol :=
  (D.graph.reduction (Graph.radix D.positive D.graph)).trans (D.raw.transport D.valid)

theorem strong : D.raw.normalize.n ≤ D.n+2 ∧
    D.raw.normalize.B ≤ 19*(2*D.n)^6 + 12 := by
  have h : D.raw.B ≤ 19*(2*D.n)^6 :=
    (D.graph.size_bound D.balanced D.covered le_rfl).1
  unfold Input.normalize
  split_ifs
  · simp [Input.yes,Input.fixed]
  · have : D.raw.n = D.n := rfl
    omega
  · simp [Input.no,Input.fixed]

end Gadget

def sixth (p : Poly) : Poly :=
  let q := Poly.mul (.const 2) p
  .mul (.const 19) (q.mul (q.mul (q.mul (q.mul (q.mul q)))))

theorem sixth_eval (p : Poly) (n : ℕ) :
    (sixth p).eval n = 19*(2*p.eval n)^6 := by
  simp only [sixth,Poly.eval]
  ring

/-- Common interface for a direct strong ASP hypothesis or the gadget route. -/
structure Spec (S : Code → Type) where
  out : Code → Input
  ready : ∀ x, (out x).Ready
  equiv : ∀ x, S x ≃ (out x).Sol
  rows : Poly
  target : Poly
  row_bound : ∀ x, (out x).n ≤ rows.eval x.length
  target_bound : ∀ x, (out x).B ≤ target.eval x.length

structure Stage (S T : Code → Type) where
  run : Code → Code
  len : Poly
  bound : ∀ x, (run x).length ≤ len.eval x.length
  equiv : ∀ x, S x ≃ T (run x)

variable {S T U : Code → Type}

def Stage.thenSpec (f : Stage S T) (g : Spec T) : Spec S where
  out x := g.out (f.run x)
  ready _ := g.ready _
  equiv x := (f.equiv x).trans (g.equiv _)
  rows := g.rows.comp f.len
  target := g.target.comp f.len
  row_bound x := (g.row_bound _).trans (g.rows.mono (f.bound x))
  target_bound x := (g.target_bound _).trans (g.target.mono (f.bound x))

def numeric (D : Code → Gadget) (p : Poly) (h : ∀ x, (D x).n ≤ p.eval x.length) :
    Spec (fun x => (D x).graph.Partition) where
  out x := (D x).raw.normalize
  ready x := (D x).raw.ready (D x).valid
  equiv x := (D x).solutions
  rows := p.add (.const 2)
  target := (sixth p).add (.const 12)
  row_bound x := (D x).strong.1.trans (Nat.add_le_add_right (h x) 2)
  target_bound x := by
    apply (D x).strong.2.trans
    simp only [Poly.eval,sixth_eval]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 19
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (h x)) 6)) 12


namespace Spec
variable (g : Spec S)

theorem count (x : Code) : Nat.card (S x) = Nat.card (g.out x).Sol :=
  Nat.card_congr (g.equiv x)

def forward (x : Code) (s : S x) := g.equiv x s

theorem recover (x : Code) (s : S x) :
    (g.equiv x).symm (g.forward x s) = s := (g.equiv x).symm_apply_apply s

theorem values (x : Code) (i : Fin (g.out x).n) :
    (g.out x).X i < g.target.eval x.length ∧
    (g.out x).Y i < g.target.eval x.length ∧
    (g.out x).Z i < g.target.eval x.length := by
  obtain ⟨a,b,c⟩ := (g.ready x).2.2.2 i
  have e := g.target_bound x
  exact ⟨a.trans_le e,b.trans_le e,c.trans_le e⟩

end Spec

/-- External stages: S is full 3SAT assignments and T is positive
one-in-three assignments. Both stage equivalences include all variables. -/
structure Route (S T : Code → Type) where
  graph : Code → Gadget
  edges : Poly
  bound : ∀ x, (graph x).n ≤ edges.eval x.length
  first : Stage S T
  second : Stage T (fun x => (graph x).graph.Partition)

def Route.result (r : Route S T) : Spec S :=
  r.first.thenSpec (r.second.thenSpec (numeric r.graph r.edges r.bound))

/-- A polynomial time program with a separate output-length bound. -/
structure Program (M : Model) where
  run : Code → Code
  time : Poly
  len : Poly
  bound : ∀ x, (run x).length ≤ len.eval x.length
  impl : M.map run time

variable {M : Model}

def Program.seq (f g : Program M) : Program M where
  run := g.run ∘ f.run
  time := seqCost f.time g.time f.len
  len := g.len.comp f.len
  bound x := (g.bound _).trans (g.len.mono (f.bound x))
  impl := M.seq f.impl g.impl f.bound

abbrev WitnessCode (S : Code → Type) := ∀ x, S x → Code
abbrev OutputCode := ∀ D : Input, D.Sol → Code

/-- Encodings of a supplied witness include its instance. -/
structure StageCost (M : Model) (f : Stage S T)
    (src : WitnessCode S) (dst : WitnessCode T) where
  time : Poly
  build : M.map f.run time
  send : Program M
  correct : ∀ x s, send.run (src x s) = dst (f.run x) (f.equiv x s)

/-- No inverse time bound is required here. -/
structure Cost (M : Model) (g : Spec S) (src : WitnessCode S)
    (inst : Input → Code) (dst : OutputCode) where
  build : Program M
  builds : ∀ x, build.run x = inst (g.out x)
  send : Program M
  correct : ∀ x s, send.run (src x s) = dst (g.out x) (g.forward x s)

def InverseCost (M : Model) (g : Spec S) (src : WitnessCode S) (dst : OutputCode) :=
  ∃ p : Program M, ∀ x s, p.run (dst (g.out x) s) = src x ((g.equiv x).symm s)

variable {src : WitnessCode S} {mid : WitnessCode T}
  {inst : Input → Code} {dst : OutputCode}

def combine {f : Stage S T} {g : Spec T} (a : StageCost M f src mid)
    (b : Cost M g mid inst dst) : Cost M (f.thenSpec g) src inst dst where
  build := Program.seq ⟨f.run,a.time,f.len,f.bound,a.build⟩ b.build
  builds x := b.builds (f.run x)
  send := a.send.seq b.send
  correct x s := by
    change b.send.run (a.send.run (src x s)) = _
    rw [a.correct]
    exact b.correct _ _

def Route.cost (r : Route S T)
    {edge : WitnessCode (fun x => (r.graph x).graph.Partition)}
    (a : StageCost M r.first src mid) (b : StageCost M r.second mid edge)
    (c : Cost M (numeric r.graph r.edges r.bound) edge inst dst) :
    Cost M r.result src inst dst := combine a (combine b c)

/-- The target counting function must agree on encoded ready inputs.
Its behavior on malformed strings is irrelevant here. -/
def Cost.reduction {g : Spec S} (c : Cost M g src inst dst) (F : Code → ℕ)
    (hf : ∀ D : Input, D.Ready → F (inst D) = Nat.card D.Sol) :
    Reduction M (fun x => Nat.card (S x)) F where
  f := c.build.run
  len := c.build.len
  time := c.build.time
  bound := c.build.bound
  program := c.build.impl
  preserves x := by rw [c.builds, hf _ (g.ready x), g.count x]

end TemporalFiber.StrongMatching
