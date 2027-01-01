module
public import TemporalFiber.ComplexityClasses
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace TemporalFiber.StandardMachine
open ComplexityClasses

abbrev Symbol := Option Bool
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A missing command leaves this tape unchanged. Otherwise overwrite only
the scanned cell, then move by at most one position. -/
abbrev Cmd := Option (Symbol × Dir)

structure Tape where
  l : List Symbol
  head : Symbol
  r : List Symbol

def blank : Tape := ⟨[],none,[]⟩
def input (x : Code) : Tape := ⟨[],none,x.map some⟩
def output (y : Code) : Tape := ⟨y.reverse.map some,none,[]⟩

def push (b : Symbol) (xs : List Symbol) :=
  if b = none ∧ xs = [] then [] else b :: xs

def Tape.act (t : Tape) : Cmd → Tape
  | none => t
  | some (b,.stay) => ⟨t.l,b,t.r⟩
  | some (b,.left) => ⟨t.l.tail,t.l.head?.join,push b t.r⟩
  | some (b,.right) => ⟨push b t.l,t.r.head?.join,t.r.tail⟩

theorem step_bound (t : Tape) (c : Cmd) : (t.act c).l.length ≤ t.l.length + 1 := by
  rcases c with _|⟨b,_|_|_⟩ <;> simp [Tape.act,push] <;> first | omega | (split <;> simp)

/-- Two distinguished tapes and a fixed finite family of work tapes. -/
structure Bank (W α : Type) where
  src : α
  dst : α
  aux : W → α

variable {W V Q R α β : Type}
def Bank.map (f : α → β) (s : Bank W α) : Bank W β :=
  ⟨f s.src, f s.dst, fun i => f (s.aux i)⟩

abbrev Memory (W : Type) := Bank W Tape

def start (W : Type) (x : Code) : Memory W := ⟨input x, blank, fun _ => blank⟩
def read (s : Memory W) := s.map Tape.head
def act (s : Memory W) (c : Bank W Cmd) : Memory W :=
  ⟨s.src.act c.src, s.dst.act c.dst, fun i => (s.aux i).act (c.aux i)⟩

def idle (W : Type) : Bank W Cmd := ⟨none,none,fun _ => none⟩

/-- The controller only sees the finite tuple of scanned symbols.
A missing instruction halts without an extra clock tick. -/
structure Machine (Q W : Type) where
  init : Q
  delta : Q → Bank W Symbol → Option (Q × Bank W Cmd)

variable {m : Machine Q W}

/-- Exact elapsed time, with no transitions available from a halted state. -/
inductive Steps (m : Machine Q W) : Q → Memory W → ℕ → Q → Memory W → Prop
  | refl (q s) : Steps m q s 0 q s
  | step {q s q' c k r t} (h : m.delta q (read s) = some (q', c))
      (tail : Steps m q' (act s c) k r t) : Steps m q s (k+1) r t

theorem Steps.append {q s k r t l v u} (a : Steps m q s k r t)
    (b : Steps m r t l v u) : Steps m q s (k+l) v u := by
  induction a with
  | refl => simpa using b
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih b)

theorem run_bound {q s k r t} (a : Steps m q s k r t) :
    t.dst.l.length ≤ s.dst.l.length + k := by
  induction a with
  | refl => simp
  | @step q s q' c k r t _ _ ih =>
    have he := step_bound s.dst c.dst
    change t.dst.l.length ≤ (s.dst.act c.dst).l.length + k at ih
    omega

/-- Input starts immediately before the word. On halting the output head
must be immediately after a contiguous word with blank exterior. -/
def Runs (m : Machine Q W) (x y : Code) (k : ℕ) : Prop :=
  ∃ q s, Steps m m.init (start W x) k q s ∧ m.delta q (read s) = none ∧ s.dst = output y

theorem output_length {x y k} (h : Runs m x y k) : y.length ≤ k := by
  obtain ⟨q,s,a,_,e⟩ := h
  simpa [e,output,start,blank] using run_bound a

abbrev Both (W V : Type) := W ⊕ V ⊕ Bool

def pack (a : Bank W α) (b : Bank V α) : Bank (Both W V) α :=
  ⟨a.src,b.dst,fun
    | .inl i => a.aux i
    | .inr (.inl j) => b.aux j
    | .inr (.inr false) => a.dst
    | .inr (.inr true) => b.src⟩

def fstBank (s : Bank (Both W V) α) : Bank W α :=
  ⟨s.src,s.aux (.inr (.inr false)),fun i => s.aux (.inl i)⟩
def sndBank (s : Bank (Both W V) α) : Bank V α :=
  ⟨s.aux (.inr (.inr true)),s.dst,fun i => s.aux (.inr (.inl i))⟩

theorem act_pack (a : Memory W) (b : Memory V) (c : Bank W Cmd) (d : Bank V Cmd) :
    act (pack a b) (pack c d) = pack (act a c) (act b d) := by
  unfold act pack
  congr 1
  funext i
  rcases i with i|j|(_|_) <;> rfl

theorem start_pack (x : Code) :
    start (Both W V) x = pack (start W x) (start V []) := by
  unfold start pack
  congr 1
  funext i
  rcases i with i|j|(_|_) <;> rfl

inductive Phase (Q R : Type) where
  | first (q : Q)
  | copy
  | last (r : R)

def transfer (W V : Type) (b : Symbol) : Bank (Both W V) Cmd :=
  pack ⟨none,some (none,.left),fun _ => none⟩
       ⟨some (b,.left),none,fun _ => none⟩

def compose (m : Machine Q W) (p : Machine R V) : Machine (Phase Q R) (Both W V) where
  init := .first m.init
  delta q s := match q with
    | .first i => match m.delta i (fstBank s) with
      | some (i',c) => some (.first i',pack c (idle V))
      | none => some (.copy,transfer W V none)
    | .copy => match (fstBank s).dst with
      | none => some (.last p.init,idle _)
      | some b => some (.copy,transfer W V (some b))
    | .last j => (p.delta j (sndBank s)).map fun (j',c) => (.last j',pack (idle W) c)

variable {p : Machine R V}

theorem first_steps (p : Machine R V) (b : Memory V) {q s k r t}
    (h : Steps m q s k r t) :
    Steps (compose m p) (.first q) (pack s b) k (.first r) (pack t b) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' c k r t he _ ih =>
    refine .step (q' := .first q') (c := pack c (idle V)) ?_ ?_
    · change m.delta q (fstBank (read (pack s b))) = _ at he
      simp [compose, he]
    · rw [act_pack]; exact ih

theorem last_steps (m : Machine Q W) (a : Memory W) {q s k r t}
    (h : Steps p q s k r t) :
    Steps (compose m p) (.last q) (pack a s) k (.last r) (pack a t) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' c k r t he _ ih =>
    refine .step (q' := .last q') (c := pack (idle W) c) ?_ ?_
    · change p.delta q (sndBank (read (pack a s))) = _ at he
      simp [compose, he]
    · rw [act_pack]; exact ih

/-- Bits still to be copied in right-to-left order, including the scanned cell. -/
def scan (xs : Code) : Tape := ⟨xs.tail.map some,xs.head?,[]⟩

theorem scan_next (b : Bool) (xs : Code) :
    (scan (b::xs)).act (some (none,.left)) = scan xs := by
  cases xs <;> rfl

theorem copy_steps (m : Machine Q W) (p : Machine R V) (a : Memory W)
    (xs ys : Code) :
    Steps (compose m p) .copy (pack {a with dst := scan xs} (start V ys))
      (xs.length+1) (.last p.init) (pack {a with dst := blank} (start V (xs.reverse ++ ys))) := by
  induction xs generalizing ys with
  | nil =>
    refine .step (q' := .last p.init) (c := idle _) rfl ?_
    exact .refl _ _
  | cons b xs ih =>
    refine .step (q' := .copy) (c := transfer W V (some b)) rfl ?_
    unfold transfer
    rw [act_pack]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    change Steps _ _ (pack {a with dst := (scan (b::xs)).act (some (none,.left))}
      (start V (b::ys))) _ _ _
    rw [scan_next]
    exact ih (b::ys)

theorem bridge (m : Machine Q W) (p : Machine R V) (a : Memory W) (q : Q) (y : Code)
    (halt : m.delta q (read a) = none) (out : a.dst = output y) :
    Steps (compose m p) (.first q) (pack a (start V [])) (y.length+2)
      (.last p.init) (pack {a with dst := blank} (start V y)) := by
  refine .step (q' := .copy) (c := transfer W V none) ?_ ?_
  · change m.delta q (fstBank (read (pack a (start V [])))) = none at halt
    simp [compose, halt]
  · unfold transfer
    rw [act_pack]
    have he : a.dst.act (some (none,.left)) = scan y.reverse := by
      rw [out]
      unfold output
      generalize y.reverse = l
      cases l <;> rfl
    change Steps _ _ (pack {a with dst := a.dst.act (some (none,.left))} (start V [])) _ _ _
    rw [he]
    simpa using copy_steps m p a y.reverse []

theorem compose_runs {x y z : Code} {i j : ℕ} (hm : Runs m x y i) (hp : Runs p y z j) :
    Runs (compose m p) x z (i + (y.length+2) + j) := by
  obtain ⟨q,a,ha,hq,hy⟩ := hm
  obtain ⟨r,b,hb,hr,hz⟩ := hp
  let a' := {a with dst := blank}
  refine ⟨.last r,pack a' b,?_,?_,hz⟩
  · rw [start_pack]
    exact ((first_steps p (start V []) ha).append (bridge m p a q y hq hy)).append
      (last_steps m a' hb)
  · change p.delta r (sndBank (read (pack a' b))) = none at hr
    simp [compose,hr]


/-- All executable leaves have finite control and a finite, input-independent
number of work tapes. The two I/O tapes are additional. -/
structure Hardware where
  State : Type
  Work : Type
  states : Fintype State
  tapes : Fintype Work
  machine : Machine State Work

attribute [instance] Hardware.states Hardware.tapes

def phaseEquiv (Q R : Type) : (Q ⊕ Option R) ≃ Phase Q R where
  toFun
    | .inl q => .first q
    | .inr none => .copy
    | .inr (some r) => .last r
  invFun
    | .first q => .inl q
    | .copy => .inr none
    | .last r => .inr (some r)
  left_inv := by rintro (q|(_|r)) <;> rfl
  right_inv := by rintro (q|_|r) <;> rfl

def Hardware.seq (a b : Hardware) : Hardware where
  State := Phase a.State b.State
  Work := Both a.Work b.Work
  states := Fintype.ofEquiv _ (phaseEquiv a.State b.State)
  tapes := inferInstance
  machine := compose a.machine b.machine

inductive Pipeline where
  | leaf (a : Hardware)
  | seq (l r : Pipeline)

def compile : Pipeline → Hardware
  | .leaf a => a
  | .seq l r => (compile l).seq (compile r)

def joins : Pipeline → ℕ
  | .leaf _ => 0
  | .seq l r => joins l + joins r + 1

/-- The abstract clock counts exactly the sum of leaf times. -/
inductive Eval : Pipeline → Code → Code → ℕ → Prop
  | leaf {a : Hardware} {x y k} (h : Runs a.machine x y k) : Eval (.leaf a) x y k
  | seq {l r x y z i j} (hl : Eval l x y i) (hr : Eval r y z j) :
      Eval (.seq l r) x z (i+j)

theorem Eval.length {d x y k} (h : Eval d x y k) : y.length ≤ k := by
  induction h with
  | leaf h => exact output_length h
  | seq _ _ _ ih => omega

theorem flatten {d x y k} (h : Eval d x y k) :
    ∃ j, Runs (compile d).machine x y j ∧ j ≤ k + joins d * (k+2) := by
  induction h with
  | @leaf a x y k h => exact ⟨k,h,by simp [joins]⟩
  | @seq l r x y z i j hl hr il ir =>
    obtain ⟨u,hu,bu⟩ := il
    obtain ⟨v,hv,bv⟩ := ir
    refine ⟨_,compose_runs hu hv,?_⟩
    have hy := hl.length
    have h₁ := Nat.mul_le_mul_left (joins l) (show i+2 ≤ i+j+2 by omega)
    have h₂ := Nat.mul_le_mul_left (joins r) (show j+2 ≤ i+j+2 by omega)
    rw [joins,Nat.add_mul,Nat.add_mul,one_mul]
    omega

/-- Uniformity: one fixed tree (respectively one fixed machine) for all words. -/
def Program (f : Code → Code) (t : Poly) :=
  ∃ d, ∀ x, ∃ k, Eval d x (f x) k ∧ k ≤ t.eval x.length

def Computes (f : Code → Code) (t : Poly) :=
  ∃ a : Hardware, ∀ x, ∃ k, Runs a.machine x (f x) k ∧ k ≤ t.eval x.length

variable {f g : Code → Code} {t u l : Poly}

theorem single_leaf (h : Computes f t) : Program f t := by
  obtain ⟨a,ha⟩ := h
  refine ⟨.leaf a,fun x => ?_⟩
  obtain ⟨k,hk,b⟩ := ha x
  exact ⟨k,.leaf hk,b⟩

theorem Program.seq (hf : Program f t) (hg : Program g u)
    (hl : ∀ x, (f x).length ≤ l.eval x.length) :
    Program (g ∘ f) (seqCost t u l) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨.seq a b,fun x => ?_⟩
  obtain ⟨i,hi,bi⟩ := ha x
  obtain ⟨j,hj,bj⟩ := hb (f x)
  exact ⟨i+j,.seq hi hj,seq_bound (hl x) bi bj⟩

theorem Program.length (hf : Program f t) (x : Code) : (f x).length ≤ t.eval x.length := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,hk,hb⟩ := h x
  exact hk.length.trans hb

def physicalTime (d : Pipeline) (t : Poly) :=
  t.add ((Poly.const (joins d)).mul (t.add (.const 2)))

theorem pipeline_sound (h : Program f t) : ∃ u, Computes f u := by
  obtain ⟨d,hd⟩ := h
  refine ⟨physicalTime d t,compile d,fun x => ?_⟩
  obtain ⟨k,hk,bk⟩ := hd x
  obtain ⟨j,hj,bj⟩ := flatten hk
  exact ⟨j,hj,bj.trans (Nat.add_le_add bk
    (Nat.mul_le_mul_left (joins d) (Nat.add_le_add_right bk 2)))⟩

theorem map_iff_polytime : (∃ t, Program f t) ↔ ∃ t, Computes f t := by
  constructor
  · rintro ⟨t,h⟩; exact pipeline_sound h
  · rintro ⟨t,h⟩; exact ⟨t,single_leaf h⟩


/-- Bounded interpreter. A halt at the deadline is observable, but another
transition is not permitted. The result records elapsed time as well as memory. -/
def run (m : Machine Q W) : ℕ → Q → Memory W → Option (ℕ × Memory W)
  | 0, q, s => match m.delta q (read s) with
    | none => some (0,s)
    | some _ => none
  | fuel+1, q, s => match m.delta q (read s) with
    | none => some (0,s)
    | some (r,c) => (run m fuel r (act s c)).map fun (k,t) => (k+1,t)

theorem Steps.run_eq {q s k r v} (h : Steps m q s k r v)
    (stop : m.delta r (read v) = none) {fuel : ℕ} (b : k ≤ fuel) :
    run m fuel q s = some (k,v) := by
  induction h generalizing fuel with
  | refl => cases fuel <;> simp [run,stop]
  | step he _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simp [run,he,ih stop (Nat.le_of_succ_le_succ b)]

theorem Runs.unique {x y z i j} (a : Runs m x y i) (b : Runs m x z j) :
    i = j ∧ y = z := by
  obtain ⟨_,s,hs,es,ys⟩ := a
  obtain ⟨_,v,hv,ev,zv⟩ := b
  have eq := (hs.run_eq es (Nat.le_max_left i j)).symm.trans
    (hv.run_eq ev (Nat.le_max_right i j))
  obtain ⟨e,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨e,?_⟩
  have he := congrArg (fun t : Tape => (t.l.filterMap id).reverse) (ys.symm.trans zv)
  simpa [output,List.filterMap_map,Function.comp_def] using he

theorem run_complete {fuel : ℕ} {q : Q} {s v : Memory W} {k : ℕ}
    (h : run m fuel q s = some (k,v)) :
    k ≤ fuel ∧ ∃ r, Steps m q s k r v ∧ m.delta r (read v) = none := by
  induction fuel generalizing q s k with
  | zero =>
    rw [run] at h
    split at h
    · rename_i he
      cases h
      exact ⟨le_rfl,q,.refl _ _,he⟩
    · contradiction
  | succ f ih =>
    rw [run] at h
    split at h
    · rename_i he
      cases h
      exact ⟨Nat.zero_le _,q,.refl _ _,he⟩
    · rename_i r c he
      cases hx : run m f r (act s c) with
      | none => simp [hx] at h
      | some pair =>
        obtain ⟨j,t⟩ := pair
        rw [hx] at h
        cases h
        obtain ⟨bj,w,hw,ew⟩ := ih hx
        exact ⟨Nat.succ_le_succ bj,w,.step he hw,ew⟩

theorem run_iff {fuel k : ℕ} {x y : Code} :
    (∃ s, run m fuel m.init (start W x) = some (k,s) ∧ s.dst = output y) ↔
      Runs m x y k ∧ k ≤ fuel := by
  constructor
  · rintro ⟨s,h,hy⟩
    obtain ⟨b,q,a,e⟩ := run_complete h
    exact ⟨⟨q,s,a,e,hy⟩,b⟩
  · rintro ⟨⟨q,s,a,e,hy⟩,b⟩
    exact ⟨s,a.run_eq e b,hy⟩

end TemporalFiber.StandardMachine
