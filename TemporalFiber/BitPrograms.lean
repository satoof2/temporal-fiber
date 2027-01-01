module
public import TemporalFiber.StandardMachine
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
namespace TemporalFiber.BitPrograms
open StandardMachine ComplexityClasses

def pair (x w : Code) := List.replicate x.length true ++ false :: (x ++ w)

def unpack : Code → Option (Code × Code)
  | [] => none
  | false :: xs => some ([],xs)
  | true :: xs => (unpack xs).bind fun p => match p.2 with
    | [] => none
    | b::bs => some (p.1 ++ [b],bs)

theorem unpack_aux (x w : Code) (n : ℕ) (h : n ≤ x.length) :
    unpack (List.replicate n true ++ false :: (x ++ w)) =
      some (x.take n,x.drop n ++ w) := by
  induction n with
  | zero => simp [unpack]
  | succ n ih =>
    have hn : n < x.length := h
    rw [List.replicate_succ, List.cons_append, unpack, ih (by omega),
      List.drop_eq_getElem_cons hn, List.take_succ_eq_append_getElem hn]
    rfl

@[simp] theorem pair_roundtrip (x w : Code) : unpack (pair x w) = some (x,w) := by
  simpa [pair] using unpack_aux x w x.length le_rfl

theorem pair_length (x w : Code) :
    (pair x w).length = 2*x.length + 1 + w.length := by simp [pair]; omega

/-- none leaves a stack alone, some none pops, some (some b) pushes b. -/
abbrev Action := Option Symbol
def pop : Action := some none
def put (b : Bool) : Action := some (some b)
def applyOp (x : Code) : Action → Code
  | none => x
  | some none => x.tail
  | some (some b) => b :: x

variable {W Q : Type}
abbrev Store (W : Type) := Option W → Code
abbrev Ops (W : Type) := Option W → Action
def tops (s : Store W) (i : Option W) := (s i).head?
def change (s : Store W) (a : Ops W) : Store W := fun i => applyOp (s i) (a i)
def load (W : Type) (x : Code) : Store W := fun i => match i with
  | none => x
  | some _ => []

structure Controller (Q W : Type) where
  init : Q
  next : Q → (Option W → Symbol) → Option (Q × Ops W)

inductive Exec (m : Controller Q W) : Q → Store W → ℕ → Q → Store W → Prop
  | refl (q s) : Exec m q s 0 q s
  | step {q s q' a k r t} (h : m.next q (tops s) = some (q',a))
      (tail : Exec m q' (change s a) k r t) : Exec m q s (k+1) r t

variable {m : Controller Q W}

theorem Exec.append {q s k r t l v u} (a : Exec m q s k r t)
    (b : Exec m r t l v u) : Exec m q s (k+l) v u := by
  induction a with
  | refl => simpa using b
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih b)

def Accepts (m : Controller Q W) (x y : Code) (k : ℕ) :=
  ∃ q s, Exec m m.init (load W x) k q s ∧ m.next q (tops s) = none ∧ s none = y

/-- Top under the head, remaining bits to its right, blanks to the left. -/
def tape (x : Code) : Tape := ⟨[],x.head?,x.tail.map some⟩

def move (b : Symbol) : Action → Cmd
  | none => none
  | some none => some (none,.right)
  | some (some _) => some (b,.left)

def write : Action → Cmd
  | some (some b) => some (some b,.stay)
  | _ => none

theorem simulate_cell (x : Code) (a : Action) :
    ((tape x).act (move x.head? a)).act (write a) = tape (applyOp x a) := by
  rcases a with _|(_|b) <;> rcases x with _|⟨v,_|⟨w,xs⟩⟩ <;> rfl

def bank (s : Store W) (y : Code) : Memory W :=
  ⟨tape (s none),output y,fun i => tape (s (some i))⟩
def view (b : Bank W Symbol) : Option W → Symbol
  | none => b.src
  | some i => b.aux i
def cmd (f : Option W → Cmd) : Bank W Cmd := ⟨f none,none,fun i => f (some i)⟩

theorem view_bank (s : Store W) (y : Code) : view (read (bank s y)) = tops s := by
  funext i; cases i <;> rfl

theorem simulate_bank (s : Store W) (a : Ops W) :
    act (act (bank s []) (cmd fun i => move (tops s i) (a i))) (cmd fun i => write (a i)) =
      bank (change s a) [] := by
  unfold act bank cmd tops change
  simp only [simulate_cell]
  rfl

abbrev Control (Q W : Type) := Option (Option Q ⊕ (Q × Ops W))

def machine (m : Controller Q W) : Machine (Control Q W) W where
  init := none
  delta q b := match q with
    | none => some (some (.inl (some m.init)),⟨some (none,.right),none,fun _ => none⟩)
    | some (.inl (some r)) => match m.next r (view b) with
      | none => some (some (.inl none),idle W)
      | some (t,a) => some (some (.inr (t,a)),cmd fun i => move (view b i) (a i))
    | some (.inr (r,a)) => some (some (.inl (some r)),cmd fun i => write (a i))
    | some (.inl none) => match b.src with
      | none => none
      | some v => some (some (.inl none),⟨some (none,.right),some (some v,.right),fun _ => none⟩)


def active (W : Type) (q : Q) : Control Q W := some (.inl (some q))
def emit (Q W : Type) : Control Q W := some (.inl none)

theorem simulate {q s r t k} (h : Exec m q s k r t) :
    Steps (machine m) (active W q) (bank s []) (2*k) (active W r) (bank t []) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' a k r t he _ ih =>
    rw [Nat.mul_succ]
    refine .step (q' := some (.inr (q',a))) (c := cmd fun i => move (tops s i) (a i)) ?_ ?_
    · simp [machine,active,view_bank,he]
    · refine .step (q' := active W q') (c := cmd fun i => write (a i)) rfl ?_
      rw [simulate_bank]
      exact ih

def io (s : Store W) (x y : Code) : Memory W :=
  ⟨tape x,output y,fun i => tape (s (some i))⟩

theorem drain (m : Controller Q W) (s : Store W) (x y : Code) :
    Steps (machine m) (emit Q W) (io s x y) x.length (emit Q W) (io s [] (y ++ x)) := by
  induction x generalizing y with
  | nil => rw [List.append_nil]; exact .refl _ _
  | cons v x ih =>
    refine .step (q' := emit Q W)
      (c := ⟨some (none,.right),some (some v,.right),fun _ => none⟩) rfl ?_
    have e : (output y).act (some (some v,.right)) = output (y ++ [v]) := by
      simp [output,Tape.act,push]
    have ep : (tape (v::x)).act (some (none,.right)) = tape x := by cases x <;> rfl
    have ha : act (io s (v::x) y)
        ⟨some (none,.right),some (some v,.right),fun _ => none⟩ = io s x (y ++ [v]) := by
      unfold act io
      simp only [e,ep]
      rfl
    rw [ha]
    simpa only [List.append_assoc,List.singleton_append] using ih (y ++ [v])

theorem compile_runs {x y k} (h : Accepts m x y k) :
    Runs (machine m) x y (2*k + 2 + y.length) := by
  obtain ⟨q,s,hs,hq,rfl⟩ := h
  refine ⟨emit Q W,io s [] (s none),?_,rfl,rfl⟩
  apply Steps.append (l := (s none).length) _ (drain m s (s none) [])
  refine .step (q' := active W m.init)
    (c := ⟨some (none,.right),none,fun _ => none⟩) rfl ?_
  have e : act (start W x) ⟨some (none,.right),none,fun _ => none⟩ =
      bank (load W x) [] := by cases x <;> rfl
  rw [e]
  refine (simulate hs).append (.step (c := idle W) ?_ (.refl _ _))
  simp [machine,active,view_bank,hq,emit]


theorem op_length (x : Code) (a : Action) : (applyOp x a).length ≤ x.length+1 := by
  rcases a with _|(_|b) <;> simp [applyOp]; omega

theorem Exec.length {q s k r t} (h : Exec m q s k r t) (i : Option W) :
    (t i).length ≤ (s i).length + k := by
  induction h with
  | refl => simp
  | @step q s q' a k r t he _ ih =>
    have := op_length (s i) (a i)
    unfold change at ih
    omega

def Implements (m : Controller Q W) (f : Code → Code) (p : Poly) :=
  ∀ x, ∃ k, Accepts m x (f x) k ∧ k ≤ p.eval x.length

def runtime (p : Poly) := ((Poly.const 3).mul p).add (.add .size (.const 2))

theorem program [Fintype Q] [Fintype W] {f : Code → Code} {p : Poly}
    (h : Implements m f p) : Program f (runtime p) := by
  classical
  apply single_leaf
  refine ⟨⟨Control Q W,W,inferInstance,inferInstance,machine m⟩,fun x => ?_⟩
  obtain ⟨k,hk,b⟩ := h x
  refine ⟨_,compile_runs hk,?_⟩
  obtain ⟨q,s,hs,_,hy⟩ := hk
  have hl := hs.length none
  rw [hy] at hl
  change (f x).length ≤ x.length + k at hl
  change 2*k + 2 + (f x).length ≤ 3*p.eval x.length + (x.length+2)
  omega


/-- A clean subroutine returns its scratch stacks empty, so the same physical
tapes can be used for the next round. -/
def Clean (m : Controller Q W) (f : Code → Code) (p : Poly) :=
  ∀ x, ∃ k q, Exec m m.init (load W x) k q (load W (f x)) ∧
    m.next q (tops (load W (f x))) = none ∧ k ≤ p.eval x.length

def frame {α : Type} (s : Option W → α) (counter : α) : Option (Option W) → α
  | none => s none
  | some none => counter
  | some (some i) => s (some i)

def body {α : Type} (s : Option (Option W) → α) : Option W → α
  | none => s none
  | some i => s (some (some i))

theorem frame_change (s : Store W) (a : Ops W) (z : Code) (b : Action) :
    change (frame s z) (frame a b) = frame (change s a) (applyOp z b) := by
  funext i
  rcases i with _|(_|i) <;> rfl

theorem frame_read (s : Store W) (z : Code) : body (tops (frame s z)) = tops s := by
  funext i; cases i <;> rfl

def mainOp (W : Type) (a : Action) : Ops W
  | none => a
  | some _ => none

/-- None loads the unary clock. Some none tests it. Some (some q)
runs one iteration on the main and work stacks, leaving the clock alone. -/
def loop (m : Controller Q W) : Controller (Option (Option Q)) (Option W) where
  init := none
  next q s := match q with
    | none => match s none with
      | some true => some (none,frame (mainOp W pop) (put true))
      | _ => some (some none,frame (mainOp W pop) none)
    | some none => match s (some none) with
      | none => none
      | some _ => some (some (some m.init),frame (mainOp W none) pop)
    | some (some q) => match m.next q (body s) with
      | none => some (some none,frame (mainOp W none) none)
      | some (r,a) => some (some (some r),frame a none)

theorem loop_body {q s k r t} (h : Exec m q s k r t) (z : Code) :
    Exec (loop m) (some (some q)) (frame s z) k (some (some r)) (frame t z) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' a k r t he _ ih =>
    refine .step (q' := some (some q')) (a := frame a none) ?_ ?_
    · simp [loop,frame_read,he]
    · rw [frame_change]; exact ih

def clock (k : ℕ) := List.replicate k true
def timed (k : ℕ) (x : Code) := clock k ++ false :: x

theorem idle_store (s : Store W) : change s (mainOp W none) = s := by
  funext i; cases i <;> rfl

theorem load_pop (W : Type) (b : Bool) (x : Code) :
    change (load W (b::x)) (mainOp W pop) = load W x := by
  funext i; cases i <;> rfl


theorem load_time (m : Controller Q W) (n k : ℕ) (x : Code) :
    Exec (loop m) none (frame (load W (timed n x)) (clock k)) (n+1)
      (some none) (frame (load W x) (clock (n+k))) := by
  induction n generalizing k with
  | zero =>
    refine .step (q' := some none) (a := frame (mainOp W pop) none) rfl ?_
    rw [frame_change, Nat.zero_add]
    change Exec _ _ (frame (change (load W (false::x)) _) _) _ _ _
    rw [load_pop]
    exact .refl _ _
  | succ n ih =>
    have he : timed (n+1) x = true :: timed n x := by simp [timed,clock,List.replicate_succ]
    rw [he]
    refine .step (q' := none) (a := frame (mainOp W pop) (put true)) rfl ?_
    rw [frame_change,load_pop,show n+1+k = n+(k+1) by omega]
    exact ih (k+1)

theorem rounds {f : Code → Code} {p : Poly} (h : Clean m f p) (n : ℕ)
    (x : Code) (L : ℕ) (hl : ∀ i < n, (f^[i] x).length ≤ L) :
    ∃ k, Exec (loop m) (some none) (frame (load W x) (clock n)) k (some none)
      (frame (load W (f^[n] x)) []) ∧ k ≤ n * (p.eval L + 2) := by
  induction n generalizing x with
  | zero => exact ⟨0,.refl _ _,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨l,q,hs,hq,hb⟩ := h x
    obtain ⟨k,hk,ht⟩ := ih (f x) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using hl (i+1) (by omega))
    rw [Function.iterate_succ_apply]
    refine ⟨l+(k+1)+1,.step (q' := some (some m.init))
      (a := frame (mainOp W none) pop) rfl ?_,?_⟩
    · rw [frame_change,idle_store]
      refine (loop_body hs (clock n)).append (.step (q' := some none)
        (a := frame (mainOp W none) none) ?_ ?_)
      · simp [loop,frame_read,hq]
      · rw [frame_change,idle_store]; exact hk
    · have hx : x.length ≤ L := hl 0 (by omega)
      have := p.mono hx
      rw [Nat.succ_mul]
      omega


/-- Malformed input without a delimiter runs the clock on the empty payload. -/
def splitTime : Code → ℕ × Code
  | [] => (0,[])
  | false::x => (0,x)
  | true::x => ((splitTime x).1+1,(splitTime x).2)

@[simp] theorem split_timed (k : ℕ) (x : Code) : splitTime (timed k x) = (k,x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : timed (k+1) x = true::timed k x := by simp [timed,clock,List.replicate_succ]
    rw [he,splitTime,ih]

theorem split_bound (s : Code) : (splitTime s).1 + (splitTime s).2.length ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons b s ih => cases b <;> simp [splitTime]; omega

theorem load_all (m : Controller Q W) (s : Code) (k : ℕ) :
    Exec (loop m) none (frame (load W s) (clock k)) ((splitTime s).1+1)
      (some none) (frame (load W (splitTime s).2) (clock ((splitTime s).1+k))) := by
  induction s generalizing k with
  | nil =>
    refine .step (q' := some none) (a := frame (mainOp W pop) none) rfl ?_
    have he : change (load W []) (mainOp W pop) = load W [] := by
      funext i; cases i <;> rfl
    rw [frame_change,he]
    simp only [splitTime,Nat.zero_add]
    exact .refl _ _
  | cons b s ih =>
    cases b with
    | false => exact load_time m 0 k s
    | true =>
      refine .step (q' := none) (a := frame (mainOp W pop) (put true)) rfl ?_
      rw [frame_change,load_pop]
      simp only [splitTime]
      rw [show (splitTime s).1+1+k = (splitTime s).1+(k+1) by omega]
      exact ih (k+1)

def boundedFold (f : Code → Code) (s : Code) := f^[(splitTime s).1] (splitTime s).2

def loopCost (p L : Poly) :=
  (Poly.size.add (.const 1)).add (.mul .size ((p.comp L).add (.const 2)))

theorem boundedFold_clean {f : Code → Code} {p L : Poly} (h : Clean m f p)
    (hl : ∀ s : Code, ∀ i < (splitTime s).1, (f^[i] (splitTime s).2).length ≤ L.eval s.length) :
    Clean (loop m) (boundedFold f) (loopCost p L) := by
  intro s
  obtain ⟨k,hk,hb⟩ := rounds h _ _ _ (hl s)
  have he (x : Code) : load (Option W) x = frame (load W x) [] := by
    funext i; rcases i with _|(_|i) <;> rfl
  refine ⟨(splitTime s).1+1+k,some none,?_,rfl,?_⟩
  · rw [he,he (boundedFold f s)]
    exact (load_all m s 0).append hk
  · have hle : (splitTime s).1 ≤ s.length := (Nat.le_add_right _ _).trans (split_bound s)
    exact Nat.add_le_add (Nat.add_le_add_right hle 1) (hb.trans (Nat.mul_le_mul_right _ hle))

theorem Clean.implements {f : Code → Code} {p : Poly} (h : Clean m f p) :
    Implements m f p := by
  intro s
  obtain ⟨k,q,he,hq,hb⟩ := h s
  exact ⟨k,⟨q,_,he,hq,rfl⟩,hb⟩

theorem boundedFold_poly [Fintype Q] [Fintype W] {f : Code → Code} {p L : Poly}
    (h : Clean m f p)
    (hl : ∀ s : Code, ∀ i < (splitTime s).1, (f^[i] (splitTime s).2).length ≤ L.eval s.length) :
    Program (boundedFold f) (runtime (loopCost p L)) :=
  program (boundedFold_clean h hl).implements


theorem fold_timed (f : Code → Code) (k : ℕ) (x : Code) :
    boundedFold f (timed k x) = f^[k] x := by simp [boundedFold]

/-- A preliminary program supplies the clock. Its length bound charges
both the unary counter and the initial payload. -/
theorem fold_program [Fintype Q] [Fintype W] {f x : Code → Code} {n : Code → ℕ}
    {p L t : Poly} (h : Clean m f p)
    (hl : ∀ s : Code, ∀ i < (splitTime s).1, (f^[i] (splitTime s).2).length ≤ L.eval s.length)
    (prep : Program (fun s => timed (n s) (x s)) t) :
    Program (fun s => f^[n s] (x s)) (seqCost t (runtime (loopCost p L)) t) := by
  have he := prep.seq (boundedFold_poly h hl) prep.length
  simpa only [Function.comp_def,fold_timed] using he


/-- Removing one leading bit, also total on the empty word. -/
def remove : Controller Bool Empty where
  init := false
  next q _ := if q then none else some (true,mainOp Empty pop)

theorem remove_clean : Clean remove List.tail (.const 1) := by
  intro x
  refine ⟨1,true,.step (q' := true) (a := mainOp Empty pop) rfl ?_,rfl,le_rfl⟩
  have he : change (load Empty x) (mainOp Empty pop) = load Empty x.tail := by
    funext i; cases i <;> rfl
  rw [he]
  exact .refl _ _

theorem tails (x : Code) (k : ℕ) : List.tail^[k] x = x.drop k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih]
    cases x <;> simp

def skip (x : Code) := (splitTime x).2.drop (splitTime x).1

theorem skip_poly : Program skip (runtime (loopCost (.const 1) .size)) := by
  have he : skip = boundedFold List.tail := by funext x; simp [skip,boundedFold,tails]
  rw [he]
  apply boundedFold_poly remove_clean
  intro s i _
  rw [tails,List.length_drop]
  change _ ≤ s.length
  have := split_bound s
  omega

theorem snd_pair (x w : Code) : skip (pair x w) = w := by
  change skip (timed x.length (x ++ w)) = w
  simp [skip]

/-- Save the first bit in the finite state, erase the rest, and restore
the saved bit. An out-of-range lookup is represented by the empty word. -/
def firstBit : Controller (Option (Option Bool)) Empty where
  init := none
  next q s := match q with
    | none => some (some (s none),mainOp Empty pop)
    | some none => none
    | some (some b) => match s none with
      | none => some (some none,mainOp Empty (put b))
      | some _ => some (q,mainOp Empty pop)

theorem save_bit (b : Bool) (xs : Code) :
    Exec firstBit (some (some b)) (load Empty xs) (xs.length+1)
      (some none) (load Empty [b]) := by
  induction xs with
  | nil =>
    refine .step (q' := some none) (a := mainOp Empty (put b)) rfl ?_
    have he : change (load Empty []) (mainOp Empty (put b)) = load Empty [b] := by
      funext i; cases i <;> rfl
    rw [he]
    exact .refl _ _
  | cons c xs ih =>
    refine .step (q' := some (some b)) (a := mainOp Empty pop) rfl ?_
    rw [load_pop]
    exact ih

theorem first_clean : Clean firstBit (List.take 1) (.add .size (.const 1)) := by
  intro x
  cases x with
  | nil =>
    refine ⟨1,some none,.step (q' := some none) (a := mainOp Empty pop) rfl ?_,rfl,le_rfl⟩
    have he : change (load Empty []) (mainOp Empty pop) = load Empty [] := by
      funext i; cases i <;> rfl
    rw [he]
    exact .refl _ _
  | cons b xs =>
    refine ⟨xs.length+1+1,some none,.step (q' := some (some b))
      (a := mainOp Empty pop) rfl ?_,rfl,le_rfl⟩
    rw [load_pop]
    exact save_bit b xs

def lookup (s : Code) := (skip s).take 1

theorem lookup_poly : ∃ t, Program lookup t :=
  ⟨_,skip_poly.seq (program first_clean.implements) skip_poly.length⟩

theorem lookup_timed (n : ℕ) (x : Code) :
    lookup (timed n x) = x[n]?.toList := by
  simp only [lookup,skip,split_timed]
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih => cases x with
    | nil => simp
    | cons b xs => exact ih xs



/-- A left-to-right finite-state scan. Each step emits zero or one bit,
and the last state may contribute a final carry. -/
structure Scanner (Q : Type) where
  init : Q
  tick : Q → Bool → Q × Symbol
  finish : Q → Symbol

def scanBits (a : Scanner Q) (q : Q) : Code → Code
  | [] => (a.finish q).toList
  | b::x => (a.tick q b).2.toList ++ scanBits a (a.tick q b).1 x

def two {α : Type} (x y : α) : Option Unit → α
  | none => x
  | some _ => y

def emitOp : Symbol → Action
  | none => none
  | some b => put b

def scanner (a : Scanner Q) : Controller (Option (Option Q)) Unit where
  init := some (some a.init)
  next st s := match st with
    | none => none
    | some none => match s (some ()) with
      | some b => some (some none,two (put b) pop)
      | none => some (none,two none none)
    | some (some q) => match s none with
      | none => some (some none,two none (emitOp (a.finish q)))
      | some b => some (some (some (a.tick q b).1),two pop (emitOp (a.tick q b).2))

theorem two_change (x y : Code) (a b : Action) :
    change (two x y) (two a b) = two (applyOp x a) (applyOp y b) := by
  funext i; cases i <;> rfl

theorem emit_eq (x : Code) (b : Symbol) :
    applyOp x (emitOp b) = b.toList ++ x := by cases b <;> rfl

theorem scan_push (a : Scanner Q) (x y : Code) (q : Q) :
    Exec (scanner a) (some (some q)) (two x y) (x.length+1) (some none)
      (two [] ((scanBits a q x).reverse ++ y)) := by
  induction x generalizing q y with
  | nil =>
    refine .step (q' := some none) (a := two none (emitOp (a.finish q))) rfl ?_
    rw [two_change,emit_eq,scanBits]
    cases a.finish q <;> exact .refl _ _
  | cons b xs ih =>
    refine .step (q' := some (some (a.tick q b).1))
      (a := two pop (emitOp (a.tick q b).2)) rfl ?_
    rw [two_change,emit_eq,scanBits,List.reverse_append,List.append_assoc]
    have hr : (a.tick q b).2.toList.reverse = (a.tick q b).2.toList := by
      cases (a.tick q b).2 <;> rfl
    rw [hr]
    exact ih _ _

theorem scan_pop (a : Scanner Q) (x y : Code) :
    Exec (scanner a) (some none) (two x y) (y.length+1) none (two (y.reverse ++ x) []) := by
  induction y generalizing x with
  | nil =>
    refine .step (q' := none) (a := two none none) rfl ?_
    rw [two_change]
    exact .refl _ _
  | cons b ys ih =>
    refine .step (q' := some none) (a := two (put b) pop) rfl ?_
    rw [two_change,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::x)

theorem scan_length (a : Scanner Q) (q : Q) (x : Code) :
    (scanBits a q x).length ≤ x.length + 1 := by
  induction x generalizing q with
  | nil => rw [scanBits]; cases a.finish q <;> simp
  | cons b xs ih =>
    have := ih (a.tick q b).1
    rw [scanBits,List.length_append,List.length_cons]
    cases (a.tick q b).2 <;> simp <;> omega

def scanTime := (Poly.size.add Poly.size).add (.const 3)

theorem scan_clean (a : Scanner Q) : Clean (scanner a) (scanBits a a.init) scanTime := by
  intro x
  have he (x : Code) : load Unit x = two x [] := by funext i; cases i <;> rfl
  let y := scanBits a a.init x
  refine ⟨x.length+1+(y.length+1),none,?_,rfl,?_⟩
  · rw [he,he]
    have hh := (scan_push a x [] a.init).append (scan_pop a [] (y.reverse ++ []))
    simpa [y,scanner] using hh
  · have : y.length ≤ x.length + 1 := scan_length a a.init x
    change _ ≤ x.length+x.length+3
    omega

theorem scan_poly [Fintype Q] (a : Scanner Q) :
    Program (scanBits a a.init) (runtime scanTime) := program (scan_clean a).implements


/-- Least significant bit first. Leading zeroes at the high end are permitted. -/
def value : Code → ℕ
  | [] => 0
  | b::bs => b.toNat + 2 * value bs

def carry : Scanner Bool where
  init := true
  tick c b := (c && b,some (xor c b))
  finish c := if c then some true else none

theorem carry_value (x : Code) (c : Bool) :
    value (scanBits carry c x) = value x + c.toNat := by
  induction x generalizing c with
  | nil => cases c <;> rfl
  | cons b xs ih =>
    change (xor c b).toNat + 2 * value (scanBits carry (c && b) xs) =
      b.toNat + 2 * value xs + c.toNat
    rw [ih]
    cases b <;> cases c <;> simp <;> omega

def increment := scanBits carry true

theorem increment_spec (x : Code) : value (increment x) = value x + 1 :=
  carry_value x true

theorem increment_poly : Program increment (runtime scanTime) := scan_poly carry

theorem clock_poly : Program (boundedFold increment)
    (runtime (loopCost scanTime .size)) := by
  apply boundedFold_poly (scan_clean carry)
  intro s i hi
  have hb (k : ℕ) (x : Code) : (increment^[k] x).length ≤ x.length+k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (scan_length carry true _).trans (Nat.add_le_add_right ih 1)
  have h := hb i (splitTime s).2
  have := split_bound s
  change (increment^[i] (splitTime s).2).length ≤ s.length
  omega

theorem clock_value (n : ℕ) (x : Code) :
    value (boundedFold increment (timed n x)) = value x + n := by
  rw [fold_timed]
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', increment_spec, ih]; omega


/-- Equal-width little-endian operands in alternating cells. Width is
explicit. A shorter operand is zero-extended on the high side. -/
abbrev Columns := List (Bool × Bool)
def interleave (xs : Columns) : Code := xs.flatMap fun p => [p.1,p.2]
def lhs (xs : Columns) := value (xs.map Prod.fst)
def rhs (xs : Columns) := value (xs.map Prod.snd)

theorem interleave_length (xs : Columns) : (interleave xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [interleave] at *; omega

def paired (seed : Q) (step : Q → Bool → Bool → Q × Symbol)
    (finish : Q → Symbol) : Scanner (Q × Option Bool) where
  init := (seed,none)
  tick state b := match state.2 with
    | none => ((state.1,some b),none)
    | some a => (( (step state.1 a b).1,none),(step state.1 a b).2)
  finish state := finish state.1

def addBit (c x y : Bool) : Bool × Symbol :=
  (decide (2 ≤ c.toNat+x.toNat+y.toNat),some (xor (xor x y) c))

def adder := paired false addBit (fun c => if c then some true else none)

theorem add_spec (xs : Columns) (c : Bool) :
    value (scanBits adder (c,none) (interleave xs)) = lhs xs + rhs xs + c.toNat := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    change (xor (xor x y) c).toNat +
      2 * value (scanBits adder ((addBit c x y).1,none) (interleave xs)) =
      x.toNat + 2 * lhs xs + (y.toNat + 2 * rhs xs) + c.toNat
    rw [ih]
    cases x <;> cases y <;> cases c <;> simp [addBit] <;> omega

def borrow (c x y : Bool) : Bool := decide (x.toNat < y.toNat+c.toNat)
def subtractor := paired false
  (fun c x y => (borrow c x y,some (xor (xor x y) c))) (fun _ => none)
def less := paired false (fun c x y => (borrow c x y,none)) some
def equalBits := paired true (fun c x y => (c && (x == y),none)) some

theorem less_spec (xs : Columns) (c : Bool) :
    scanBits less (c,none) (interleave xs) = [decide (lhs xs < rhs xs + c.toNat)] := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    change scanBits less (borrow c x y,none) (interleave xs) =
      [decide (x.toNat+2*lhs xs < y.toNat+2*rhs xs+c.toNat)]
    rw [ih]
    cases x <;> cases y <;> cases c <;> simp [borrow] <;> omega

theorem eq_spec (xs : Columns) (c : Bool) :
    scanBits equalBits (c,none) (interleave xs) = [c && decide (lhs xs = rhs xs)] := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    change scanBits equalBits (c && (x == y),none) (interleave xs) =
      [c && decide (x.toNat+2*lhs xs = y.toNat+2*rhs xs)]
    rw [ih]
    cases x <;> cases y <;> cases c <;> simp <;> omega

theorem sub_spec (xs : Columns) (c : Bool) :
    value (scanBits subtractor (c,none) (interleave xs)) + rhs xs + c.toNat =
      lhs xs + (if lhs xs < rhs xs+c.toNat then 2^xs.length else 0) := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    change (xor (xor x y) c).toNat +
      2 * value (scanBits subtractor (borrow c x y,none) (interleave xs)) +
      (y.toNat + 2 * rhs xs) + c.toNat =
      x.toNat + 2 * lhs xs +
        (if x.toNat + 2 * lhs xs < y.toNat + 2 * rhs xs + c.toNat then 2^(xs.length+1) else 0)
    have h := ih (borrow c x y)
    rw [pow_succ]
    cases x <;> cases y <;> cases c <;> simp [borrow] at h ⊢ <;> split_ifs at * <;> omega


theorem subtract_no_borrow (xs : Columns) (h : rhs xs ≤ lhs xs) :
    value (scanBits subtractor subtractor.init (interleave xs)) = lhs xs - rhs xs := by
  have he := sub_spec xs false
  simp only [Bool.toNat_false,Nat.add_zero,ite_eq_right (not_lt.mpr h)] at he
  change value (scanBits subtractor (false,none) (interleave xs)) = _
  omega

theorem add_poly : Program (scanBits adder adder.init) (runtime scanTime) := scan_poly adder
theorem sub_poly : Program (scanBits subtractor subtractor.init) (runtime scanTime) :=
  scan_poly subtractor
theorem less_poly : Program (scanBits less less.init) (runtime scanTime) := scan_poly less
theorem eq_poly : Program (scanBits equalBits equalBits.init) (runtime scanTime) :=
  scan_poly equalBits


section Compose
variable {R : Type} (m₁ : Controller Q W) (m₂ : Controller R W)

def thenDo : Controller (Q ⊕ R) W where
  init := .inl m₁.init
  next q s := match q with
    | .inl a => match m₁.next a s with
      | none => some (.inr m₂.init,mainOp W none)
      | some (b,ops) => some (.inl b,ops)
    | .inr a => (m₂.next a s).map fun (b,ops) => (.inr b,ops)

theorem before {q s k r t} (h : Exec m₁ q s k r t) :
    Exec (thenDo m₁ m₂) (.inl q) s k (.inl r) t := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' a k r t he _ ih =>
    exact .step (a := a) (by simp [thenDo,he]) ih

theorem after {q s k r t} (h : Exec m₂ q s k r t) :
    Exec (thenDo m₁ m₂) (.inr q) s k (.inr r) t := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' a k r t he _ ih =>
    exact .step (a := a) (by simp [thenDo,he]) ih

def seqTime (p q : Poly) := p.add ((q.comp (.add .size p)).add (.const 1))

theorem clean_seq {f g : Code → Code} {p q : Poly}
    (hf : Clean m₁ f p) (hg : Clean m₂ g q) :
    Clean (thenDo m₁ m₂) (g ∘ f) (seqTime p q) := by
  intro x
  obtain ⟨i,a,ha,ea,ba⟩ := hf x
  obtain ⟨j,b,hb,eb,bb⟩ := hg (f x)
  refine ⟨i+(j+1),.inr b,?_,?_,?_⟩
  · refine (before m₁ m₂ ha).append (.step (a := mainOp W none) (q' := .inr m₂.init) ?_ ?_)
    · simp [thenDo,ea]
    · rw [idle_store]; exact after m₁ m₂ hb
  · simp [thenDo,Function.comp,eb]
  · have hl : (f x).length ≤ x.length+i := ha.length none
    exact Nat.add_le_add ba (Nat.add_le_add_right (bb.trans
      (q.mono (hl.trans (Nat.add_le_add_left ba x.length)))) 1)
end Compose

/-- Save one final-state bit while restoring the input. -/
def annotate (step : Q → Bool → Q) (q : Q) (flag : Q → Bool) :
    Controller (Option (Q ⊕ Bool)) Unit where
  init := some (.inl q)
  next state s := match state with
    | none => none
    | some (.inl a) => match s none with
      | some b => some (some (.inl (step a b)),two pop (put b))
      | none => some (some (.inr (flag a)),two none none)
    | some (.inr b) => match s (some ()) with
      | some v => some (state,two (put v) pop)
      | none => some (none,two (put b) none)

variable (step : Q → Bool → Q) (seed : Q) (flag : Q → Bool)

theorem annotate_push (q : Q) (x y : Code) :
    Exec (annotate step seed flag) (some (.inl q)) (two x y) (x.length+1)
      (some (.inr (flag (x.foldl step q)))) (two [] (x.reverse ++ y)) := by
  induction x generalizing q y with
  | nil =>
    refine .step (q' := some (.inr (flag q))) (a := two none none) rfl ?_
    rw [two_change]; exact .refl _ _
  | cons b xs ih =>
    refine .step (q' := some (.inl (step q b))) (a := two pop (put b)) rfl ?_
    rw [two_change,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _ _

theorem annotate_pop (b : Bool) (x y : Code) :
    Exec (annotate step seed flag) (some (.inr b)) (two x y) (y.length+1)
      none (two (b::(y.reverse ++ x)) []) := by
  induction y generalizing x with
  | nil =>
    refine .step (q' := none) (a := two (put b) none) rfl ?_
    rw [two_change]; exact .refl _ _
  | cons v ys ih =>
    refine .step (q' := some (.inr b)) (a := two (put v) pop) rfl ?_
    rw [two_change,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (v::x)

theorem annotate_clean :
    Clean (annotate step seed flag) (fun x => flag (x.foldl step seed)::x) scanTime := by
  intro x
  have he (x : Code) : load Unit x = two x [] := by funext i; cases i <;> rfl
  refine ⟨x.length+1+(x.length+1),none,?_,rfl,?_⟩
  · rw [he,he]
    have h := (annotate_push step seed flag seed x []).append
      (annotate_pop step seed flag _ [] (x.reverse ++ []))
    simpa [annotate] using h
  · change _ ≤ x.length+x.length+3
    omega


section LongArithmetic

/-- Register columns, low bit first, hold the fixed operand, quotient, and
accumulator. Input digits are instead consumed most significant first. -/
abbrev Regs := List (Bool × Bool × Bool)
def divisor (r : Regs) := value (r.map Prod.fst)
def quotient (r : Regs) := value (r.map fun z => z.2.1)
def accum (r : Regs) := value (r.map fun z => z.2.2)
def cells (r : Regs) : Code := r.flatMap fun z => [z.1,z.2.1,z.2.2]
def tokens : Code → Code
  | [] => [false]
  | b::bs => true::b::tokens bs

def packet (x : Code) (r : Regs) := tokens x ++ cells r

inductive TestState where
  | first | digit | skip (b : Bool) | pass (b : Bool)
  | d (prev borrowIn : Bool)
  | q (borrowOut : Bool)
  | r (borrowOut : Bool)
  deriving Fintype

def testTick : TestState → Bool → TestState
  | .first, _ => .digit
  | .digit, b => .skip b
  | .skip b, true => .pass b
  | .skip b, false => .d b false
  | .pass b, _ => .skip b
  | .d p c, d => .q (borrow c p d)
  | .q c, _ => .r c
  | .r c, r => .d r c

def testFlag : TestState → Bool
  | .d p c => !borrow c p false
  | _ => false

theorem test_cells (rs : Regs) (p c : Bool) :
    testFlag ((cells rs).foldl testTick (.d p c)) =
      decide (divisor rs + c.toNat ≤ 2*accum rs + p.toNat) := by
  induction rs generalizing p c with
  | nil => cases p <;> cases c <;> rfl
  | cons v vs ih =>
    obtain ⟨d,q,r⟩ := v
    change testFlag ((cells vs).foldl testTick (.d r (borrow c p d))) =
      decide (d.toNat + 2*divisor vs + c.toNat ≤ 2*(r.toNat + 2*accum vs) + p.toNat)
    rw [ih]
    cases d <;> cases p <;> cases c <;> simp [borrow] <;> omega

theorem test_packet (x : Code) (rs : Regs) (b : Bool) :
    testFlag ((packet (b::x) rs).foldl testTick .first) =
      decide (divisor rs ≤ 2*accum rs + b.toNat) := by
  change testFlag ((packet x rs).foldl testTick (.skip b)) = _
  induction x with
  | nil => exact test_cells rs b false
  | cons _ _ ih => exact ih

def carryOut (div c p t : Bool) :=
  if div then borrow c p t else (addBit c p t).1

def updateRegs (div use : Bool) : Regs → Bool → Bool → Bool → Regs
  | [], _, _, _ => []
  | (d,q,r)::rs, p, z, c =>
    (d,z,xor (xor p (use && d)) c) ::
      updateRegs div use rs r q (carryOut div c p (use && d))

inductive WriteState where
  | pre | first (g : Bool) | digit (g : Bool)
  | skip (g b : Bool) | pass (g b : Bool)
  | d (use p z c : Bool)
  | q (use p z c t : Bool)
  | r (use p z c t : Bool)
  deriving Fintype

def updateTick (div : Bool) : WriteState → Bool → WriteState × Symbol
  | .pre, g => (.first g,none)
  | .first g, _ => (.digit g,none)
  | .digit g, b => (.skip g b,none)
  | .skip g b, true => (.pass g b,some true)
  | .pass g b, x => (.skip g b,some x)
  | .skip g b, false => (.d (if div then g else b) (div && b) (div && g) false,some false)
  | .d u p z c, d => (.q u p z c (u && d),some d)
  | .q u p z c t, q => (.r u p q c t,some z)
  | .r u p z c t, r => (.d u r z (carryOut div c p t),some (xor (xor p t) c))

def writer (div : Bool) : Scanner WriteState := ⟨.pre,updateTick div,fun _ => none⟩

theorem write_cells (div use : Bool) (rs : Regs) (p z c : Bool) :
    scanBits (writer div) (.d use p z c) (cells rs) =
      cells (updateRegs div use rs p z c) := by
  induction rs generalizing p z c with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨d,q,r⟩ := v
    exact congrArg (fun xs => d :: z :: xor (xor p (use && d)) c :: xs)
      (ih r q (carryOut div c p (use && d)))

def nextRegs (div b g : Bool) (rs : Regs) :=
  updateRegs div (if div then g else b) rs (div && b) (div && g) false

theorem write_packet (div g b : Bool) (x : Code) (rs : Regs) :
    scanBits (writer div) .pre (g :: packet (b::x) rs) =
      packet x (nextRegs div b g rs) := by
  change scanBits (writer div) (.skip g b) (packet x rs) = _
  induction x with
  | nil =>
    exact congrArg (List.cons false) (write_cells div (if div then g else b) rs
      (div && b) (div && g) false)
  | cons a x ih => exact congrArg (fun xs => true :: a :: xs) ih

def digitStep (div : Bool) (x : Code) :=
  scanBits (writer div) .pre (testFlag (x.foldl testTick .first) :: x)

theorem digit_spec (div b : Bool) (x : Code) (rs : Regs) :
    digitStep div (packet (b::x) rs) =
      packet x (nextRegs div b (decide (divisor rs ≤ 2*accum rs+b.toNat)) rs) := by
  rw [digitStep,test_packet,write_packet]

theorem digit_poly (div : Bool) :
    Program (boundedFold (digitStep div)) (runtime (loopCost (seqTime scanTime scanTime)
      (.add .size (.mul (.const 2) .size)))) := by
  have h := clean_seq _ _ (annotate_clean testTick .first testFlag) (scan_clean (writer div))
  apply boundedFold_poly h
  intro s i hi
  have le (k : ℕ) (x : Code) : ((digitStep div)^[k] x).length ≤ x.length+2*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have e : (digitStep div ((digitStep div)^[k] x)).length ≤
          ((digitStep div)^[k] x).length + 1 + 1 := scan_length (writer div) .pre
            (testFlag (((digitStep div)^[k] x).foldl testTick .first) :: _)
      omega
  have hle := le i (splitTime s).2
  have := split_bound s
  change ((digitStep div)^[i] (splitTime s).2).length ≤ s.length+2*s.length
  omega


@[simp] theorem regs_len (div u : Bool) (rs : Regs) (p z c : Bool) :
    (updateRegs div u rs p z c).length = rs.length := by
  induction rs generalizing p z c with
  | nil => rfl
  | cons v vs ih => obtain ⟨d,q,r⟩ := v; simp [updateRegs,ih]

@[simp] theorem regs_fixed (div u : Bool) (rs : Regs) (p z c : Bool) :
    divisor (updateRegs div u rs p z c) = divisor rs := by
  induction rs generalizing p z c with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨d,q,r⟩ := v
    exact congrArg (fun n => d.toNat+2*n) (ih r q (carryOut div c p (u && d)))

theorem regs_shift (div u : Bool) (rs : Regs) (p z c : Bool)
    (h : 2*quotient rs + z.toNat < 2^rs.length) :
    quotient (updateRegs div u rs p z c) = 2*quotient rs + z.toNat := by
  induction rs generalizing p z c with
  | nil =>
    change 2*0 + z.toNat < 1 at h
    change 0 = 2*0 + z.toNat
    omega
  | cons v vs ih =>
    obtain ⟨d,q,r⟩ := v
    change 2*(q.toNat+2*quotient vs)+z.toNat < 2^(vs.length+1) at h
    rw [pow_succ] at h
    change z.toNat + 2 * quotient (updateRegs div u vs r q (carryOut div c p (u && d))) =
      2*(q.toNat+2*quotient vs)+z.toNat
    rw [ih _ _ _ (by omega)]
    omega

def gate (u : Bool) (n : ℕ) := if u then n else 0

theorem gate_digit (u b : Bool) (k : ℕ) :
    gate u (b.toNat+2*k) = (u && b).toNat + 2*gate u k := by
  cases u <;> simp [gate]

theorem digit_balance (div c p t : Bool) :
    (xor (xor p t) c).toNat + gate div (t.toNat+c.toNat) +
        2*gate (!div) (carryOut div c p t).toNat =
      p.toNat + gate (!div) (t.toNat+c.toNat) +
        2*gate div (carryOut div c p t).toNat := by
  cases div <;> cases c <;> cases p <;> cases t <;> rfl

theorem regs_value (div u : Bool) (rs : Regs) (p z c : Bool) (w : ℕ)
    (hw : w < 2^rs.length)
    (he : w + gate div (gate u (divisor rs)+c.toNat) =
      2*accum rs + p.toNat + gate (!div) (gate u (divisor rs)+c.toNat)) :
    accum (updateRegs div u rs p z c) = w := by
  induction rs generalizing p z c w with
  | nil =>
    change w < 1 at hw
    exact (Nat.eq_zero_of_le_zero (by omega : w ≤ 0)).symm
  | cons v vs ih =>
    obtain ⟨d,q,r⟩ := v
    let t := u && d
    let k := carryOut div c p t
    let o := xor (xor p t) c
    have hb := digit_balance div c p t
    change o.toNat + gate div (t.toNat+c.toNat) + 2*gate (!div) k.toNat =
      p.toNat + gate (!div) (t.toNat+c.toNat) + 2*gate div k.toNat at hb
    change w + gate div (gate u (d.toNat+2*divisor vs)+c.toNat) =
      2*(r.toNat+2*accum vs)+p.toNat+gate (!div) (gate u (d.toNat+2*divisor vs)+c.toNat) at he
    rw [gate_digit] at he
    change w < 2^(vs.length+1) at hw
    rw [pow_succ] at hw
    have ho : o.toNat ≤ 1 := by cases o <;> decide
    change o.toNat + 2 * accum (updateRegs div u vs r q k) = w
    have ha : w / 2 + gate div (gate u (divisor vs)+k.toNat) =
        2*accum vs + r.toNat + gate (!div) (gate u (divisor vs)+k.toNat) ∧
        o.toNat + 2*(w/2) = w := by
      change w + gate div (t.toNat+2*gate u (divisor vs)+c.toNat) =
        2*(r.toNat+2*accum vs)+p.toNat+gate (!div) (t.toNat+2*gate u (divisor vs)+c.toNat) at he
      cases div <;> simp only [gate, Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false] at hb he ⊢ <;> omega
    rw [ih _ _ _ (w/2) (by omega) ha.1,ha.2]




def advance (div b : Bool) (r : Regs) :=
  nextRegs div b (decide (divisor r ≤ 2*accum r+b.toNat)) r

def process (div : Bool) (r : Regs) : Code → Regs
  | [] => r
  | b::bs => advance div b (process div r bs)

theorem process_packet (div : Bool) (r : Regs) (x suffix : Code) :
    (digitStep div)^[x.length] (packet (x.reverse ++ suffix) r) =
      packet suffix (process div r x) := by
  induction x generalizing suffix with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply',List.reverse_cons,
      List.append_assoc,List.singleton_append,ih,digit_spec]
    rfl

@[simp] theorem process_len (div : Bool) (r : Regs) (x : Code) :
    (process div r x).length = r.length := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp only [process,advance,nextRegs,regs_len,ih]

@[simp] theorem process_fixed (div : Bool) (r : Regs) (x : Code) :
    divisor (process div r x) = divisor r := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp only [process,advance,nextRegs,regs_fixed,ih]

theorem value_bound (x : Code) : value x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons,pow_succ,value]
    cases b <;> simp <;> omega

theorem product_spec (rs : Regs) (x : Code) (hz : accum rs = 0)
    (fit : value x * divisor rs < 2^rs.length) :
    accum (process false rs x) = value x * divisor rs := by
  induction x with
  | nil => simpa [process,value] using hz
  | cons b bs ih =>
    rw [value,Nat.add_mul,Nat.mul_assoc] at fit ⊢
    have hh := ih (by omega)
    rw [process,advance,nextRegs]
    apply regs_value
    · simpa only [process_len] using fit
    · rw [process_fixed,hh]
      cases b <;> simp [gate]; omega

theorem divide_step (rs : Regs) (b : Bool) (hr : accum rs < divisor rs)
    (hd : divisor rs ≤ 2^rs.length)
    (hq : 2*quotient rs+1 < 2^rs.length) :
    let y := advance true b rs
    accum y < divisor rs ∧
      accum y + quotient y * divisor rs =
        b.toNat + 2*(accum rs + quotient rs * divisor rs) := by
  let g := decide (divisor rs ≤ 2*accum rs + b.toNat)
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have h₁ : 2*quotient rs+g.toNat < 2^rs.length := by
    have : g.toNat ≤ 1 := by cases g <;> decide
    omega
  change accum (updateRegs true g rs b g false) < divisor rs ∧
    accum (updateRegs true g rs b g false) +
      quotient (updateRegs true g rs b g false) * divisor rs = _
  rw [regs_shift _ _ _ _ _ _ h₁]
  by_cases h : divisor rs ≤ 2*accum rs + b.toNat
  · have he : g = true := decide_eq_true h
    rw [he,regs_value true true rs b true false (2*accum rs+b.toNat-divisor rs)
      (by omega) (by simp [gate]; omega)]
    rw [Nat.add_mul,Nat.mul_assoc]
    simp only [Bool.toNat_true,Nat.one_mul]
    omega
  · have he : g = false := decide_eq_false h
    rw [he,regs_value true false rs b false false (2*accum rs+b.toNat)
      (by omega) (by simp [gate])]
    simp only [Bool.toNat_false,Nat.add_zero,Nat.mul_assoc]
    omega

theorem division_spec (rs : Regs) (x : Code) (hz : accum rs = 0)
    (hq : quotient rs = 0) (hd : 0 < divisor rs) (hd' : divisor rs ≤ 2^rs.length)
    (hw : x.length ≤ rs.length) :
    let y := process true rs x
    accum y < divisor rs ∧ accum y + quotient y * divisor rs = value x := by
  induction x with
  | nil => simp [process,hz,hq,hd,value]
  | cons b bs ih =>
    obtain ⟨hr,he⟩ := ih (by simp at hw; omega)
    have h₁ : quotient (process true rs bs) ≤ quotient (process true rs bs) * divisor rs :=
      Nat.le_mul_of_pos_right _ hd
    have h₂ := value_bound bs
    have h₃ : 2^bs.length * 2 ≤ 2^rs.length := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hw
    have hh := divide_step (process true rs bs) b (by simpa only [process_fixed] using hr)
      (by simpa only [process_fixed,process_len] using hd')
      (by rw [process_len]; omega)
    simpa only [process,process_fixed,he,value] using hh



def zeros (k : ℕ) := List.replicate k false

def initialRegs (x d : Code) : Regs :=
  (d ++ zeros x.length).map fun b => (b,false,false)

theorem zero_extend (x : Code) (k : ℕ) : value (x ++ zeros k) = value x := by
  induction x with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      change value (false::zeros k) = _
      change value (zeros k) = 0 at ih
      change 0 + 2 * value (zeros k) = 0
      rw [ih]
  | cons b bs ih => rw [List.cons_append,value,ih]; rfl

theorem initial_spec (x d : Code) :
    let r := initialRegs x d
    r.length = d.length+x.length ∧ divisor r = value d ∧
    accum r = 0 ∧ quotient r = 0 := by
  have h (l : Code) : value (l.map fun _ => false) = 0 := by
    induction l with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons,value,ih]; rfl
  simp only [initialRegs,divisor,accum,quotient,List.length_map,List.length_append,
    List.map_map, Function.comp_def,h,
    show (zeros x.length).length = x.length by simp [zeros]]
  simpa using zero_extend d x.length

def operands (x d : Code) := timed x.length (packet x.reverse (initialRegs x d))

theorem operands_length (x d : Code) :
    (operands x d).length = 6*x.length+3*d.length+2 := by
  have ht (bs : Code) : (tokens bs).length = 2*bs.length+1 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [tokens,ih]; omega
  have hc (r : Regs) : (cells r).length = 3*r.length := by
    induction r with
    | nil => rfl
    | cons v vs ih => simp [cells] at *; omega
  simp only [operands,timed,clock,packet,List.length_append,List.length_cons,
    List.length_replicate,ht,hc,List.length_reverse,(initial_spec x d).1]
  omega

def result (div : Bool) (x d : Code) := process div (initialRegs x d) x

theorem result_packet (div : Bool) (x d : Code) :
    boundedFold (digitStep div) (operands x d) = packet [] (result div x d) := by
  rw [operands,fold_timed]
  simpa [result] using process_packet div (initialRegs x d) x []

theorem mul_value (x d : Code) : accum (result false x d) = value x * value d := by
  obtain ⟨hl,hd,ha,_⟩ := initial_spec x d
  unfold result
  rw [product_spec _ _ ha,hd]
  rw [hl,hd,pow_add,Nat.mul_comm (2^d.length)]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_bound x) (value_bound d)

theorem div_value (x d : Code) (hd : 0 < value d) :
    quotient (result true x d) = value x / value d ∧
      accum (result true x d) = value x % value d := by
  obtain ⟨hl,he,ha,hq⟩ := initial_spec x d
  have hb := value_bound d
  have ht := division_spec (initialRegs x d) x ha hq (by rw [he]; exact hd)
    (by rw [he,hl]; exact hb.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by rw [hl]; omega)
  change accum (result true x d) < _ ∧ accum (result true x d) +
    quotient (result true x d) * divisor (initialRegs x d) = _ at ht
  rw [he] at ht
  rw [← ht.2,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt ht.1, Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht.1]
  exact ⟨rfl,rfl⟩



inductive OutputState where
  | header | fixedBit | quotientBit | accumulatorBit
  deriving Fintype

def extract (wantQ : Bool) : Scanner OutputState where
  init := .header
  tick st b := match st with
    | .header => (.fixedBit,none)
    | .fixedBit => (.quotientBit,none)
    | .quotientBit => (.accumulatorBit,if wantQ then some b else none)
    | .accumulatorBit => (.fixedBit,if wantQ then none else some b)
  finish _ := none

theorem extract_spec (wantQ : Bool) (rs : Regs) :
    value (scanBits (extract wantQ) .header (packet [] rs)) =
      if wantQ then quotient rs else accum rs := by
  change value (scanBits (extract wantQ) .fixedBit (cells rs)) = _
  induction rs with
  | nil => cases wantQ <;> rfl
  | cons v vs ih =>
    obtain ⟨d,q,r⟩ := v
    cases wantQ
    · exact congrArg (fun n => r.toNat + 2*n) ih
    · exact congrArg (fun n => q.toNat + 2*n) ih

def arithmetic (div wantQ : Bool) :=
  scanBits (extract wantQ) .header ∘ boundedFold (digitStep div)

theorem arithmetic_poly (div wantQ : Bool) : ∃ t, Program (arithmetic div wantQ) t :=
  ⟨_,(digit_poly div).seq (scan_poly (extract wantQ)) (digit_poly div).length⟩

theorem product_value (x d : Code) :
    value (arithmetic false false (operands x d)) = value x * value d := by
  rw [arithmetic, Function.comp_apply,result_packet,extract_spec]
  exact mul_value x d

theorem quotient_value (x d : Code) (hd : 0 < value d) :
    value (arithmetic true true (operands x d)) = value x / value d := by
  rw [arithmetic, Function.comp_apply,result_packet,extract_spec]
  exact (div_value x d hd).1

theorem remainder_value (x d : Code) (hd : 0 < value d) :
    value (arithmetic true false (operands x d)) = value x % value d := by
  rw [arithmetic, Function.comp_apply,result_packet,extract_spec]
  exact (div_value x d hd).2



def cmpTick (s : Bool × Option Bool) (b : Bool) : Bool × Option Bool :=
  (less.tick s b).1

theorem cmp_fold (xs : Columns) (c : Bool) :
    ((interleave xs).foldl cmpTick (c,none)).1 = decide (lhs xs < rhs xs+c.toNat) := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons v vs ih =>
    obtain ⟨x,y⟩ := v
    change ((interleave vs).foldl cmpTick (borrow c x y,none)).1 =
      decide (x.toNat+2*lhs vs < y.toNat+2*rhs vs+c.toNat)
    rw [ih]
    cases x <;> cases y <;> cases c <;> simp [borrow] <;> omega

/-- Suppress the difference on underflow, implementing natural subtraction. -/
def guardedSub : Scanner (Option (Option (Bool × Option Bool))) where
  init := none
  tick st b := match st with
    | none => (some (if b then none else some subtractor.init),none)
    | some none => (some none,none)
    | some (some q) => (some (some (subtractor.tick q b).1),(subtractor.tick q b).2)
  finish _ := none

theorem guarded_run (x : Code) (q : Bool × Option Bool) :
    scanBits guardedSub (some (some q)) x = scanBits subtractor q x := by
  induction x generalizing q with
  | nil => rfl
  | cons b xs ih => exact congrArg (fun s => (subtractor.tick q b).2.toList ++ s) (ih _)

theorem guarded_zero (x : Code) : scanBits guardedSub (some none) x = [] := by
  induction x with
  | nil => rfl
  | cons b xs ih => exact ih

def natSub (x : Code) :=
  scanBits guardedSub none ((x.foldl cmpTick (false,none)).1 :: x)

theorem natSub_spec (xs : Columns) : value (natSub (interleave xs)) = lhs xs - rhs xs := by
  rw [natSub,cmp_fold]
  by_cases h : lhs xs < rhs xs
  · rw [show decide (lhs xs < rhs xs+false.toNat) = true from decide_eq_true h]
    change value (scanBits guardedSub (some none) (interleave xs)) = _
    rw [guarded_zero,Nat.sub_eq_zero_of_le h.le]; rfl
  · rw [show decide (lhs xs < rhs xs+false.toNat) = false from decide_eq_false h]
    change value (scanBits guardedSub (some (some subtractor.init)) (interleave xs)) = _
    rw [guarded_run]
    exact subtract_no_borrow xs (Nat.le_of_not_gt h)

theorem natSub_poly : ∃ t, Program natSub t := by
  have h := program (annotate_clean cmpTick (false,none) Prod.fst).implements
  exact ⟨_,h.seq (scan_poly guardedSub) h.length⟩

def poly (f : Code → Code) := ∃ t, Program f t

theorem binaryOps_poly :
    poly (scanBits equalBits equalBits.init) ∧ poly (scanBits less less.init) ∧
    poly (scanBits adder adder.init) ∧ poly natSub ∧
    poly (arithmetic false false) ∧ poly (arithmetic true true) ∧
    poly (arithmetic true false) :=
  ⟨⟨_,eq_poly⟩,⟨_,less_poly⟩,⟨_,add_poly⟩,natSub_poly,
    arithmetic_poly _ _,arithmetic_poly _ _,arithmetic_poly _ _⟩



/-- A linear-size encoding for inputs of different widths. -/
def aligned (x y : Code) : Columns :=
  (x ++ zeros y.length).zip (y ++ zeros x.length)

theorem aligned_spec (x y : Code) :
    lhs (aligned x y) = value x ∧ rhs (aligned x y) = value y ∧
    (interleave (aligned x y)).length = 2*(x.length+y.length) := by
  have he : (x ++ zeros y.length).length = (y ++ zeros x.length).length := by
    simp [zeros,Nat.add_comm]
  have hz := List.unzip_zip he
  rw [List.unzip_eq_map] at hz
  rw [lhs,rhs,interleave_length,aligned,Prod.mk.inj hz |>.1,Prod.mk.inj hz |>.2,
    zero_extend,zero_extend]
  simp [zeros,Nat.add_comm]

theorem tagged_positive (l : Code) : 0 < value (l ++ [true]) := by
  induction l with
  | nil => decide
  | cons c l ih => rw [List.cons_append,value]; omega

/-- A terminal one distinguishes words differing by trailing high zeroes. -/
theorem tagged_injective : Function.Injective (fun x : Code => value (x ++ [true])) := by
  intro x
  induction x with
  | nil =>
    rintro (_|⟨b,bs⟩) h
    · rfl
    · have := tagged_positive bs
      change 1 = b.toNat + 2 * value (bs ++ [true]) at h
      omega
  | cons a xs ih =>
    rintro (_|⟨b,bs⟩) h
    · have := tagged_positive xs
      change a.toNat + 2 * value (xs ++ [true]) = 1 at h
      omega
    · change a.toNat + 2 * value (xs ++ [true]) = b.toNat + 2 * value (bs ++ [true]) at h
      have hab : a = b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      subst b
      exact congrArg (List.cons a) (ih (by change value (xs ++ [true]) = value (bs ++ [true]); omega))

theorem match_words (x y : Code) :
    scanBits equalBits equalBits.init (interleave (aligned (x ++ [true]) (y ++ [true]))) =
      [decide (x = y)] := by
  have hs := aligned_spec (x ++ [true]) (y ++ [true])
  have hi : value (x ++ [true]) = value (y ++ [true]) ↔ x = y :=
    tagged_injective.eq_iff
  simpa [hs.1,hs.2.1,hi,show equalBits.init = (true,none) from rfl] using eq_spec (aligned (x ++ [true]) (y ++ [true])) true

end LongArithmetic
end TemporalFiber.BitPrograms
