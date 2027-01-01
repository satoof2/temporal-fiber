module
public import TemporalFiber.BitPrograms
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TemporalFiber.StandardClasses
open ComplexityClasses StandardMachine BitPrograms
variable {Q R W V α : Type}

namespace Fork
abbrev Ports (W : Type) := Option (Option W)
abbrev Work (W V : Type) := Ports W ⊕ Ports V

def port (a : Bank W α) : Ports W → α
  | none => a.src
  | some none => a.dst
  | some (some i) => a.aux i

def unport (a : Ports W → α) : Bank W α :=
  ⟨a none,a (some none),fun i => a (some (some i))⟩

def box (x y : α) (a : Bank W α) (b : Bank V α) : Bank (Work W V) α :=
  ⟨x,y,Sum.elim (port a) (port b)⟩

def first (s : Bank (Work W V) α) := unport (fun i => s.aux (.inl i))
def second (s : Bank (Work W V) α) := unport (fun i => s.aux (.inr i))

theorem box_act (x y : Tape) (a : Memory W) (b : Memory V)
    (i j : Cmd) (c : Bank W Cmd) (d : Bank V Cmd) :
    act (box x y a b) (box i j c d) = box (x.act i) (y.act j) (act a c) (act b d) := by
  unfold box act
  congr 1
  funext k
  rcases k with (_|(_|k))|(_|(_|k)) <;> rfl

theorem idle_act (a : Memory W) : act a (idle W) = a := rfl

def src (W : Type) (c : Cmd) : Bank W Cmd := ⟨c,none,fun _ => none⟩
def dst (W : Type) (c : Cmd) : Bank W Cmd := ⟨none,c,fun _ => none⟩
def left : Cmd := some (none,.left)
def right : Cmd := some (none,.right)
def pushR (b : Bool) : Cmd := some (some b,.right)
def keepL (b : Bool) : Cmd := some (some b,.left)

inductive State (Q R : Type) where
  | init | forward | backward | a (q : Q) | b (r : R)
  | rewindA | sendA | rewindB | sendB
  deriving Fintype

def fork (tag : Bool) (m : Machine Q W) (n : Machine R V) :
    Machine (State Q R) (Work W V) where
  init := .init
  delta q s := match q with
    | .init => some (.forward,box right none (idle W) (idle V))
    | .forward => match s.src with
      | some v => some (.forward,box right none (src W (pushR v)) (src V (pushR v)))
      | none => some (.backward,box none none (src W left) (src V left))
    | .backward => match (first s).src with
      | some v => some (.backward,box none none (src W (keepL v)) (src V (keepL v)))
      | none => some (.a m.init,box none none (idle W) (idle V))
    | .a q => match m.delta q (first s) with
      | some (q',c) => some (.a q',box none none c (idle V))
      | none => some (.b n.init,box none none (idle W) (idle V))
    | .b r => match n.delta r (second s) with
      | some (r',c) => some (.b r',box none none (idle W) c)
      | none => some (.rewindA,box none none (dst W left) (idle V))
    | .rewindA => match (first s).dst with
      | some v => some (.rewindA,box none (if tag then pushR true else none)
          (dst W (keepL v)) (idle V))
      | none => some (.sendA,box none (if tag then pushR false else none)
          (dst W right) (idle V))
    | .sendA => match (first s).dst with
      | some v => some (.sendA,box none (pushR v) (dst W right) (idle V))
      | none => some (.rewindB,box none none (idle W) (dst V left))
    | .rewindB => match (second s).dst with
      | some v => some (.rewindB,box none none (idle W) (dst V (keepL v)))
      | none => some (.sendB,box none none (idle W) (dst V right))
    | .sendB => match (second s).dst with
      | some v => some (.sendB,box none (pushR v) (idle W) (dst V right))
      | none => none

def back (x y : Code) : Tape := ⟨x.tail.map some,x.head?,y.map some⟩

@[simp] theorem enter (x : Code) : (input x).act right = tape x := by cases x <;> rfl
@[simp] theorem consume (v : Bool) (x : Code) :
    (tape (v::x)).act right = tape x := by cases x <;> rfl
@[simp] theorem emit (y : Code) (v : Bool) :
    (output y).act (pushR v) = output (y ++ [v]) := by simp [output,pushR,Tape.act,push]
@[simp] theorem rewind (x : Code) : (output x).act left = back x.reverse [] := by
  unfold output
  generalize x.reverse = l
  cases l <;> rfl
@[simp] theorem previous (v : Bool) (x y : Code) :
    (back (v::x) y).act (keepL v) = back x (v::y) := by cases x <;> rfl

def fresh (W : Type) (x : Tape) : Memory W := ⟨x,blank,fun _ => blank⟩
@[simp] theorem fresh_act (x : Tape) (c : Cmd) :
    act (fresh W x) (src W c) = fresh W (x.act c) := rfl
@[simp] theorem dst_act (a : Memory W) (c : Cmd) :
    act a (dst W c) = {a with dst := a.dst.act c} := rfl
@[simp] theorem stay (t : Tape) : t.act none = t := rfl

variable (tag : Bool) (m : Machine Q W) (n : Machine R V)

theorem duplicate (x y : Code) :
    Steps (fork tag m n) .forward
      (box (tape x) blank (fresh W (output y)) (fresh V (output y))) x.length .forward
      (box blank blank (fresh W (output (y++x))) (fresh V (output (y++x)))) := by
  induction x generalizing y with
  | nil => rw [List.append_nil]; exact .refl _ _
  | cons v x ih =>
    refine .step (q' := .forward) (c := box right none (src W (pushR v)) (src V (pushR v))) rfl ?_
    rw [box_act,stay,consume,fresh_act,fresh_act,emit]
    simpa only [List.append_assoc,List.singleton_append] using ih (y++[v])

theorem back_both (x y : Code) :
    Steps (fork tag m n) .backward
      (box blank blank (fresh W (back x y)) (fresh V (back x y))) (x.length+1) (.a m.init)
      (box blank blank (start W (x.reverse++y)) (start V (x.reverse++y))) := by
  induction x generalizing y with
  | nil =>
    refine .step (q' := .a m.init) (c := box none none (idle W) (idle V)) rfl ?_
    rw [box_act]; exact .refl _ _
  | cons v x ih =>
    refine .step (q' := .backward) (c := box none none (src W (keepL v)) (src V (keepL v))) rfl ?_
    rw [box_act,fresh_act,fresh_act,previous,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (v::y)

theorem begin_steps (x : Code) :
    Steps (fork tag m n) .init (start _ x) (x.length + (x.length+2)+1)
      (.a m.init) (box blank blank (start W x) (start V x)) := by
  have he : start (Work W V) x =
      box (input x) blank (fresh W blank) (fresh V blank) := by
    unfold start box
    congr 1
    funext k
    rcases k with (_|(_|k))|(_|(_|k)) <;> rfl
  rw [he]
  refine .step (q' := .forward) (c := box right none (idle W) (idle V)) rfl ?_
  rw [box_act,enter]
  refine (duplicate tag m n x []).append (.step (q' := .backward)
    (c := box none none (src W left) (src V left)) rfl ?_)
  rw [box_act,fresh_act,fresh_act,rewind]
  simpa using back_both tag m n x.reverse []

theorem runA (b : Memory V) {q s k r t} (h : Steps m q s k r t) :
    Steps (fork tag m n) (.a q) (box blank blank s b) k (.a r) (box blank blank t b) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' c k r t he _ ih =>
    refine .step (q' := .a q') (c := box none none c (idle V)) ?_ ?_
    · change m.delta q (first (read (box blank blank s b))) = _ at he
      simp [fork,he]
    · rw [box_act]; exact ih

theorem runB (a : Memory W) {q s k r t} (h : Steps n q s k r t) :
    Steps (fork tag m n) (.b q) (box blank blank a s) k (.b r) (box blank blank a t) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' c k r t he _ ih =>
    refine .step (q' := .b q') (c := box none none (idle W) c) ?_ ?_
    · change n.delta q (second (read (box blank blank a s))) = _ at he
      simp [fork,he]
    · rw [box_act]; exact ih

variable (a : Memory W) (b : Memory V)

def header (tag : Bool) (k : ℕ) := if tag then clock k ++ [false] else []

theorem rewindA (x y z : Code) :
    Steps (fork tag m n) .rewindA
      (box blank (output z) {a with dst := back x y} b) (x.length+1) .sendA
      (box blank (output (z ++ header tag x.length))
        {a with dst := tape (x.reverse ++ y)} b) := by
  induction x generalizing y z with
  | nil =>
    refine .step (q' := .sendA)
      (c := box none (if tag then pushR false else none) (dst W right) (idle V)) rfl ?_
    have he : back [] y = input y := rfl
    simp only [box_act,dst_act,he,enter,idle_act,stay]
    cases tag <;> simp [header,clock] <;> exact .refl _ _
  | cons v x ih =>
    refine .step (q' := .rewindA)
      (c := box none (if tag then pushR true else none) (dst W (keepL v)) (idle V)) rfl ?_
    simp only [box_act,dst_act,previous,idle_act,stay,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    cases tag
    · exact ih (v::y) z
    · simpa [header,clock,List.replicate_succ] using ih (v::y) (z++[true])

theorem sendA (x z : Code) :
    Steps (fork tag m n) .sendA (box blank (output z) {a with dst := tape x} b)
      x.length .sendA (box blank (output (z++x)) {a with dst := blank} b) := by
  induction x generalizing z with
  | nil => rw [List.append_nil]; exact .refl _ _
  | cons v x ih =>
    refine .step (q' := .sendA) (c := box none (pushR v) (dst W right) (idle V)) rfl ?_
    simp only [box_act,dst_act,consume,idle_act,stay,emit]
    simpa using ih (z++[v])

theorem rewindB (x y z : Code) :
    Steps (fork tag m n) .rewindB
      (box blank (output z) a {b with dst := back x y}) (x.length+1) .sendB
      (box blank (output z) a {b with dst := tape (x.reverse ++ y)}) := by
  induction x generalizing y with
  | nil =>
    refine .step (q' := .sendB) (c := box none none (idle W) (dst V right)) rfl ?_
    have he : back [] y = input y := rfl
    simp only [box_act,dst_act,he,enter,idle_act,stay]
    exact .refl _ _
  | cons v x ih =>
    refine .step (q' := .rewindB) (c := box none none (idle W) (dst V (keepL v))) rfl ?_
    simp only [box_act,dst_act,previous,idle_act,stay,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact ih (v::y)

theorem sendB (x z : Code) :
    Steps (fork tag m n) .sendB (box blank (output z) a {b with dst := tape x})
      x.length .sendB (box blank (output (z++x)) a {b with dst := blank}) := by
  induction x generalizing z with
  | nil => rw [List.append_nil]; exact .refl _ _
  | cons v x ih =>
    refine .step (q' := .sendB) (c := box none (pushR v) (idle W) (dst V right)) rfl ?_
    simp only [box_act,dst_act,consume,idle_act,stay,emit]
    simpa using ih (z++[v])


theorem fork_runs {x y z : Code} {i j : ℕ} (hm : Runs m x y i) (hn : Runs n x z j) :
    Runs (fork tag m n) x (header tag y.length ++ y ++ z)
      (2*x.length + 8 + i + j + 2*y.length + 2*z.length) := by
  obtain ⟨q,a,ha,hq,hy⟩ := hm
  obtain ⟨r,b,hb,hr,hz⟩ := hn
  let u := header tag y.length ++ y
  have ra := rewindA tag m n a b y.reverse [] []
  have rb := rewindB tag m n {a with dst := blank} b z.reverse [] u
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,List.nil_append] at ra rb
  have ta := ra.append (sendA tag m n a b y (header tag y.length))
  have tb := rb.append (sendB tag m n {a with dst := blank} b z u)
  refine ⟨.sendB,box blank (output (u++z)) {a with dst := blank} {b with dst := blank},
    ?_,rfl,rfl⟩
  rw [show 2*x.length + 8 + i + j + 2*y.length + 2*z.length =
    (x.length+(x.length+2)+1+i) + ((j + (((y.length+1+y.length) +
      ((z.length+1+z.length)+1))+1))+1) by omega]
  refine ((begin_steps tag m n x).append (runA tag m n (start V x) ha)).append
    (.step (q' := .b n.init) (c := box none none (idle W) (idle V)) ?_ ?_)
  · change m.delta q (first (read (box blank blank a (start V x)))) = none at hq
    simp [fork,hq]
  rw [box_act]
  refine (runB tag m n a hb).append (.step (q' := .rewindA)
    (c := box none none (dst W left) (idle V)) ?_ ?_)
  · change n.delta r (second (read (box blank blank a b))) = none at hr
    simp [fork,hr]
  rw [box_act,dst_act,hy,rewind]
  refine ta.append (.step (q' := .rewindB)
    (c := box none none (idle W) (dst V left)) rfl ?_)
  rw [box_act,dst_act,hz,rewind]
  exact tb

end Fork



variable {f g : Code → Code}

theorem poly_comp (hf : poly f) (hg : poly g) : poly (g ∘ f) := by
  obtain ⟨_,a⟩ := hf
  obtain ⟨_,b⟩ := hg
  exact ⟨_,a.seq b a.length⟩

/-- The bound includes copying the input and reading both output tapes back. -/
theorem poly_fork (tag : Bool) (hf : poly f) (hg : poly g) :
    poly (fun x => Fork.header tag (f x).length ++ f x ++ g x) := by
  obtain ⟨t,a,ha⟩ := StandardMachine.map_iff_polytime.mp hf
  obtain ⟨u,b,hb⟩ := StandardMachine.map_iff_polytime.mp hg
  apply StandardMachine.map_iff_polytime.mpr
  refine ⟨.add (.add (.mul (.const 2) .size) (.const 8)) (.mul (.const 3) (.add t u)),
    ⟨Fork.State a.State b.State,Fork.Work a.Work b.Work,inferInstance,inferInstance,
      Fork.fork tag a.machine b.machine⟩,?_⟩
  intro x
  obtain ⟨i,hi,hti⟩ := ha x
  obtain ⟨j,hj,htj⟩ := hb x
  refine ⟨_,Fork.fork_runs tag _ _ hi hj,?_⟩
  have := output_length hi
  have hz := output_length hj
  simp only [Poly.eval]
  omega

theorem poly_append (hf : poly f) (hg : poly g) : poly (fun x => f x ++ g x) :=
  poly_fork false hf hg

theorem poly_pair (hf : poly f) (hg : poly g) : poly (fun x => pair (f x) (g x)) := by
  simpa [Fork.header,clock,pair,List.append_assoc] using poly_fork true hf hg


theorem poly_congr (hf : poly f) (h : ∀ x, f x = g x) : poly g :=
  funext h ▸ hf

theorem poly_bits (emitBit : Bool → Bool) : poly (List.map emitBit) := by
  let a : Scanner Unit := ⟨(),fun _ b => ((),some (emitBit b)),fun _ => none⟩
  apply poly_congr ⟨_,scan_poly a⟩
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (List.cons (emitBit b)) ih

theorem poly_id : poly (fun x => x) :=
  poly_congr (poly_bits id) (by intro x; simp)

theorem poly_clock : poly (fun x => clock x.length) := by
  apply poly_congr (poly_bits (fun _ => true))
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => simp [clock,List.replicate_succ] at ih ⊢

theorem poly_symbol (v : Symbol) : poly (fun _ => v.toList) := by
  let a : Scanner Unit := ⟨(),fun _ _ => ((),none),fun _ => v⟩
  apply poly_congr ⟨_,scan_poly a⟩
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem poly_const (w : Code) : poly (fun _ => w) := by
  induction w with
  | nil => exact poly_symbol none
  | cons b w ih => exact poly_append (poly_symbol (some b)) ih

theorem poly_timed {k : Code → ℕ} (hk : poly (fun x => clock (k x))) (hf : poly f) :
    poly (fun x => timed (k x) (f x)) :=
  poly_append hk (poly_append (poly_const [false]) hf)

theorem poly_skip {k : Code → ℕ} (hk : poly (fun x => clock (k x))) (hf : poly f) :
    poly (fun x => (f x).drop (k x)) := by
  apply poly_congr (poly_comp (poly_timed hk hf) ⟨_,skip_poly⟩)
  intro x
  simp [skip]



namespace Unary
def triple {β : Type} (x y z : β) : Option Bool → β
  | none => x
  | some false => y
  | some true => z

theorem change_three (x y z : Code) (a b c : Action) :
    change (triple x y z) (triple a b c) =
      triple (applyOp x a) (applyOp y b) (applyOp z c) := by
  funext i; rcases i with _|(_|_) <;> rfl

/-- Copy a unary prefix onto two stacks, then return both copies with a separator. -/
def dup : Controller (Fin 4) Bool where
  init := 0
  next q s :=
    if q = 0 then
      if s none = some true then some (0,triple pop (put true) (put true))
      else some (1,triple pop none none)
    else if q = 1 then
      if s (some false) = some true then some (1,triple (put true) pop none)
      else some (2,triple (put false) none none)
    else if q = 2 then
      if s (some true) = some true then some (2,triple (put true) none pop)
      else some (3,triple none none none)
    else none

theorem gather (x : Code) (k : ℕ) :
    Exec dup 0 (triple x (clock k) (clock k)) ((splitTime x).1+1) 1
      (triple (splitTime x).2 (clock ((splitTime x).1+k)) (clock ((splitTime x).1+k))) := by
  induction x generalizing k with
  | nil =>
    exact .step (q' := 1) (a := triple pop none none) rfl (by
      rw [change_three]; simp only [splitTime,Nat.zero_add]; exact .refl _ _)
  | cons b x ih =>
    cases b
    · exact .step (q' := 1) (a := triple pop none none) rfl (by
        rw [change_three]; simp only [splitTime,Nat.zero_add]; exact .refl _ _)
    · refine .step (q' := 0) (a := triple pop (put true) (put true)) rfl ?_
      rw [change_three]
      simp only [splitTime,show (splitTime x).1+1+k = (splitTime x).1+(k+1) by omega]
      exact ih (k+1)

theorem send1 (x : Code) (k : ℕ) (y : Code) :
    Exec dup 1 (triple x (clock k) y) (k+1) 2 (triple (false :: (clock k ++ x)) [] y) := by
  induction k generalizing x with
  | zero => exact .step (q' := 2) (a := triple (put false) none none) rfl (by rw [change_three]; exact .refl _ _)
  | succ k ih =>
    refine .step (q' := 1) (a := triple (put true) pop none) rfl ?_
    rw [change_three]
    rw [show clock (k+1) ++ x = clock k ++ true :: x by
      simp [clock,List.replicate_succ',List.append_assoc]]
    exact ih _

theorem send2 (x : Code) (k : ℕ) :
    Exec dup 2 (triple x [] (clock k)) (k+1) 3 (triple (clock k ++ x) [] []) := by
  induction k generalizing x with
  | zero => exact .step (q' := 3) (a := triple none none none) rfl (by rw [change_three]; exact .refl _ _)
  | succ k ih =>
    refine .step (q' := 2) (a := triple (put true) none pop) rfl ?_
    rw [change_three]
    rw [show clock (k+1) ++ x = clock k ++ true :: x by
      simp [clock,List.replicate_succ',List.append_assoc]]
    exact ih _

def grow (x : Code) := timed (splitTime x).1 (clock (splitTime x).1 ++ (splitTime x).2)

theorem clean : Clean dup grow (.mul (.const 3) (.add .size (.const 1))) := by
  intro x
  have eq (z : Code) : load Bool z = triple z [] [] := by funext i; rcases i with _|(_|_) <;> rfl
  have a := gather x 0
  simp only [Nat.add_zero] at a
  have h := (a.append (send1 _ _ _)).append (send2 _ _)
  refine ⟨(splitTime x).1+1+((splitTime x).1+1)+((splitTime x).1+1),3,?_,rfl,?_⟩
  · rw [eq,eq]; exact h
  · have := split_bound x
    simp only [Poly.eval]; omega

theorem iter (n k : ℕ) (x : Code) :
    grow^[k] (timed n x) = timed n (clock (k*n) ++ x) := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [grow,split_timed,Nat.succ_mul,Nat.add_comm (k*n) n,clock,List.replicate_add,List.append_assoc] -- [grow,clock,Nat.succ_mul,Nat.add_comm (k*n) n,List.replicate_add]

theorem size_bound (s : Code) (i : ℕ) (hi : i < (splitTime s).1) :
    (grow^[i] (splitTime s).2).length ≤
      (Poly.mul (.add .size (.const 2)) (.add .size (.const 2))).eval s.length := by
  have hs := split_bound s
  have aux (x : Code) (h : x.length ≤ s.length) : (grow^[i] x).length ≤
      (s.length+2)*(s.length+2) := by
    cases i with
    | zero => simp only [Function.iterate_zero_apply]; nlinarith
    | succ i =>
      rw [Function.iterate_succ_apply]
      unfold grow at *
      have hu := split_bound x
      have hz := Nat.mul_le_mul (show i ≤ s.length by omega)
        (show (splitTime x).1 ≤ s.length by omega)
      have eq := iter (splitTime x).1 i (clock (splitTime x).1 ++ (splitTime x).2)
      unfold grow at eq
      rw [eq]
      simp only [timed,clock,List.length_append,List.length_cons,List.length_replicate]
      nlinarith
  exact aux _ (by omega)

end Unary

theorem poly_eval (p : Poly) : poly (fun x => clock (p.eval x.length)) := by
  induction p with
  | const k => exact poly_const (clock k)
  | size => exact poly_clock
  | add a b ha hb =>
    apply poly_congr (poly_append ha hb)
    intro x
    simp [clock,Poly.eval]
  | mul a b ha hb =>
    have u := poly_comp (poly_timed ha (poly_timed hb (poly_const [])))
      ⟨_,boundedFold_poly Unary.clean Unary.size_bound⟩
    have extra := poly_append hb (poly_const [true])
    apply poly_congr (poly_skip (k := fun x => b.eval x.length+1)
      (poly_congr extra (by intro x; simp [clock,List.replicate_succ'])) u)
    intro x
    simp only [Function.comp_apply,fold_timed,Unary.iter,List.append_nil,Poly.eval]
    rw [show b.eval x.length+1 = (clock (b.eval x.length)).length+1 by simp [clock]]
    simp [timed]
  | comp a b ha hb =>
    apply poly_congr (poly_comp hb ha)
    intro x; simp [clock,Poly.eval]

def delay : Scanner Symbol := ⟨none,fun s b => (some b,s),fun _ => none⟩
theorem delay_eq : scanBits delay delay.init = List.dropLast := by
  have aux (b : Bool) (x : Code) : scanBits delay (some b) x = (b::x).dropLast := by
    induction x generalizing b with
    | nil => rfl
    | cons c x ih => exact congrArg (List.cons b) (ih c)
  funext x
  cases x with
  | nil => rfl
  | cons b x => exact aux b x

theorem drop_iter (i : ℕ) (x : Code) : List.dropLast^[i] x = x.take (x.length-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,List.dropLast_eq_take,List.length_take,List.take_take]
    congr 1; omega

theorem poly_take {k : Code → ℕ} (hk : poly (fun x => clock (k x))) (hf : poly f) :
    poly (fun x => (f x).take (k x)) := by
  have h := scan_clean delay
  rw [delay_eq] at h
  have ht : poly (boundedFold List.dropLast) := by
    refine ⟨_,boundedFold_poly (L := .size) h ?_⟩
    intro s i _
    rw [drop_iter,List.length_take]
    have := split_bound s
    change _ ≤ s.length
    omega
  have hsub : poly (fun x => clock ((f x).length - k x)) := by
    apply poly_congr (poly_skip hk (poly_comp hf poly_clock))
    intro x; simp [clock]
  apply poly_congr (poly_comp (poly_timed hsub hf) ht)
  intro x
  rw [Function.comp_apply,fold_timed,drop_iter]
  by_cases he : k x ≤ (f x).length
  · rw [Nat.sub_sub_self he]
  · rw [Nat.sub_eq_zero_of_le (by omega : (f x).length ≤ k x),Nat.sub_zero,List.take_length,
      List.take_of_length_le (by omega)]


def lead : Scanner Bool := ⟨true,fun q b => (q && b,if q && b then some true else none),
  fun _ => none⟩
def payload : Scanner Bool := ⟨true,fun q b => (q && b,if q then none else some b),
  fun _ => none⟩
def fstCode (s : Code) := (splitTime s).2.take (splitTime s).1

theorem lead_eq (s : Code) : scanBits lead true s = clock (splitTime s).1 := by
  have off (w : Code) : scanBits lead false w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · exact off s
    · exact congrArg (List.cons true) ih

theorem payload_eq (s : Code) : scanBits payload true s = (splitTime s).2 := by
  have off (w : Code) : scanBits payload false w = w := by
    induction w with
    | nil => rfl
    | cons b w ih => exact congrArg (List.cons b) ih
  induction s with
  | nil => rfl
  | cons b s ih => cases b; exact off s; exact ih

theorem poly_fst : poly fstCode :=
  poly_take (k := fun s => (splitTime s).1) (poly_congr ⟨_,scan_poly lead⟩ lead_eq)
    (poly_congr ⟨_,scan_poly payload⟩ payload_eq)

@[simp] theorem fst_pair (x w : Code) : fstCode (pair x w) = x := by
  change fstCode (timed x.length (x ++ w)) = x
  simp [fstCode]

theorem poly_sub {k j : Code → ℕ} (hk : poly (fun x => clock (k x)))
    (hj : poly (fun x => clock (j x))) : poly (fun x => clock (k x - j x)) := by
  apply poly_congr (poly_skip hj hk)
  intro x; simp [clock]

def mask (k : ℕ) (w : Code) := List.replicate k false ++ w

theorem poly_mask {k : Code → ℕ} (hk : poly (fun x => clock (k x))) (hf : poly f) :
    poly (fun x => mask (k x) (f x)) := by
  apply poly_append _ hf
  apply poly_congr (poly_comp hk (poly_bits (fun _ => false)))
  intro x; simp [clock]

@[simp] theorem mask_ok (k : ℕ) (w : Code) :
    mask k w = [true] ↔ k = 0 ∧ w = [true] := by
  cases k <;> simp [mask,List.replicate_succ]

def guardLen (q : Poly) (f : Code → Code) (s : Code) :=
  let k := q.eval (fstCode s).length
  let j := (skip s).length
  mask (k-j) (mask (j-k) (f s))

theorem guard_poly (q : Poly) (hf : poly f) : poly (guardLen q f) := by
  have a : poly (fun s => clock (q.eval (fstCode s).length)) := poly_comp poly_fst (poly_eval q)
  have b : poly (fun s => clock (skip s).length) := poly_comp ⟨_,skip_poly⟩ poly_clock
  exact poly_mask (poly_sub a b) (poly_mask (poly_sub b a) hf)

theorem guard_ok (q : Poly) (f : Code → Code) (x w : Code) :
    guardLen q f (pair x w) = [true] ↔ w.length = q.eval x.length ∧ f (pair x w) = [true] := by
  simp only [guardLen,fst_pair,snd_pair,mask_ok,Nat.sub_eq_zero_iff_le]
  exact ⟨fun ⟨a,b,c⟩ => ⟨le_antisymm b a,c⟩,fun ⟨a,b⟩ => ⟨a.ge,a.le,b⟩⟩

def Correct {q : Poly} (p : Test q) (v : Code → Code) :=
  ∀ x w, v (pair x w) = [true] ↔ ∃ u, w = List.ofFn u ∧ p x u

def Verify {q : Poly} (p : Test q) (t : Poly) :=
  ∃ v, Program v t ∧ Correct p v

theorem cut_take {j k : ℕ} (h : j ≤ k) (u : Word k) :
    (List.ofFn u).take j = List.ofFn (cut h u).1 := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  intro i hi hj
  rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem exists_word {n : ℕ} {w : Code} (h : w.length = n) :
    ∃ u : Word n, w = List.ofFn u := by
  subst n
  exact ⟨w.get,(List.ofFn_get w).symm⟩

theorem guarded_correct {q : Poly} {p : Test q} (v : Code → Code)
    (h : ∀ x u, v (pair x (List.ofFn u)) = [true] ↔ p x u) :
    Correct p (guardLen q v) := by
  intro x w
  rw [guard_ok]
  constructor
  · rintro ⟨hl,hv⟩
    obtain ⟨u,rfl⟩ := exists_word hl
    exact ⟨u,rfl,(h x u).mp hv⟩
  · rintro ⟨u,rfl,hu⟩
    exact ⟨List.length_ofFn,(h x u).mpr hu⟩

theorem Program_mono {t u : Poly} (hf : Program f t)
    (h : ∀ n, t.eval n ≤ u.eval n) : Program f u := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m,fun x => ?_⟩
  obtain ⟨k,hk,b⟩ := hm x
  exact ⟨k,hk,b.trans (h _)⟩

theorem Correct.word {q : Poly} {p : Test q} {v : Code → Code} (h : Correct p v)
    (x : Code) (u : Word (q.eval x.length)) : v (pair x (List.ofFn u)) = [true] ↔ p x u := by
  rw [h x _]
  simp [List.ofFn_injective.eq_iff]

def standard : Model where
  map := Program
  verify := Verify
  seq a b h := a.seq b h
  pad := by
    intro f t q u l p ht hv hf
    obtain ⟨v,hv,hc⟩ := hv
    let y := f ∘ fstCode
    have hy : poly y := poly_comp poly_fst ⟨t,ht⟩
    let z := fun s => (skip s).take (q.eval (y s).length)
    have hz : poly z := poly_take (k := fun s => q.eval (y s).length)
      (poly_comp hy (poly_eval q)) ⟨_,skip_poly⟩
    let g := fun s => v (pair (y s) (z s))
    have hg : poly g := poly_comp (poly_pair hy hz) ⟨u,hv⟩
    obtain ⟨b,hb⟩ := guard_poly (q.comp l) hg
    refine ⟨b,_,Program_mono hb (fun n => Nat.le_add_left _ _),guarded_correct g ?_⟩
    intro x w
    have he : (List.ofFn w).take (q.eval (f x).length) =
        List.ofFn (cut (q.mono (hf x)) w).1 := cut_take _ _
    simp only [g,z,y,Function.comp_apply,fst_pair,snd_pair,he]
    exact hc.word (f x) _

theorem map_iff_polytime : (∃ t, standard.map f t) ↔ ∃ t, Computes f t :=
  StandardMachine.map_iff_polytime


/-- A final false bit is erased, while a final true bit is retained. -/
def eraseScanner : Scanner Symbol :=
  ⟨none,fun s b => (some b,s),fun s => if s = some true then some true else none⟩
def erase := scanBits eraseScanner eraseScanner.init

theorem erase_last (x : Code) (b : Bool) : erase (x ++ [b]) = x ++ (if b then [true] else []) := by
  have aux (y : Code) (a : Bool) :
      scanBits eraseScanner (some a) (y ++ [b]) = a :: (y ++ if b then [true] else []) := by
    induction y generalizing a with
    | nil => cases b <;> rfl
    | cons c y ih => exact congrArg (List.cons a) (ih c)
  cases x with
  | nil => cases b <;> rfl
  | cons a x => exact aux x a

theorem erase_bound (x : Code) : (erase x).length ≤ x.length := by
  induction x using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton x b _ => rw [erase_last]; cases b <;> simp

def strip (x : Code) := erase^[x.length] x
def decode (x : Code) := (strip x).dropLast
def encode (n : ℕ) (x : Code) := (x ++ [true]) ++ List.replicate (n-x.length) false

theorem poly_strip : poly strip := by
  have ht : poly (boundedFold erase) := by
    refine ⟨_,boundedFold_poly (L := .size) (scan_clean eraseScanner) ?_⟩
    intro s i _
    change (erase^[i] (splitTime s).2).length ≤ s.length
    have aux (x : Code) (k : ℕ) : (erase^[k] x).length ≤ x.length := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact (erase_bound _).trans ih
    exact (aux _ _).trans ((Nat.le_add_left _ _).trans (split_bound s))
  exact poly_congr (poly_comp (poly_timed poly_clock poly_id) ht) (fun x => fold_timed _ _ _)

theorem poly_decode : poly decode := by
  have h : poly List.dropLast := delay_eq ▸ (show poly (scanBits delay delay.init) from
    ⟨_,scan_poly delay⟩)
  exact poly_comp poly_strip h

theorem strip_aux (x : Code) (n k : ℕ) (h : n ≤ k) :
    erase^[k] ((x ++ [true]) ++ List.replicate n false) = x ++ [true] := by
  induction n generalizing k with
  | zero =>
    simp only [List.replicate_zero,List.append_nil]
    exact Function.iterate_fixed (show erase (x ++ [true]) = x ++ [true] from erase_last x true) k
  | succ n ih =>
    obtain _|k := k
    · omega
    rw [Function.iterate_succ_apply,List.replicate_succ',← List.append_assoc,erase_last]
    simp only [Bool.false_eq_true,↓reduceIte,List.append_nil]
    exact ih k (by omega)

theorem strip_encode (n : ℕ) (x : Code) : strip (encode n x) = x ++ [true] :=
  strip_aux _ _ _ (by simp [encode]; omega)

theorem decode_encode (n : ℕ) (x : Code) : decode (encode n x) = x := by
  simp [decode,strip_encode]

theorem encode_length {n : ℕ} {x : Code} (h : x.length ≤ n) :
    (encode n x).length = n+1 := by simp [encode]; omega

theorem strip_zero (n : ℕ) : strip (List.replicate n false) = [] := by
  unfold strip
  rw [List.length_replicate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,List.replicate_succ',erase_last]
    simpa using ih

theorem split_suffix (s : Code) :
    s = List.replicate s.length false ∨ ∃ x n, s = (x ++ [true]) ++ List.replicate n false := by
  induction s using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton s b ih =>
    cases b
    · rcases ih with e|⟨x,n,rfl⟩
      · left; simp only [List.length_append,List.length_singleton,List.replicate_succ']; rw [← e]
      · exact Or.inr ⟨x,n+1,by rw [List.replicate_succ',List.append_assoc]⟩
    · exact Or.inr ⟨s,0,by simp⟩

theorem canonical {s : Code} {n : ℕ} (hl : s.length = n+1) (hs : strip s ≠ []) :
    (decode s).length ≤ n ∧ encode n (decode s) = s := by
  rcases split_suffix s with e|⟨x,k,rfl⟩
  · exact (hs (e ▸ strip_zero s.length)).elim
  simp only [List.length_append,List.length_replicate,List.length_singleton] at hl
  have he : encode n x = (x ++ [true]) ++ List.replicate k false := by
    unfold encode; rw [show n-x.length = k by omega]
  rw [← he,decode_encode]
  exact ⟨by omega,rfl⟩

def checkShort (v : Code → Code) (s : Code) :=
  mask (1-(strip (skip s)).length) (v (pair (fstCode s) (decode (skip s))))

theorem short_poly (hv : poly f) : poly (checkShort f) := by
  have hs : poly skip := ⟨_,skip_poly⟩
  have h : poly (fun x => clock (strip (skip x)).length) :=
    poly_comp (poly_comp hs poly_strip) poly_clock
  exact poly_mask (poly_sub (j := fun x => (strip (skip x)).length) (k := fun _ => 1) (poly_const (clock 1)) h)
    (poly_comp (poly_pair poly_fst (poly_comp (g := decode) hs poly_decode)) hv)

theorem short_ok (v : Code → Code) (x w : Code) :
    checkShort v (pair x w) = [true] ↔ strip w ≠ [] ∧ v (pair x (decode w)) = [true] := by
  simp only [checkShort,snd_pair,fst_pair,mask_ok,Nat.sub_eq_zero_iff_le]
  rw [← List.length_pos_iff]
  rfl


open scoped Classical
noncomputable section

def budget (q t : Poly) := t.comp (((Poly.const 2).mul .size).add ((Poly.const 1).add q))

/-- A single total machine. Its clock on every admissible pair is measured
against the length of the original input, including for rejected witnesses. -/
def Clocked (q : Poly) (v : Code → Code) :=
  ∃ (a : Hardware) (t r : Poly),
    (∀ s, ∃ k, Runs a.machine s (v s) k ∧ k ≤ t.eval s.length) ∧
    ∀ x w : Code, w.length ≤ q.eval x.length →
      ∃ k s, run a.machine (r.eval x.length) a.machine.init (start a.Work (pair x w)) =
        some (k,s) ∧ s.dst = output (v (pair x w))

theorem clocked_iff (q : Poly) (v : Code → Code) :
    Clocked q v ↔ ∃ t, Computes v t := by
  constructor
  · rintro ⟨a,t,_,ha,_⟩; exact ⟨t,a,ha⟩
  · rintro ⟨t,a,ha⟩
    refine ⟨a,t,budget q t,ha,?_⟩
    intro x w hw
    obtain ⟨k,hk,b⟩ := ha (pair x w)
    refine ⟨k,run_iff.mpr ⟨hk,b.trans (t.mono ?_)⟩⟩
    rw [pair_length]
    simp only [Poly.eval]
    omega

theorem verify_iff {q : Poly} (p : Test q) :
    (∃ t, standard.verify p t) ↔ ∃ v, Clocked q v ∧ Correct p v := by
  constructor
  · rintro ⟨t,v,hv,h⟩
    exact ⟨v,(clocked_iff _ _).mpr (map_iff_polytime.mp ⟨t,hv⟩),h⟩
  · rintro ⟨v,hv,h⟩
    obtain ⟨t,ht⟩ := map_iff_polytime.mpr ((clocked_iff _ _).mp hv)
    exact ⟨t,v,ht,h⟩

def test (q : Poly) (v : Code → Code) : Test q := fun x u => v (pair x (List.ofFn u)) = [true]

theorem test_verify {q : Poly} {v : Code → Code} (h : Clocked q v) :
    ∃ t, standard.verify (test q v) t := by
  obtain ⟨t,ht⟩ := guard_poly q (StandardMachine.map_iff_polytime.mpr ((clocked_iff _ _).mp h))
  exact ⟨t,_,ht,guarded_correct v (fun _ _ => Iff.rfl)⟩

theorem sharpP_iff (F : Code → ℕ) : SharpP standard F ↔
    ∃ q v, Clocked q v ∧ (∀ x w, v (pair x w) = [true] → w.length = q.eval x.length) ∧
      ∀ x, F x = hits (test q v x) := by
  constructor
  · rintro ⟨q,t,p,hp,h⟩
    obtain ⟨v,hv,hc⟩ := (verify_iff p).mp ⟨t,hp⟩
    refine ⟨q,v,hv,?_,?_⟩
    · intro x w hw
      obtain ⟨u,rfl,_⟩ := (hc x w).mp hw
      exact List.length_ofFn
    · have e : test q v = p := funext fun x => funext fun u => propext (hc.word x u)
      rwa [e]
  · rintro ⟨q,v,hv,_,h⟩
    obtain ⟨t,ht⟩ := test_verify hv
    exact ⟨q,t,_,ht,h⟩

def Accepted (q : Poly) (v : Code → Code) (x : Code) :=
  {w : Code // w.length ≤ q.eval x.length ∧ v (pair x w) = [true]}

def longer (q : Poly) := q.add (.const 1)

def shortEquiv (q : Poly) (v : Code → Code) (x : Code) :
    {u // test (longer q) (checkShort v) x u} ≃ Accepted q v x := by
  let n := q.eval x.length
  let dec := fun u : Word (n+1) => decode (List.ofFn u)
  have valid (u : {u // test (longer q) (checkShort v) x u}) :
      (dec u.val).length ≤ n ∧ v (pair x (dec u.val)) = [true] ∧
        encode n (dec u.val) = List.ofFn u.val := by
    obtain ⟨a,b⟩ := (short_ok v x _).mp u.property
    obtain ⟨c,d⟩ := canonical (n := n) List.length_ofFn a
    exact ⟨c,b,d⟩
  refine Equiv.ofBijective (fun u => (⟨dec u.val,(valid u).1,(valid u).2.1⟩ : Accepted q v x)) ?_
  constructor
  · intro u w h
    have e : dec u.val = dec w.val := congrArg Subtype.val h
    exact Subtype.ext (List.ofFn_injective ((valid u).2.2.symm.trans
      ((congrArg (encode n) e).trans (valid w).2.2)))
  · rintro ⟨w,hw,hv⟩
    obtain ⟨u,he⟩ := exists_word (encode_length hw)
    have hd : dec u = w := by unfold dec; rw [← he,decode_encode]
    refine ⟨⟨u,(short_ok v x _).mpr ⟨?_,?_⟩⟩,Subtype.ext hd⟩
    · change strip (List.ofFn u) ≠ []; rw [← he,strip_encode]; simp
    · change v (pair x (dec u)) = _
      rwa [hd]

instance acceptedFintype (q : Poly) (v : Code → Code) (x : Code) :
    Fintype (Accepted q v x) := Fintype.ofEquiv _ (shortEquiv q v x)

theorem sharpP_variable (F : Code → ℕ) : SharpP standard F ↔
    ∃ q v, Clocked q v ∧ ∀ x, F x = Fintype.card (Accepted q v x) := by
  constructor
  · intro h
    obtain ⟨q,v,hv,hl,hf⟩ := (sharpP_iff F).mp h
    refine ⟨q,v,hv,fun x => ?_⟩
    rw [hf]
    let e : {u // test q v x u} → Accepted q v x :=
      fun u => ⟨List.ofFn u.val,List.length_ofFn.le,u.property⟩
    apply Fintype.card_congr (Equiv.ofBijective e ?_)
    constructor
    · intro u w he
      exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val he))
    · rintro ⟨w,_,hw⟩
      obtain ⟨u,rfl⟩ := exists_word (hl x w hw)
      exact ⟨⟨u,hw⟩,rfl⟩
  · rintro ⟨q,v,hv,hf⟩
    have h := short_poly (StandardMachine.map_iff_polytime.mpr ((clocked_iff _ _).mp hv))
    have hc := (clocked_iff (longer q) _).mpr (StandardMachine.map_iff_polytime.mp h)
    obtain ⟨t,ht⟩ := test_verify hc
    exact ⟨longer q,t,_,ht,fun x => (hf x).trans (Fintype.card_congr (shortEquiv q v x).symm)⟩

theorem np_iff (L : Code → Prop) : NP standard L ↔
    ∃ q v, Clocked q v ∧ ∀ x, L x ↔
      ∃ w : Code, w.length ≤ q.eval x.length ∧ v (pair x w) = [true] := by
  constructor
  · rintro ⟨F,hF,hL⟩
    obtain ⟨q,v,hv,hc⟩ := (sharpP_variable F).mp hF
    refine ⟨q,v,hv,fun x => ?_⟩
    rw [hL,hc,Fintype.card_pos_iff]
    exact ⟨fun ⟨w⟩ => ⟨w.val,w.property⟩,fun ⟨w,hw⟩ => ⟨⟨w,hw⟩⟩⟩
  · rintro ⟨q,v,hv,hL⟩
    refine ⟨fun x => Fintype.card (Accepted q v x),
      (sharpP_variable _).mpr ⟨q,v,hv,fun _ => rfl⟩,fun x => ?_⟩
    rw [hL,Fintype.card_pos_iff]
    exact ⟨fun ⟨w,hw⟩ => ⟨⟨w,hw⟩⟩,fun ⟨w⟩ => ⟨w.val,w.property⟩⟩

/-- A clocked deterministic multi-tape verifier with a uniform random
tape supplied as the second part of its input. -/
def RandomTape (L : Code → Prop) :=
  ∃ q v, Clocked q v ∧ ∀ x,
    (L x → Fintype.card (Word (q.eval x.length)) ≤ 2 * hits (test q v x)) ∧
    (¬ L x → hits (test q v x) = 0)

theorem rp_iff (L : Code → Prop) : RP standard L ↔ RandomTape L := by
  constructor
  · rintro ⟨q,t,p,hp,hL⟩
    obtain ⟨v,hv,hc⟩ := (verify_iff p).mp ⟨t,hp⟩
    have e : test q v = p := funext fun x => funext fun u => propext (hc.word x u)
    exact ⟨q,v,hv,by rwa [e]⟩
  · rintro ⟨q,v,hv,hL⟩
    obtain ⟨t,ht⟩ := test_verify hv
    exact ⟨q,t,_,ht,hL⟩

theorem unread_coins {m n : ℕ} (h : m ≤ n) (p : Word m → Prop)
    (r : Word n → Prop) (hr : ∀ w, r w ↔ p (cut h w).1) :
    hits r = hits p * 2^(n-m) := by
  rw [show r = (fun w => p (cut h w).1) from funext fun w => propext (hr w),padding]
  simp [Word]

theorem pad_random {q l : Poly} {v : Code → Code} (hv : Clocked q v)
    (hl : ∀ n, q.eval n ≤ l.eval n) :
    ∃ u, Clocked l u ∧ ∀ x,
      hits (test l u x) = hits (test q v x) * 2^(l.eval x.length - q.eval x.length) ∧
      (Fintype.card (Word (q.eval x.length)) ≤ 2 * hits (test q v x) →
       Fintype.card (Word (l.eval x.length)) ≤ 2 * hits (test l u x)) ∧
      (hits (test q v x) = 0 → hits (test l u x) = 0) := by
  let u := fun s => v (pair (fstCode s) ((skip s).take (q.eval (fstCode s).length)))
  have h : poly u := poly_comp (poly_pair poly_fst
    (poly_take (k := fun s => q.eval (fstCode s).length)
      (poly_comp poly_fst (poly_eval q)) ⟨_,skip_poly⟩))
    (StandardMachine.map_iff_polytime.mpr ((clocked_iff _ _).mp hv))
  refine ⟨u,(clocked_iff _ _).mpr (StandardMachine.map_iff_polytime.mp h),fun x => ?_⟩
  have eq (w : Word (l.eval x.length)) :
      test l u x w ↔ test q v x (cut (hl x.length) w).1 := by
    simp only [test,u,fst_pair,snd_pair,cut_take (hl x.length)]
  have e := unread_coins (hl x.length) (test q v x) (test l u x) eq
  refine ⟨e,fun a => ?_,fun a => by rw [e,a,Nat.zero_mul]⟩
  have b := Nat.mul_le_mul_right (2^(l.eval x.length-q.eval x.length)) a
  rw [e,← Nat.mul_assoc]
  apply le_trans _ b
  rw [Fintype.card_congr (cut (hl x.length)),Fintype.card_prod]
  simp [Word]

end
end TemporalFiber.StandardClasses
