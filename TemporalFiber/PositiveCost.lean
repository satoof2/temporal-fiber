module
public import TemporalFiber.PositiveStage
public import TemporalFiber.StandardClasses

@[expose] public section
namespace TemporalFiber.PositiveSAT
open ComplexityClasses StandardMachine BitPrograms StandardClasses
namespace Circuit
variable {Q R W Z α : Type}

abbrev Work (W Z : Type) := Option (Option W ⊕ Z)
abbrev Control (Q R : Type) := Fin 5 ⊕ Q ⊕ R

def box (a : Option W → α) (b : Option Z → α) (c : α) : Option (Work W Z) → α
  | none => b none
  | some none => c
  | some (some (.inl i)) => a i
  | some (some (.inr j)) => b (some j)

def left (z : Option (Work W Z) → α) (i : Option W) := z (some (some (.inl i)))
def right (z : Option (Work W Z) → α) : Option Z → α
  | none => z none
  | some j => z (some (some (.inr j)))

theorem box_change (a : Store W) (b : Store Z) (c : Code) (u : Ops W) (v : Ops Z) (w : Action) :
    change (box a b c) (box u v w) = box (change a u) (change b v) (applyOp c w) := by
  funext i; rcases i with _|(_|(_|_)) <;> rfl

theorem box_left (a : Store W) (b : Store Z) (c : Code) :
    left (tops (box a b c)) = tops a := rfl

theorem box_right (a : Store W) (b : Store Z) (c : Code) :
    right (tops (box a b c)) = tops b := by funext i; cases i <;> rfl

variable (l : Controller Q W) (r : Controller R Z)

def fork : Controller (Control Q R) (Work W Z) where
  init := .inl 0
  next q s :=
    let op := fun k a b c => some (k,box (mainOp W a) (mainOp Z b) c)
    match q with
    | .inl 0 => match s none with
      | some b => op (.inl 0) none pop (put b)
      | none => op (.inl 1) none none none
    | .inl 1 => match s (some none) with
      | some b => op (.inl 1) (put b) (put b) pop
      | none => op (.inr (.inl l.init)) none none none
    | .inr (.inl a) => match l.next a (left s) with
      | some (p,u) => some (.inr (.inl p),box u (mainOp Z none) none)
      | none => op (.inr (.inr r.init)) none none none
    | .inr (.inr b) => match r.next b (right s) with
      | some (p,v) => some (.inr (.inr p),box (mainOp W none) v none)
      | none => op (.inl 2) none none none
    | .inl 2 => match left s none with
      | some b => op (.inl 2) pop none (put b)
      | none => op (.inl 3) none none none
    | .inl 3 => match s (some none) with
      | some b => op (.inl 3) none (put b) pop
      | none => op (.inl 4) none none none
    | .inl 4 => none

def bank (a b c : Code) := box (load W a) (load Z b) c

theorem edit (a b c : Code) (u v w : Action) :
    change (bank (W := W) (Z := Z) a b c) (box (mainOp W u) (mainOp Z v) w) =
    bank (applyOp a u) (applyOp b v) (applyOp c w) := by
  funext i; rcases i with _|(_|((_|_)|_)) <;> simp [change,bank,box,mainOp,applyOp,load]

theorem transfer (x y : Code) :
    Exec (fork l r) (.inl 0) (bank [] x y) x.length (.inl 0) (bank [] [] (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact .refl _ _
  | cons b x ih =>
    refine .step (q' := .inl 0) (a := box (mainOp W none) (mainOp Z pop) (put b)) rfl ?_
    rw [edit,List.reverse_cons,List.append_assoc]
    exact ih (b::y)

theorem copy (x y : Code) :
    Exec (fork l r) (.inl 1) (bank y y x) x.length (.inl 1)
      (bank (x.reverse ++ y) (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil => exact .refl _ _
  | cons b x ih =>
    refine .step (q' := .inl 1) (a := box (mainOp W (put b)) (mainOp Z (put b)) pop) rfl ?_
    rw [edit,List.reverse_cons,List.append_assoc]
    exact ih (b::y)

theorem save (x y z : Code) :
    Exec (fork l r) (.inl 2) (bank x z y) x.length (.inl 2) (bank [] z (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact .refl _ _
  | cons b x ih =>
    refine .step (q' := .inl 2) (a := box (mainOp W pop) (mainOp Z none) (put b)) rfl ?_
    rw [edit,List.reverse_cons,List.append_assoc]
    exact ih (b::y)

theorem restoreStack (x y : Code) :
    Exec (fork l r) (.inl 3) (bank [] y x) x.length (.inl 3) (bank [] (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil => exact .refl _ _
  | cons b x ih =>
    refine .step (q' := .inl 3) (a := box (mainOp W none) (mainOp Z (put b)) pop) rfl ?_
    rw [edit,List.reverse_cons,List.append_assoc]
    exact ih (b::y)

theorem runL {q a k t b} (h : Exec l q a k t b) (z : Store Z) :
    Exec (fork l r) (.inr (.inl q)) (box a z []) k (.inr (.inl t)) (box b z []) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' a k t b he _ ih =>
    refine .step (q' := .inr (.inl q')) (a := box a (mainOp Z none) none)
      (by simp [fork,box_left,he]) ?_
    rw [box_change,idle_store]
    exact ih

theorem runR {q a k t b} (h : Exec r q a k t b) (z : Store W) :
    Exec (fork l r) (.inr (.inr q)) (box z a []) k (.inr (.inr t)) (box z b []) := by
  induction h with
  | refl => exact .refl _ _
  | @step q s q' a k t b he _ ih =>
    refine .step (q' := .inr (.inr q')) (a := box (mainOp W none) a none)
      (by simp [fork,box_right,he]) ?_
    rw [box_change,idle_store]
    exact ih


variable {f g : Code → Code} {p q : Poly}

theorem fork_clean (hl : Clean l f p) (hr : Clean r g q) :
    Clean (fork l r) (fun x => f x ++ g x)
      (((Poly.const 4).mul .size).add (((Poly.const 3).mul p).add (q.add (.const 6)))) := by
  intro x
  obtain ⟨i,a,ha,ea,ba⟩ := hl x
  obtain ⟨j,b,hb,eb,bb⟩ := hr x
  have init (v : Code) : load (Work W Z) v = bank [] v [] := by
    funext u; rcases u with _|(_|((_|_)|_)) <;> rfl
  have cp := copy l r x.reverse []
  have fin := restoreStack l r (f x).reverse (g x)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at cp fin
  have st := transfer l r x []
  have sv := save l r (f x) [] (g x)
  simp only [List.append_nil] at st sv
  let no := box (mainOp W none) (mainOp Z none) none
  have nop (u : Store W) (v : Store Z) (z : Code) :
      change (box u v z) no = box u v z := by rw [show no = _ from rfl,box_change,idle_store,idle_store]; rfl
  refine ⟨x.length+((x.length+((i+((j+(((f x).length+(((f x).length+1)+1))+1))+1))+1))+1),
    .inl 4,?_,rfl,?_⟩
  · rw [init,init]
    refine st.append (.step (a := no) (q' := .inl 1) rfl ?_)
    unfold bank
    rw [nop]
    refine cp.append (.step (a := no) (q' := .inr (.inl l.init)) rfl ?_)
    unfold bank
    rw [nop]
    refine (runL l r ha _).append (.step (a := no) (q' := .inr (.inr r.init))
      (by simp [fork,box_left,ea,no]) ?_)
    rw [nop]
    refine (runR l r hb _).append (.step (a := no) (q' := .inl 2)
      (by simp [fork,box_right,eb,no]) ?_)
    rw [nop]
    refine sv.append (.step (a := no) (q' := .inl 3) rfl ?_)
    unfold bank
    rw [nop]
    refine fin.append (.step (a := no) (q' := .inl 4) rfl ?_)
    unfold bank
    rw [nop]
    exact .refl _ _
  · have hx : (f x).length ≤ x.length+i := ha.length none
    simp only [Poly.eval]
    omega





def widen (e : W → Z) (d : Z → Option W) (m : Controller Q W) : Controller Q Z where
  init := m.init
  next q s := (m.next q (s ∘ Option.map e)).map fun (q',a) =>
    (q',fun i => match i with
      | none => a none
      | some j => (d j).bind fun u => a (some u))

theorem widen_clean (e : W → Z) (d : Z → Option W) (he : ∀ i, d (e i) = some i)
    (h : Clean l f p) : Clean (widen e d l) f p := by
  let up := fun (s : Store W) (i : Option Z) => match i with
    | none => s none
    | some j => ((d j).map fun u => s (some u)).getD []
  have view (s : Store W) : tops (up s) ∘ Option.map e = tops s := by
    funext i; cases i <;> simp [tops,up,he]
  have run {a b k u v} (hx : Exec l a u k b v) :
      Exec (widen e d l) a (up u) k b (up v) := by
    induction hx with
    | refl => exact .refl _ _
    | @step q s q' a k t b hh _ ih =>
      let op : Ops Z := fun i => match i with
        | none => a none
        | some j => (d j).bind fun u => a (some u)
      have step : change (up s) op = up (change s a) := by
        funext i
        cases i with
        | none => rfl
        | some j => cases hd : d j <;> simp [change,up,hd,op,applyOp]
      refine .step (q' := q') (a := op) (by simp [widen,view,hh,op]) ?_
      rw [step]; exact ih
  have start (x : Code) : load Z x = up (load W x) := by
    funext i
    cases i with
    | none => rfl
    | some j => cases hd : d j <;> simp [up,load,hd]
  intro x
  obtain ⟨k,q,a,b,c⟩ := h x
  rw [start,start (f x)]
  exact ⟨k,q,run a,by simp [widen,view,b],c⟩

def P (f : Code → Code) :=
  ∃ (Q W : Type) (_ : Fintype Q) (_ : Fintype W) (m : Controller Q W) (t : Poly), Clean m f t

theorem P.cert [Fintype Q] [Fintype W] (h : Clean l f p) : P f :=
  ⟨_,_,inferInstance,inferInstance,l,_,h⟩

theorem P.prog (h : P f) : ∃ t, StandardMachine.Program f t := by
  obtain ⟨Q,W,hq,hw,m,t,h⟩ := h
  exact ⟨_,program h.implements⟩

theorem P.app (a : P f) (b : P g) : P (fun x => f x ++ g x) := by
  obtain ⟨Q,W,hq,hw,m,t,h⟩ := a
  obtain ⟨R,Z,hr,hz,u,v,k⟩ := b
  exact P.cert _ (fork_clean m u h k)

theorem P.seq (a : P f) (b : P g) : P (fun x => g (f x)) := by
  obtain ⟨Q,W,hq,hw,m,t,h⟩ := a
  obtain ⟨R,Z,hr,hz,u,v,k⟩ := b
  have a' := widen_clean m (Sum.inl : W → W ⊕ Z) (Sum.elim some (fun _ => none)) (fun _ => rfl) h
  have b' := widen_clean u (Sum.inr : Z → W ⊕ Z) (Sum.elim (fun _ => none) some) (fun _ => rfl) k
  exact P.cert _ (clean_seq _ _ a' b')

theorem P.eq (a : P f) (h : ∀ x, f x = g x) : P g := funext h ▸ a

theorem P.scan [Fintype Q] (a : Scanner Q) : P (scanBits a a.init) :=
  P.cert _ (scan_clean a)

theorem P.loop (hf : P f) (L : Poly) (hl : ∀ s : Code, ∀ i < (splitTime s).1,
    (f^[i] (splitTime s).2).length ≤ L.eval s.length) : P (boundedFold f) := by
  obtain ⟨Q,W,hq,hw,m,t,h⟩ := hf
  exact P.cert _ (boundedFold_clean h hl)


theorem P.identity : P (fun x => x) := by
  let a : Scanner Unit := ⟨(),fun _ b => ((),some b),fun _ => none⟩
  apply (P.scan a).eq
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (List.cons b) ih

theorem P.const (v : Code) : P (fun _ => v) := by
  have c (s : Symbol) : P (fun _ => s.toList) := by
    let a : Scanner Unit := ⟨(),fun _ _ => ((),none),fun _ => s⟩
    apply (P.scan a).eq
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  induction v with
  | nil => exact c none
  | cons b v ih => exact (c (some b)).app ih

theorem P.length (a : P f) : P (fun x => clock (f x).length) := by
  let m : Scanner Unit := ⟨(),fun _ _ => ((),some true),fun _ => none⟩
  apply a.seq (g := fun x => clock x.length)
  apply (P.scan m).eq
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (List.cons true) ih

theorem P.shrink (hf : P f) (h : ∀ x, (f x).length ≤ x.length) : P (boundedFold f) := by
  apply hf.loop .size
  intro s i _
  induction i with
  | zero => exact (Nat.le_add_left _ _).trans (split_bound s)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans (ih (by omega))

theorem P.drop {k : Code → ℕ} (hk : P (fun x => clock (k x))) (a : P f) :
    P (fun x => (f x).drop (k x)) := by
  have b := (P.cert _ remove_clean).shrink (by intro x; simp)
  apply ((hk.app ((P.const [false]).app a)).seq b).eq
  intro x
  change boundedFold List.tail (timed (k x) (f x)) = _
  rw [fold_timed,tails]

theorem P.take {k : Code → ℕ} (hk : P (fun x => clock (k x))) (a : P f) :
    P (fun x => (f x).take (k x)) := by
  have hd : P (@List.dropLast Bool) := (P.scan delay).eq (congrFun delay_eq)
  have b := hd.shrink (by intro x; simp)
  have hm : P (fun x => clock ((f x).length-k x)) :=
    (hk.drop a.length).eq (by intro x; simp [clock])
  apply ((hm.app ((P.const [false]).app a)).seq b).eq
  intro x
  change boundedFold List.dropLast (timed ((f x).length-k x) (f x)) = _
  rw [fold_timed,drop_iter,Nat.sub_sub_eq_min]
  simp [min_comm]

theorem P.lead : P (fun x => clock (splitTime x).1) := (P.scan StandardClasses.lead).eq lead_eq
theorem P.rest : P (fun x => (splitTime x).2) := (P.scan payload).eq payload_eq
theorem P.fst : P fstCode := P.lead.take P.rest
theorem P.snd : P skip := P.lead.drop P.rest

variable {D B : Type} {d : D → Code} {u v : D → Code} {i j : D → ℕ} {b c : D → Bool}
def C (d u : D → Code) := ∃ f, P f ∧ ∀ x, f (d x) = u x
abbrev N (d : D → Code) (i : D → ℕ) := C d (fun x => clock (i x))
abbrev Bit (d : D → Code) (b : D → Bool) := C d (fun x => [b x])

theorem C.id (d : D → Code) : C d d := ⟨_,P.identity,fun _ => rfl⟩
theorem C.const (d : D → Code) (w : Code) : C d (fun _ => w) := ⟨_,P.const w,fun _ => rfl⟩
theorem C.eq (a : C d u) (h : ∀ x, u x = v x) : C d v := funext h ▸ a
theorem C.sub (a : C d u) (h : B → D) : C (fun x => d (h x)) (fun x => u (h x)) := by
  obtain ⟨_,p,e⟩ := a
  exact ⟨_,p,fun _ => e _⟩
theorem C.seq (a : C d u) (p : P f) : C d (fun x => f (u x)) := by
  obtain ⟨_,h,e⟩ := a
  exact ⟨_,h.seq p,fun x => congrArg f (e x)⟩
theorem C.app (a : C d u) (b : C d v) : C d (fun x => u x ++ v x) := by
  obtain ⟨_,h,e⟩ := a
  obtain ⟨_,k,t⟩ := b
  exact ⟨_,h.app k,fun x => by rw [e,t]⟩
theorem C.len (a : C d u) : N d (fun x => (u x).length) :=
  a.seq P.identity.length
theorem N.const (d : D → Code) (k : ℕ) : N d (fun _ => k) := C.const d _
theorem N.add (a : N d i) (h : N d j) : N d (fun x => i x+j x) :=
  (a.app h).eq (by intro x; simp [clock])
theorem N.time (a : N d i) (h : C d u) : C d (fun x => timed (i x) (u x)) :=
  a.app ((C.const d [false]).app h)
theorem C.pair (a : C d u) (h : C d v) : C d (fun x => BitPrograms.pair (u x) (v x)) :=
  a.len.time (a.app h)
theorem C.drop (a : C d u) (h : N d i) : C d (fun x => (u x).drop (i x)) := by
  apply ((h.time a).seq P.snd).eq
  intro x; simp [skip]
theorem C.take (a : C d u) (h : N d i) : C d (fun x => (u x).take (i x)) := by
  apply ((h.time a).seq P.fst).eq
  intro x; simp [fstCode]
theorem C.hd (a : C d u) : N d (fun x => (splitTime (u x)).1) := a.seq P.lead
theorem C.rest (a : C d u) : C d (fun x => (splitTime (u x)).2) := a.seq P.rest


def emitStep (f : Code → Code) (s : Code) : Code :=
  let k := (splitTime s).1
  let y := (splitTime s).2
  let x := fstCode y
  timed (k+1) (BitPrograms.pair x (skip y ++ f (timed k x)))

def state (x : Code) (i : ℕ) (z : Code) := timed i (BitPrograms.pair x z)

theorem stepP (hf : P f) : P (emitStep f) := by
  have hx := P.rest.seq P.fst
  have hg := (P.lead.app ((P.const [false]).app hx)).seq hf
  have hp := hx.length.app ((P.const [false]).app
    (hx.app ((P.rest.seq P.snd).app hg)))
  exact ((P.const [true]).app (P.lead.app ((P.const [false]).app hp))).eq
    (by intro s; simp [emitStep,timed,clock,List.replicate_succ,BitPrograms.pair])

theorem step_run (f : Code → Code) (k : ℕ) (x z : Code) (i : ℕ) :
    (emitStep f)^[i] (state x k z) = state x (k+i)
      (z ++ (List.range i).flatMap fun j => f (timed (k+j) x)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,List.range_succ,List.flatMap_append]
    unfold state
    rw [emitStep]
    simp only [split_timed,fst_pair,snd_pair,List.flatMap_singleton,List.append_assoc,
      Nat.add_succ]

theorem step_bound (hf : P f) : P (boundedFold (emitStep f)) := by
  obtain ⟨t,h⟩ := hf.prog
  have one (s : Code) : (emitStep f s).length ≤
      s.length + 3 + t.eval (2*s.length+1) := by
    let k := (splitTime s).1
    let y := (splitTime s).2
    have hy : k + y.length ≤ s.length := split_bound s
    have hz : (splitTime y).1 + (splitTime y).2.length ≤ y.length := split_bound y
    have hx : (fstCode y).length ≤ (splitTime y).1 := by simp [fstCode]
    have hb : (timed k (fstCode y)).length ≤ 2*s.length+1 := by
      simp [timed,clock]; omega
    have hb' := (h.length _).trans (t.mono hb)
    have hw : (fstCode y).length + (skip y).length ≤ (splitTime y).2.length := by
      simp [fstCode,skip]; omega
    change (timed (k+1) (BitPrograms.pair (fstCode y) (skip y ++ f (timed k (fstCode y))))).length ≤ _
    simp only [timed,List.length_append,clock,List.length_replicate,List.length_cons,pair_length]
    unfold timed clock at hb'
    omega
  let L := Poly.size
  let u := ((Poly.const 2).mul L).add (.const 1)
  let B := ((L.add (.const 3)).add (t.comp u))
  apply (stepP hf).loop (B.add (L.mul ((Poly.const 1).add (t.comp (B.add L)))))
  intro s i hi
  let y := (splitTime s).2
  have hy : y.length ≤ s.length := (Nat.le_add_left _ _).trans (split_bound s)
  have hi' : i ≤ s.length := by have := split_bound s; omega
  have hb : (emitStep f y).length ≤ B.eval s.length :=
    (one y).trans (Nat.add_le_add (by exact Nat.add_le_add_right hy 3)
      (t.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _)))
  cases i with
  | zero => exact hy.trans (by simp [B,L,Poly.eval]; omega)
  | succ i =>
    generalize he : emitStep f y = w at hb
    let x := fstCode (splitTime y).2
    let k := (splitTime y).1+1
    let z := skip (splitTime y).2 ++ f (timed (splitTime y).1 x)
    have hw : w = state x k z := he.symm
    rw [hw] at hb
    have bound : ∀ j ∈ List.range i, (f (timed (k+j) x)).length ≤
        t.eval (B.eval s.length+s.length) := by
      intro j hj
      apply (h.length _).trans
      apply t.mono
      simp only [state,timed,clock,List.length_append,List.length_replicate,List.length_cons,
        pair_length] at hb ⊢
      have := List.mem_range.mp hj
      omega
    have hsum := flat_bound (List.range i) (fun j => f (timed (k+j) x))
      (t.eval (B.eval s.length+s.length)) bound
    rw [List.length_range] at hsum
    change ((emitStep f)^[i+1] y).length ≤ B.eval s.length +
      s.length * (1+t.eval (B.eval s.length+s.length))
    rw [Function.iterate_succ_apply,he,hw,step_run]
    simp only [state,timed,clock,List.length_append,List.length_replicate,List.length_cons,
      pair_length] at hb ⊢
    rw [Nat.mul_add,Nat.mul_one]
    have := hsum.trans (Nat.mul_le_mul_right _ (show i ≤ s.length by omega))
    unfold timed clock at this
    omega


abbrev Loop (i : D → ℕ) := Σ x, Fin (i x)
def ctx (d : D → Code) (i : D → ℕ) (z : Loop i) := timed z.2.val (d z.1)

theorem C.lift (a : C d u) (i : D → ℕ) : C (ctx d i) (fun z => u z.1) := by
  obtain ⟨f,h,e⟩ := a
  exact ⟨_,P.rest.seq h,fun z => by simp [ctx,e]⟩
theorem indexN (d : D → Code) (i : D → ℕ) : N (ctx d i) (fun z => z.2.val) :=
  ⟨_,P.lead,fun z => by simp [ctx]⟩

def cat {k : ℕ} (v : Fin k → Code) := (List.ofFn v).flatten

theorem C.tab (hi : N d i) (a : Loop i → Code) (ha : C (ctx d i) a) :
    C d (fun x => cat (fun j => a ⟨x,j⟩)) := by
  obtain ⟨f,h,e⟩ := ha
  have start := (N.const d 0).time ((C.id d).pair (C.const d []))
  apply (((hi.time start).seq (step_bound h)).rest.seq P.snd).eq
  intro x
  change skip (splitTime (boundedFold _ (timed _ (state (d x) 0 [])))).2 = _
  rw [fold_timed,step_run,state,split_timed,snd_pair,List.nil_append]
  unfold cat
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hl
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Nat.zero_add]
  exact e ⟨x,⟨j,by simpa using hl⟩⟩

def enable : Scanner (Option Bool) :=
  ⟨none,fun s b => match s with
    | none => (some b,none)
    | some a => (some a,if a then some b else none),fun _ => none⟩

theorem enable_eq (b : Bool) (x : Code) :
    scanBits enable none (b::x) = if b then x else [] := by
  change scanBits enable (some b) x = _
  induction x with
  | nil => cases b <;> rfl
  | cons a x ih => cases b <;> simp [scanBits,enable] at ih ⊢ <;> exact ih

theorem Bit.const (d : D → Code) (b : Bool) : Bit d (fun _ => b) := C.const d _
theorem Bit.not (a : Bit d b) : Bit d (fun x => !b x) := by
  let m : Scanner Unit := ⟨(),fun _ v => ((),some (!v)),fun _ => none⟩
  exact (a.seq (P.scan m)).eq (fun _ => rfl)
theorem Bit.enable (a : Bit d b) (h : C d u) :
    C d (fun x => if b x then u x else []) :=
  ((a.app h).seq (P.scan Circuit.enable)).eq (fun _ => enable_eq _ _)
theorem Bit.cond (a : Bit d b) (h : C d u) (k : C d v) :
    C d (fun x => if b x then u x else v x) :=
  ((a.enable h).app (a.not.enable k)).eq (by intro x; cases b x <;> simp)
theorem Bit.cases (a : Bit d b)
    (h : C (fun x : {x // b x = true} => d x.val) (fun x => u x.val))
    (k : C (fun x : {x // b x = false} => d x.val) (fun x => u x.val)) : C d u := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := k
  apply (a.cond ((C.id d).seq hf) ((C.id d).seq hg)).eq
  intro x
  split
  · rename_i e; exact ef ⟨x,e⟩
  · rename_i e; exact eg ⟨x,by simpa using e⟩

def nzScan : Scanner Bool := ⟨false,fun _ _ => (true,none),some⟩
theorem C.nz (h : C d u) : Bit d (fun x => decide (u x ≠ [])) := by
  apply (h.seq (P.scan nzScan)).eq
  intro x
  have e (l : Code) : scanBits nzScan true l = [true] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  change _ = [decide (u x ≠ [])]
  cases u x with
  | nil => rfl
  | cons _ l => exact e l

theorem N.lt (h : N d i) (a : N d j) : Bit d (fun x => decide (i x < j x)) := by
  apply (a.drop h).nz.eq
  intro x
  by_cases h : i x < j x <;> simp [clock,h,Nat.sub_eq_zero_iff_le,not_le]
theorem Bit.and (h : Bit d b) (a : Bit d c) : Bit d (fun x => b x && c x) :=
  (h.cond a (Bit.const d false)).eq (by intro x; dsimp; cases b x <;> rfl)
theorem N.equal (h : N d i) (a : N d j) : Bit d (fun x => decide (i x = j x)) := by
  apply ((h.lt a).not.and (a.lt h).not).eq
  intro x
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp; omega



theorem C.iter (a : C d u) (k : N d i) (h : P f) (hl : ∀ x, (f x).length ≤ x.length) :
    C d (fun x => f^[i x] (u x)) :=
  ((k.time a).seq (h.shrink hl)).eq (fun _ => fold_timed _ _ _)

theorem C.all (hi : N d i) (b : Loop i → Bool) (h : Bit (ctx d i) b) :
    Bit d (fun x => decide (∀ j : Fin (i x), b ⟨x,j⟩ = true)) := by
  have hx := C.tab hi (fun z => if !b z then [false] else [])
    (h.not.enable (C.const _ [false]))
  apply hx.nz.not.eq
  intro x
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp [cat,List.flatten_eq_nil_iff]

theorem C.bit (a : C d u) : Bit d (fun x => (u x).head?.getD false) := by
  let m : Scanner Symbol := ⟨none,fun s b => (some (s.getD b),none),fun s => some (s.getD false)⟩
  have keep (v : Bool) (l : Code) : scanBits m (some v) l = [v] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  apply (a.seq (P.scan m)).eq
  intro x
  change _ = [(u x).head?.getD false]
  cases u x with
  | nil => rfl
  | cons b l => exact keep b l

theorem N.unary (h : N d i) : C d (fun x => PositiveSAT.unary (i x)) :=
  h.app (C.const d [false])

theorem N.mulConst (a : N d i) (k : ℕ) : N d (fun x => k * i x) := by
  induction k with
  | zero => simp only [Nat.zero_mul]; exact N.const _ _
  | succ k ih => simp only [Nat.succ_mul]; exact ih.add a

theorem C.total {f : Code → Code} (a : C (fun x => x) f) : P f := by
  obtain ⟨_,h,e⟩ := a
  exact h.eq e

def litTail (s : Code) := (splitTime s).2.tail
def next (s : Code) := litTail^[(splitTime s).1] (splitTime s).2

theorem lit_le (s : Code) : (litTail s).length ≤ s.length := by
  have := split_bound s
  simp [litTail]; omega

theorem next_le (s : Code) : (next s).length ≤ s.length := by
  suffices ∀ k, (litTail^[k] (splitTime s).2).length ≤ s.length from this _
  intro k
  induction k with
  | zero => exact (Nat.le_add_left _ _).trans (split_bound s)
  | succ k ih => rw [Function.iterate_succ_apply']; exact (lit_le _).trans ih

theorem litP : P litTail := P.rest.seq (P.cert _ remove_clean)
theorem nextP : P next := litP.shrink lit_le

def hasNat (s : Code) := decide ((splitTime s).1 < s.length)
theorem hasNat_iff (s : Code) :
    hasNat s = true ↔ s = unary (splitTime s).1 ++ (splitTime s).2 := by
  induction s with
  | nil => simp [hasNat,splitTime,unary]
  | cons b s ih =>
    cases b
    · simp [hasNat,splitTime,unary]
    · simpa [hasNat,splitTime,unary,List.replicate_succ] using ih

theorem C.has (a : C d u) : Bit d (fun x => hasNat (u x)) := a.hd.lt a.len

theorem split_unary (k : ℕ) (s : Code) : splitTime (unary k ++ s) = (k,s) := by
  simpa [timed,clock,unary] using split_timed k s


def validLit (n : ℕ) (s : Code) :=
  decide ((splitTime s).1 < n) && decide ((splitTime s).2 ≠ [])

def validClause (n : ℕ) (s : Code) :=
  hasNat s && decide ((splitTime s).1 < 4) &&
    decide (∀ j : Fin (splitTime s).1, validLit n (litTail^[j.val] (splitTime s).2) = true)

def validInput (s : Code) :=
  let n := (splitTime s).1
  let t := (splitTime s).2
  let m := (splitTime t).1
  let a := (splitTime t).2
  hasNat s && hasNat t &&
    decide (∀ j : Fin m, validClause n (next^[j.val] a) = true) &&
    decide (next^[m] a = [])

theorem C.lit (a : C d u) (h : N d i) : Bit d (fun x => validLit (i x) (u x)) :=
  (a.hd.lt h).and a.rest.nz

theorem C.clause (a : C d u) (h : N d i) : Bit d (fun x => validClause (i x) (u x)) :=
  (a.has.and (a.hd.lt (N.const _ 4))).and (C.all a.hd _
    (((a.rest.lift _).iter (indexN _ _) litP lit_le).lit (h.lift _)))

theorem C.valid (a : C d u) : Bit d (fun x => validInput (u x)) := by
  have m := a.rest.hd
  have t := a.rest.rest
  have hc := C.all m (fun z => validClause (splitTime (u z.1)).1
    (next^[z.2.val] (splitTime (splitTime (u z.1)).2).2))
    (((t.lift _).iter (indexN _ _) nextP next_le).clause (a.hd.lift _))
  apply (((a.has.and a.rest.has).and hc).and (t.iter m nextP next_le).nz.not).eq
  intro x; simp [validInput]

theorem scan_list {α : Type} (put : α → Code) (step : Code → Code)
    (test : Code → Bool) (ok : α → Prop)
    (spec : ∀ s, test s = true ↔ ∃ a r, ok a ∧ s = put a ++ r)
    (move : ∀ a r, step (put a ++ r) = r) (m : ℕ) (s r : Code) :
    ((∀ j : Fin m, test (step^[j.val] s) = true) ∧ step^[m] s = r) ↔
    ∃ l : List α, l.length = m ∧ (∀ a ∈ l, ok a) ∧ s = l.flatMap put ++ r := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Fin.forall_fin_succ]
    simp only [Fin.val_zero,Fin.val_succ,Function.iterate_zero_apply,
      Function.iterate_succ_apply,and_assoc,ih,spec s]
    constructor
    · rintro ⟨⟨a,t,ha,rfl⟩,l,hl,ho,he⟩
      rw [move] at he
      exact ⟨a::l,by simp [hl],by simp [ha]; exact ho,by simp [he]⟩
    · rintro ⟨_|⟨a,l⟩,hl,ho,rfl⟩
      · simp at hl
      simp only [List.flatMap_cons,List.append_assoc,move]
      exact ⟨⟨a,_,ho _ (by simp),rfl⟩,l,Nat.succ.inj hl,fun b hb => ho b (by simp [hb]),rfl⟩

def literal (n : ℕ) := (index n).prod bit

theorem lit_move {n : ℕ} (a : Lit n) (r : Code) :
    litTail ((literal n).put a ++ r) = r := by
  change litTail ((unary a.1.val ++ [a.2]) ++ r) = r
  rw [List.append_assoc,litTail,split_unary]; rfl

theorem valid_lit (n : ℕ) (s : Code) :
    validLit n s = true ↔ ∃ a r, True ∧ s = (literal n).put a ++ r := by
  simp only [validLit,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hb⟩
    have hh : s = unary (splitTime s).1 ++ (splitTime s).2 :=
      (hasNat_iff s).mp (by
        have := split_bound s
        have := List.length_pos_iff.mpr hb
        simp [hasNat]; omega)
    cases e : (splitTime s).2 with
    | nil => contradiction
    | cons b r =>
      rw [e] at hh
      refine ⟨(⟨_,h⟩,b),r,trivial,?_⟩
      change s = (unary (splitTime s).1 ++ [b]) ++ r
      rw [List.append_assoc]; exact hh
  · rintro ⟨a,r,_,rfl⟩
    simp [literal,Codec.prod,index,bit,split_unary]

theorem lit_end {n : ℕ} (l : Clause n) (r : Code) :
    litTail^[l.length] (l.flatMap (literal n).put ++ r) = r :=
  ((scan_list _ _ _ _ (valid_lit n) lit_move _ _ _).mpr
    ⟨l,rfl,fun _ _ => trivial,rfl⟩).2

theorem clause_move {n : ℕ} (a : Clause n) (r : Code) :
    next ((clause n).put a ++ r) = r := by
  change next ((unary a.length ++ a.flatMap (literal n).put) ++ r) = r
  rw [List.append_assoc,next,split_unary]; exact lit_end a r

theorem valid_clause (n : ℕ) (s : Code) :
    validClause n s = true ↔ ∃ a r, a.length ≤ 3 ∧ s = (clause n).put a ++ r := by
  simp only [validClause,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,hw⟩,ha⟩
    obtain ⟨l,e,_,hl⟩ := (scan_list _ _ _ _ (valid_lit n) lit_move _ _ _).mp ⟨ha,rfl⟩
    refine ⟨l,next s,by omega,?_⟩
    change s = (unary l.length ++ l.flatMap (literal n).put) ++ _
    rw [e,List.append_assoc,next,← hl]
    exact (hasNat_iff s).mp h
  · rintro ⟨a,r,hw,rfl⟩
    have e : (clause n).put a ++ r = unary a.length ++ (a.flatMap (literal n).put ++ r) := List.append_assoc _ _ _
    rw [e,hasNat_iff,split_unary]
    exact ⟨⟨rfl,by change a.length < 4; omega⟩,((scan_list _ _ _ _ (valid_lit n) lit_move _ _ r).mpr
      ⟨a,rfl,fun _ _ => trivial,rfl⟩).1⟩


theorem encode_eq (F : Three) : encodeThree F =
    unary F.vars ++ (unary F.clauses.length ++ F.clauses.flatMap (clause F.vars).put) := rfl

theorem valid_iff (s : Code) : validInput s = true ↔ ∃ F, encodeThree F = s := by
  simp only [validInput,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h,h'⟩,hs⟩,he⟩
    obtain ⟨l,e,hl,t⟩ := (scan_list _ _ _ _ (valid_clause (splitTime s).1)
      clause_move _ _ []).mp ⟨hs,he⟩
    rw [List.append_nil] at t
    refine ⟨⟨_,l,hl⟩,?_⟩
    rw [encode_eq]
    change unary (splitTime s).1 ++ (unary l.length ++ l.flatMap _) = s
    rw [e,← t,← (hasNat_iff _).mp h',← (hasNat_iff _).mp h]
  · rintro ⟨F,rfl⟩
    rw [encode_eq,split_unary,split_unary]
    have h (n : ℕ) (x : Code) : hasNat (unary n ++ x) = true := by
      rw [hasNat_iff,split_unary]
    have hh := (scan_list _ _ _ _ (valid_clause F.vars) clause_move F.clauses.length
      (F.clauses.flatMap (clause F.vars).put) []).mpr ⟨F.clauses,rfl,F.valid,by simp⟩
    exact ⟨⟨⟨h _ _,h _ _⟩,hh.1⟩,hh.2⟩


open PositiveGadget
variable {n m : ℕ}
def enum {α β : Type} (e : α ≃ Fin n) (f : α → β) := List.ofFn (fun i => f (e.symm i))

theorem enum_cast {α β : Type} (e : α ≃ Fin n) (h : n = m) (f : α → β) :
    enum (e.trans (finCongr h)) f = enum e f := by subst m; rfl

theorem enum_sum {α β γ : Type} (e : α ≃ Fin n) (a : β ≃ Fin m) (f : α ⊕ β → γ) :
    enum ((Equiv.sumCongr e a).trans finSumFinEquiv) f =
      enum e (fun i => f (.inl i)) ++ enum a (fun j => f (.inr j)) := by
  unfold enum
  rw [List.ofFn_add]
  simp [Equiv.trans_apply]
  funext i
  change f (Sum.map _ _ (finSumFinEquiv.symm (Fin.castAdd m i))) = _
  simp

theorem enum_prod {α : Type} (f : Fin n × Fin m → α) :
    enum finProdFinEquiv f = (List.ofFn fun i => List.ofFn fun j => f (i,j)).flatten := by
  unfold enum
  rw [List.ofFn_mul]
  congr 2
  funext i
  congr 1
  funext j
  apply congrArg f
  apply finProdFinEquiv.symm_apply_eq.mpr
  exact Fin.ext (by simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm])

theorem enum_i {α : Type} (f : I n m → α) :
    enum (numI n m) f = (List.ofFn fun i => f (.inl i)) ++
    ((List.ofFn fun i => f (.inr (.inl i))) ++
      (List.ofFn fun j => List.ofFn fun k => f (.inr (.inr (j,k)))).flatten) := by
  unfold numI
  rw [enum_cast,enum_sum,enum_sum,enum_prod]
  rfl

theorem enum_v {α : Type} (f : V n m → α) :
    enum (numV n m) f = ((List.ofFn fun i => f (con i)) ++
    ((List.ofFn fun i => f (pos i)) ++ (List.ofFn fun i => f (neg i)))) ++
      (List.ofFn fun j => List.ofFn fun k => f (aux j k)).flatten := by
  unfold numV
  rw [enum_cast,enum_sum,enum_sum,enum_prod]
  have e : enum (finSumFinEquiv (m := n) (n := n))
      (fun i => f (.inl (.inr i))) =
      (List.ofFn fun i => f (pos i)) ++ (List.ofFn fun i => f (neg i)) :=
    by
      have h := enum_sum (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) (fun i => f (.inl (.inr i)))
      have hi : (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin n))).trans
          finSumFinEquiv = finSumFinEquiv := by ext i; cases i <;> rfl
      rw [hi] at h
      exact h
  rw [e]
  rfl

theorem C.fixed {k : ℕ} (a : D → Fin k → Code) (h : ∀ j, C d (fun x => a x j)) :
    C d (fun x => cat (a x)) := by
  induction k with
  | zero => simpa [cat] using C.const d []
  | succ k ih =>
    apply ((h 0).app (ih (fun x j => a x j.succ) (fun j => h j.succ))).eq
    intro x; simp [cat,List.ofFn_succ]

theorem C.suffix {α : Type} {l : D → List α} {put : α → Code} {step : Code → Code}
    (a : C d (fun x => (l x).flatMap put)) (hp : P step)
    (hl : ∀ x, (step x).length ≤ x.length) (move : ∀ v r, step (put v ++ r) = r)
    (k : N d i) : C d (fun x => ((l x).drop (i x)).flatMap put) := by
  apply (a.iter k hp hl).eq
  intro x
  suffices ∀ j (l : List α), step^[j] (l.flatMap put) = (l.drop j).flatMap put from this _ _
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro l
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      have h : step [] = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hl []))
      simpa [h] using ih []
    | cons y l => simp [move,ih]


theorem skip_list {α : Type} (put : α → Code) (step : Code → Code)
    (move : ∀ v r, step (put v ++ r) = r) (l : List α) (j : Fin l.length) :
    step^[j.val] (l.flatMap put) = put (l.get j) ++ (l.drop (j.val+1)).flatMap put := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a l ih =>
    rcases j with ⟨_|j,h⟩
    · rfl
    · rw [List.flatMap_cons,Function.iterate_succ_apply,move]
      exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩

variable {F : D → Three}

theorem nP (a : C d (fun x => encodeThree (F x))) : N d (fun x => (F x).vars) :=
  a.hd.eq (by intro x; simp [encode_eq,split_unary])
theorem mP (a : C d (fun x => encodeThree (F x))) : N d (fun x => (F x).clauses.length) :=
  a.rest.hd.eq (by intro x; simp [encode_eq,split_unary])

def record (F : Three) (j : Fin F.clauses.length) :=
  (clause F.vars).put (F.clauses.get j) ++
    (F.clauses.drop (j.val+1)).flatMap (clause F.vars).put

theorem recordP (a : C d (fun x => encodeThree (F x)))
    (j : ∀ x, Fin (F x).clauses.length) (hj : N d (fun x => (j x).val)) :
    C d (fun x => record (F x) (j x)) := by
  apply (a.rest.rest.iter hj nextP next_le).eq
  intro x
  simp only [encode_eq,split_unary]
  exact skip_list _ next clause_move _ _

def field (s : Code) (k : ℕ) := litTail^[k] (splitTime s).2

theorem field_spec (F : Three) (j : Fin F.clauses.length) (k : ℕ)
    (h : k < (F.clauses.get j).length) :
    let z := splitTime (field (record F j) k)
    z.1 = ((F.clauses.get j)[k]).1.val ∧ z.2.head?.getD false = ((F.clauses.get j)[k]).2 := by
  let l := F.clauses.get j
  let r := (F.clauses.drop (j.val+1)).flatMap (clause F.vars).put
  have atlit (l : Clause F.vars) (j : Fin l.length) :
      ∃ t, litTail^[j.val] (l.flatMap (literal F.vars).put ++ r) =
        (literal F.vars).put (l.get j) ++ t := by
    induction l with
    | nil => exact Fin.elim0 j
    | cons b l ih =>
      rcases j with ⟨_|i,h⟩
      · exact ⟨_,List.append_assoc _ _ _⟩
      · rw [List.flatMap_cons,List.append_assoc,Function.iterate_succ_apply,lit_move]
        exact ih ⟨i,Nat.lt_of_succ_lt_succ h⟩
  have recEq : record F j = unary l.length ++ (l.flatMap (literal F.vars).put ++ r) :=
    List.append_assoc _ _ _
  obtain ⟨t,ht⟩ := atlit l ⟨k,h⟩
  have he : field (record F j) k = unary (l[k]).1.val ++ (l[k]).2 :: t := by
    rw [field,recEq,split_unary]
    exact ht.trans (List.append_assoc _ _ _)
  simp only [he,split_unary]
  exact ⟨rfl,rfl⟩

theorem fieldP (a : C d u) (k : ℕ) : C d (fun x => field (u x) k) :=
  a.rest.iter (N.const _ k) litP lit_le

theorem width_record (F : Three) (j : Fin F.clauses.length) :
    (splitTime (record F j)).1 = (F.clauses.get j).length := by
  simp [record,clause,Codec.list,split_unary]


def addr (F : Three) (w : V F.vars F.clauses.length) := (numV _ _ w).val
theorem con_eq (F : Three) (k : Fin 4) : addr F (con k) = k.val := rfl
theorem pos_eq (F : Three) (i : Fin F.vars) : addr F (pos i) = 4+i.val := rfl
theorem neg_eq (F : Three) (i : Fin F.vars) : addr F (neg i) = 4+(F.vars+i.val) := rfl
theorem aux_eq (F : Three) (j : Fin F.clauses.length) (k : Fin 10) :
    addr F (aux j k) = (4+(F.vars+F.vars))+(k.val+10*j.val) := rfl

theorem addr_input (a : C d (fun x => encodeThree (F x)))
    (j : ∀ x, Fin (F x).clauses.length) (hj : N d (fun x => (j x).val)) (k : ℕ) :
    N d (fun x => addr (F x) (.inl (input ((F x).clauses.get (j x)) k))) := by
  have r := recordP a j hj
  have l := fieldP r k
  have sign := l.rest.bit
  have width := (N.const d k).lt r.hd
  apply (width.cond (sign.cond ((N.const d 4).add l.hd)
    ((N.const d 4).add ((nP a).add l.hd))) (N.const d 2)).eq
  intro x
  simp only [width_record,decide_eq_true_eq]
  split
  · rename_i h
    have ht := field_spec (F x) (j x) k h
    simp only [ht.1,ht.2,PositiveGadget.input,List.getElem?_eq_getElem h]
    generalize ((F x).clauses.get (j x))[k] = q
    rcases q with ⟨i,_|_⟩ <;> rfl
  · rename_i h
    rw [PositiveGadget.input,List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

def tripleCode (F : Three) (r : Row (V F.vars F.clauses.length)) :=
  (triple (PositiveGadget.compile F).vars).put (rename (numV _ _) r)

theorem tripleP (r : ∀ x, Row (V (F x).vars (F x).clauses.length))
    (ha : N d (fun x => addr (F x) (r x).1))
    (hb : N d (fun x => addr (F x) (r x).2.1))
    (hc : N d (fun x => addr (F x) (r x).2.2)) :
    C d (fun x => tripleCode (F x) (r x)) :=
  ha.unary.app (hb.unary.app hc.unary)

def gateRows (F : Three) (j : Fin F.clauses.length) (k : Fin 9) :=
  tripleCode F (row F.clauses.get (.inr (.inr (j,k))))

theorem gatesP (a : C d (fun x => encodeThree (F x)))
    (j : ∀ x, Fin (F x).clauses.length) (hj : N d (fun x => (j x).val)) (k : Fin 9) :
    C d (fun x => gateRows (F x) (j x) k) := by
  have w (k : Fin 10) : N d (fun x => addr (F x) (aux (j x) k)) := by
    simp only [aux_eq]
    exact ((N.const _ 4).add ((nP a).add (nP a))).add ((N.const _ _).add (hj.mulConst 10))
  have co (k : Fin 4) : N d (fun x => addr (F x) (con k)) := N.const _ _
  have inp := addr_input a j hj
  fin_cases k
  · exact tripleP (F := F) (fun x => (aux (j x) 0,aux (j x) 1,con 1)) (w 0) (w 1) (co 1)
  · exact tripleP (F := F) (fun x => (aux (j x) 1,.inl (PositiveGadget.input ((F x).clauses.get (j x)) 0),aux (j x) 2)) (w 1) (inp 0) (w 2)
  · exact tripleP (F := F) (fun x => (aux (j x) 1,.inl (PositiveGadget.input ((F x).clauses.get (j x)) 1),aux (j x) 3)) (w 1) (inp 1) (w 3)
  · exact tripleP (F := F) (fun x => (aux (j x) 2,aux (j x) 3,aux (j x) 4)) (w 2) (w 3) (w 4)
  · exact tripleP (F := F) (fun x => (aux (j x) 5,aux (j x) 6,con 1)) (w 5) (w 6) (co 1)
  · exact tripleP (F := F) (fun x => (aux (j x) 6,aux (j x) 0,aux (j x) 7)) (w 6) (w 0) (w 7)
  · exact tripleP (F := F) (fun x => (aux (j x) 6,.inl (PositiveGadget.input ((F x).clauses.get (j x)) 2),aux (j x) 8)) (w 6) (inp 2) (w 8)
  · exact tripleP (F := F) (fun x => (aux (j x) 7,aux (j x) 8,aux (j x) 9)) (w 7) (w 8) (w 9)
  · exact tripleP (F := F) (fun x => (aux (j x) 5,con 2,con 3)) (w 5) (co 2) (co 3)



def pairRow (F : Three) (i : Fin F.vars) :=
  tripleCode F (pos i,neg i,con 1)

def fixedRows (F : Three) := cat (fun i : Fin 3 => tripleCode F (constants i))

theorem fixedP : C d (fun x => fixedRows (F x)) := by
  apply C.fixed
  intro i
  have h (k : Fin 4) : N d (fun x => addr (F x) (con k)) := N.const _ _
  have t (i j k : Fin 4) := tripleP (F := F) (fun _ => (con i,con j,con k)) (h i) (h j) (h k)
  fin_cases i
  · exact t 0 1 2
  · exact t 0 1 3
  · exact t 0 2 3

theorem pairP (a : C d (fun x => encodeThree (F x)))
    (j : ∀ x, Fin (F x).vars) (hj : N d (fun x => (j x).val)) :
    C d (fun x => pairRow (F x) (j x)) := by
  exact tripleP (F := F) (fun x => (pos (j x),neg (j x),con 1))
    ((N.const d 4).add hj) ((N.const d 4).add ((nP a).add hj)) (N.const d 1)

theorem flatten2 (l : List (List Code)) :
    l.flatten.flatten = (l.map List.flatten).flatten := by
  induction l <;> simp_all

theorem emit_eq (F : Three) :
    encodePos (PositiveGadget.compile F) =
      unary (4+2*F.vars+10*F.clauses.length) ++
      (unary (3+F.vars+9*F.clauses.length) ++
        (fixedRows F ++ (cat (pairRow F) ++ cat (fun j => cat (gateRows F j))))) := by
  let G := PositiveGadget.compile F
  change unary _ ++ (unary G.clauses.length ++ G.clauses.flatMap (triple G.vars).put) = _
  have el : G.clauses.length = _ := (compile_size F).2
  rw [el,List.flatMap_def]
  change unary _ ++ (unary _ ++ (List.map _ (List.ofFn _)).flatten) = _
  erw [List.map_ofFn]
  change unary (4+2*F.vars+10*F.clauses.length) ++
    (unary (3+F.vars+9*F.clauses.length) ++
    (enum (numI F.vars F.clauses.length) (fun i => tripleCode F (row F.clauses.get i))).flatten) = _
  rw [enum_i,List.flatten_append,List.flatten_append,flatten2,List.map_ofFn]
  rfl


set_option maxHeartbeats 800000 in
theorem compileP (a : C d (fun x => encodeThree (F x))) :
    C d (fun x => encodePos (PositiveGadget.compile (F x))) := by
  have n := nP a
  have m := mP a
  have p := C.tab n (fun z => pairRow (F z.1) z.2)
    (pairP (F := fun z : Loop (fun x => (F x).vars) => F z.1) (a.lift (fun x => (F x).vars)) (fun z => z.2) (indexN d _))
  have g := C.tab m (fun z => cat (gateRows (F z.1) z.2))
    (C.fixed (fun z : Loop (fun x => (F x).clauses.length) => gateRows (F z.1) z.2)
      (fun k => gatesP (F := fun z : Loop (fun x => (F x).clauses.length) => F z.1)
        (a.lift (fun x => (F x).clauses.length)) (fun z => z.2) (indexN d _) k))
  have v := ((N.const d 4).add (n.mulConst 2)).add (m.mulConst 10)
  have l := ((N.const d 3).add n).add (m.mulConst 9)
  exact (v.unary.app (l.unary.app ((fixedP (F := F)).app (p.app g)))).eq
    (fun x => (emit_eq (F x)).symm)

theorem sourceP : P (fun x => encodeThree (source x)) := by
  apply C.total
  apply ((C.id (fun x => x)).valid.cond (C.id _) (C.const _ (encodeThree impossible))).eq
  intro x
  split
  · rename_i h
    obtain ⟨F,rfl⟩ := (valid_iff x).mp h
    simp [source]
  · rename_i h
    have hn : decodeThree x = none := by
      cases he : decodeThree x with
      | none => rfl
      | some F => exact False.elim (h ((valid_iff x).mpr ⟨F,three_canonical he⟩))
    simp [source,hn]

theorem buildP : P build := C.total (compileP (F := source) ⟨_,sourceP,fun _ => rfl⟩)


theorem reader (a : C d (fun x => encodeThree (F x)))
    (w : ∀ x, Word (F x).vars) (hw : C d (fun x => List.ofFn (w x)))
    (j : ∀ x, Fin (F x).clauses.length) (hj : N d (fun x => (j x).val)) (k : ℕ) :
    Bit d (fun x => base (w x) (PositiveGadget.input ((F x).clauses.get (j x)) k)) := by
  have r := recordP a j hj
  have l := fieldP r k
  have h := (hw.drop l.hd).bit
  apply (((N.const d k).lt r.hd).cond (l.rest.bit.cond h h.not) (Bit.const d false)).eq
  intro x
  simp only [width_record,decide_eq_true_eq]
  split
  · rename_i hk
    have ht := field_spec (F x) (j x) k hk
    simp only [ht.1,ht.2,PositiveGadget.input,List.getElem?_eq_getElem hk]
    generalize ((F x).clauses.get (j x))[k] = z
    rcases z with ⟨i,_|_⟩ <;> simp [List.head?_drop,base]
  · rename_i hk
    rw [PositiveGadget.input,List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    rfl

theorem Bit.fn3 {a b c : D → Bool} (ha : Bit d a) (hb : Bit d b) (hc : Bit d c)
    (g : Bool → Bool → Bool → Bool) : Bit d (fun x => g (a x) (b x) (c x)) := by
  let out := fun i j => hc.cond (Bit.const d (g i j true)) (Bit.const d (g i j false))
  apply (ha.cond (hb.cond (out true true) (out true false))
    (hb.cond (out false true) (out false false))).eq
  intro x
  dsimp
  cases a x <;> cases b x <;> cases c x <;> rfl


theorem C.word {k : D → ℕ} (hk : N d k) (w : ∀ x, Word (k x))
    (hw : Bit (ctx d k) (fun z => w z.1 z.2)) : C d (fun x => List.ofFn (w x)) := by
  apply (C.tab hk (fun z => [w z.1 z.2]) hw).eq
  intro x
  unfold cat
  have e : (List.ofFn fun j => [w x j]) = (List.ofFn (w x)).map (fun b => [b]) := by
    rw [List.map_ofFn]; rfl
  rw [e]
  generalize List.ofFn (w x) = l
  induction l <;> simp_all only [List.map_cons, List.flatten_cons, List.singleton_append, List.map_nil, List.flatten_nil]

theorem C.fixedWord {k : ℕ} (w : D → Word k)
    (hw : ∀ j, Bit d (fun x => w x j)) : C d (fun x => List.ofFn (w x)) := by
  apply (C.fixed (fun x j => [w x j]) hw).eq
  intro x
  unfold cat
  have e : (List.ofFn fun j => [w x j]) = (List.ofFn (w x)).map (fun b => [b]) := by
    rw [List.map_ofFn]; rfl
  rw [e]
  generalize List.ofFn (w x) = l
  induction l <;> simp_all only [List.map_cons, List.flatten_cons, List.singleton_append, List.map_nil, List.flatten_nil]

def localWord (F : Three) (w : Word F.vars) (j : Fin F.clauses.length) : Word 10 :=
  fun k => fill F.clauses.get w (aux j k)

theorem localP (a : C d (fun x => encodeThree (F x)))
    (w : ∀ x, Word (F x).vars) (hw : C d (fun x => List.ofFn (w x)))
    (j : ∀ x, Fin (F x).clauses.length) (hj : N d (fun x => (j x).val)) :
    C d (fun x => List.ofFn (localWord (F x) (w x) (j x))) := by
  apply C.fixedWord
  intro k
  have r := reader a w hw j hj
  exact (r 0).fn3 (r 1) (r 2) (fun a b c => values a b c k)

theorem extend_word (F : Three) (w : Word F.vars) :
    List.ofFn (PositiveGadget.extend F w) =
      ([true,false,false,false] ++ (List.ofFn w ++ List.ofFn (fun i => !w i))) ++
        cat (fun j => List.ofFn (localWord F w j)) := by
  exact enum_v (n := F.vars) (m := F.clauses.length) (fill F.clauses.get w)

theorem extendP (a : C d (fun x => encodeThree (F x)))
    (w : ∀ x, Word (F x).vars) (hw : C d (fun x => List.ofFn (w x))) :
    C d (fun x => List.ofFn (PositiveGadget.extend (F x) (w x))) := by
  have inv : C d (fun x => List.ofFn (fun j => !w x j)) := by
    apply C.word (nP a)
    apply (((hw.lift _).drop (indexN d _)).bit.not).eq
    intro z; simp [List.head?_drop]
  have g := C.tab (mP a) (fun z => List.ofFn (localWord (F z.1) (w z.1) z.2))
    (localP (F := fun z : Loop (fun x => (F x).clauses.length) => F z.1)
      (a.lift _) (fun z => w z.1) (hw.lift _) (fun z => z.2) (indexN d _))
  exact (((C.const d [true,false,false,false]).app (hw.app inv)).app g).eq
    (fun x => (extend_word (F x) (w x)).symm)

theorem source_bits (x : Code) (v : ThreeSol x) :
    threeWitness x v = PositiveSAT.pair x (List.ofFn (sourceEquiv x v).val) := by
  let e (o : Option Three) :
      Solutions (size := fun F : Three => F.vars) threeSat o ≃
        {w // threeSat (o.getD impossible) w} := by
    cases o with
    | some F => exact Equiv.refl _
    | none =>
      change Empty ≃ {w // threeSat impossible w}
      have h (w : {w // threeSat impossible w}) : False := by
        have := w.property [] (List.mem_cons_self ..)
        simp at this
      exact ⟨Empty.elim,fun w => (h w).elim,(fun a => nomatch a),fun w => (h w).elim⟩
  have aux (o : Option Three) (w : Solutions (size := fun F : Three => F.vars) threeSat o) :
      bits threeSat o w = List.ofFn (e o w).val := by
    cases o with
    | none => exact Empty.elim w
    | some F => rfl
  exact congrArg (PositiveSAT.pair x) (aux _ v)

theorem target_bits (G : Pos) (w : {v // posSat G v}) :
    posWitness (encodePos G) ((posEquiv G).symm w) =
    PositiveSAT.pair (encodePos G) (List.ofFn w.val) := by
  have aux (o : Option Pos) (h : o = some G) :
      bits (size := fun F : Pos => F.vars) posSat o
        ((show Solutions (size := fun F : Pos => F.vars) posSat o ≃ {v // posSat G v}
          from by rw [h]; exact Equiv.refl _).symm w) = List.ofFn w.val := by
    subst o; rfl
  exact congrArg (PositiveSAT.pair (encodePos G)) (aux _ (decodePos_encode G))


theorem pair_eq (x y : Code) : PositiveSAT.pair x y = BitPrograms.pair x y := by
  simp [PositiveSAT.pair, unary, BitPrograms.pair, List.append_assoc]

abbrev Given := Σ x, ThreeSol x
def inp (z : Given) := threeWitness z.1 z.2
def orig (z : Given) := (sourceEquiv z.1 z.2).val
def out (z : Given) := posWitness (first.run z.1) (first.equiv z.1 z.2)

theorem out_eq (z : Given) : out z = BitPrograms.pair (build z.1)
    (List.ofFn (PositiveGadget.extend (source z.1) (orig z))) :=
  (target_bits (PositiveGadget.compile (source z.1))
    (PositiveGadget.modelsEquiv (source z.1) (sourceEquiv z.1 z.2))).trans (pair_eq _ _)




theorem C.leftPair (a : C d (fun z => BitPrograms.pair (u z) (v z))) : C d u :=
  (a.seq P.fst).eq (fun _ => fst_pair _ _)

theorem C.rightPair (a : C d (fun z => BitPrograms.pair (u z) (v z))) : C d v :=
  (a.seq P.snd).eq (fun _ => snd_pair _ _)

theorem inp_eq (z : Given) : inp z = BitPrograms.pair z.1 (List.ofFn (orig z)) :=
  (source_bits _ _).trans (pair_eq _ _)

theorem sendP : C inp out := by
  have a := (C.id inp).eq inp_eq
  have hx := a.leftPair
  have hw := a.rightPair
  have h := extendP (F := fun z : Given => source z.1) (hx.seq sourceP) orig hw
  exact ((hx.seq buildP).pair h).eq (fun z => (out_eq z).symm)


def back (z : Given) := PositiveSAT.pair z.1 (out z)

theorem recover (F : Three) (w : Word F.vars) :
    ((List.ofFn (PositiveGadget.extend F w)).drop 4).take F.vars = List.ofFn w := by
  rw [extend_word]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero]
  exact List.take_left' (by simp)

theorem backP : C back inp := by
  have a := (C.id back).eq (fun z => pair_eq z.1 (out z))
  have hx := a.leftPair
  have h := (a.rightPair.eq out_eq).rightPair
  have hn := nP (F := fun z : Given => source z.1) (hx.seq sourceP)
  have hw := ((h.drop (N.const back 4)).take hn).eq
    (fun z => recover (source z.1) (orig z))
  exact (hx.pair hw).eq (fun z => (inp_eq z).symm)

end Circuit

open StrongMatching

theorem firstCost_nonempty :
    Nonempty (StageCost standard first threeWitness posWitness) := by
  obtain ⟨t, ht⟩ := Circuit.buildP.prog
  obtain ⟨f, hf, he⟩ := Circuit.sendP
  obtain ⟨u, hu⟩ := hf.prog
  exact ⟨⟨t, ht, ⟨f, u, u, hu.length, hu⟩, fun x s => he ⟨x, s⟩⟩⟩

noncomputable def firstCost : StageCost standard first threeWitness posWitness :=
  Classical.choice firstCost_nonempty

/-- Reverse witness transport with the original instance supplied. -/
theorem project_poly :
    ∃ p : StrongMatching.Program standard, ∀ x (v : PosSol (first.run x)),
      p.run (PositiveSAT.pair x (posWitness (first.run x) v)) =
        threeWitness x ((first.equiv x).symm v) := by
  obtain ⟨f, hf, he⟩ := Circuit.backP
  obtain ⟨t, ht⟩ := hf.prog
  refine ⟨⟨f, t, t, ht.length, ht⟩, ?_⟩
  intro x v
  obtain ⟨w, rfl⟩ := (first.equiv x).surjective v
  rw [Equiv.symm_apply_apply]
  exact he ⟨x, w⟩

noncomputable def cost_of_second (graph : Code → Gadget) (edges : Poly)
    (bound : ∀ x, (graph x).n ≤ edges.eval x.length)
    (second : Stage PosSol (fun x => (graph x).graph.Partition))
    {edge : WitnessCode (fun x => (graph x).graph.Partition)}
    {inst : MatchingBounds.Input → Code} {dst : OutputCode}
    (b : StageCost standard second posWitness edge)
    (c : Cost standard (numeric graph edges bound) edge inst dst) :
    Cost standard (result graph edges bound second) threeWitness inst dst :=
  (route graph edges bound second).cost firstCost b c

end TemporalFiber.PositiveSAT
