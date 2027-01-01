module
public import TemporalFiber.PanelCodec
public import TemporalFiber.SamplerCutoff
public import TemporalFiber.AlternativeMass
public import TemporalFiber.ThreeTrials
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section

namespace TemporalFiber.SamplerProgram
open ComplexityClasses StandardMachine BitPrograms

/-- A finite multitape controller with a write-only output. Each transition
has one fresh coin, which can be ignored. Halting depends on the state and
scanned symbols before the next coin is read. -/
structure Sampler (Q W : Type) where
  init : Q
  next : Q → Symbol → (W → Symbol) → Option (Bool → Q × Cmd × (W → Cmd) × Symbol)

variable {Q W : Type} (m : Sampler Q W)

structure State (Q W : Type) where
  q : Q
  src : StandardMachine.Tape
  work : W → StandardMachine.Tape
  out : Code

def initial (x : Code) : State Q W := ⟨m.init,input x,fun _ => blank,[]⟩

def instruction (s : State Q W) := m.next s.q s.src.head (fun i => (s.work i).head)

def stopped (s : State Q W) := (instruction m s).isNone

def advance (s : State Q W) (b : Bool) : State Q W :=
  match instruction m s with
  | none => s
  | some f =>
    let (q,a,c,o) := f b
    ⟨q,s.src.act a,fun i => (s.work i).act (c i),s.out ++ o.toList⟩

def execute (s : State Q W) (w : Code) := w.foldl (advance m) s

theorem frozen (s : State Q W) (h : stopped m s = true) (w : Code) :
    execute m s w = s := by
  have e : instruction m s = none := Option.isNone_iff_eq_none.mp h
  induction w with
  | nil => rfl
  | cons b w ih => simpa [execute,advance,e] using ih

def result (s : State Q W) := s.out ++ [stopped m s]
def simulate (x w : Code) := result m (execute m (initial m x) w)

namespace Clock
inductive Phase (Q : Type) where
  | start | mark | load | go (q : Q) | done
  deriving Fintype

abbrev Aux (W : Type) := Bool ⊕ W
def aux {α : Type} (a b : α) (f : W → α) : Aux W → α
  | .inl false => a
  | .inl true => b
  | .inr i => f i

def goR : Cmd := some (none,.right)
def goL (b : Bool) : Cmd := some (some b,.left)
def emit (o : Symbol) : Cmd := o.map fun b => (some b,.right)

def delta (q : Phase Q) (r : Bank (Aux W) Symbol) :
    Option (Phase Q × Bank (Aux W) Cmd) :=
  match q with
  | .start => some (.mark,⟨goR,none,fun _ => none⟩)
  | .mark =>
    if r.src = some true then
      some (.mark,⟨goR,none,aux (goL true) none (fun _ => none)⟩)
    else some (.load,⟨goR,none,aux goR none (fun _ => none)⟩)
  | .load =>
    if (r.aux (.inl false)).isSome then
      some (.load,⟨goR,none,aux goR (goL (r.src.getD false)) (fun _ => none)⟩)
    else some (.go m.init,⟨some (r.src,.left),none,aux none goR (fun _ => none)⟩)
  | .go q =>
    let inst := m.next q r.src (fun i => r.aux (.inr i))
    match inst, r.aux (.inl true) with
    | some f, some b =>
      let (p,a,c,o) := f b
      some (.go p,⟨a,emit o,aux none goR c⟩)
    | _, _ => some (.done,⟨none,emit (some inst.isNone),fun _ => none⟩)
  | .done => none

def machine : StandardMachine.Machine (Phase Q) (Aux W) := ⟨.start,delta m⟩

def boot (x count coins : Code) : Memory (Aux W) :=
  ⟨tape x,blank,aux (input count) (input coins) (fun _ => blank)⟩

def loading (x count coins : Code) : Memory (Aux W) :=
  ⟨tape x,blank,aux (tape count) (input coins) (fun _ => blank)⟩

def mem (s : State Q W) (w : Code) : Memory (Aux W) :=
  ⟨s.src,output s.out,aux blank (tape w) s.work⟩

theorem moveR (b : Bool) (w : Code) : (tape (b::w)).act goR = tape w := by
  cases w <;> rfl

theorem out_emit (x : Code) (o : Symbol) :
    (output x).act (emit o) = output (x ++ o.toList) := by
  cases o <;> simp [output,emit,StandardMachine.Tape.act,StandardMachine.push]

theorem back (x : Code) : (tape x).act (some ((tape x).head,.left)) = input x := by
  cases x <;> rfl

theorem act_aux (s d a b : StandardMachine.Tape) (f : W → StandardMachine.Tape)
    (i j u v : Cmd) (g : W → Cmd) :
    act ⟨s,d,aux a b f⟩ ⟨i,j,aux u v g⟩ =
      ⟨s.act i,d.act j,aux (a.act u) (b.act v) (fun w => (f w).act (g w))⟩ := by
  unfold act
  congr 1
  funext w
  rcases w with (_|_)|w <;> rfl

theorem mark (k : ℕ) (x c : Code) :
    Steps (machine m) .mark (boot (timed k x) c []) (k+1) .load
      (loading x (clock k ++ c) []) := by
  induction k generalizing c with
  | zero =>
    refine .step (q' := .load) (c := ⟨goR,none,aux goR none (fun _ => none)⟩) rfl ?_
    unfold boot
    rw [act_aux]
    cases x <;> cases c <;> exact .refl _ _
  | succ k ih =>
    rw [show timed (k+1) x = true :: timed k x by simp [timed,clock,List.replicate_succ]]
    refine .step (q' := .mark) (c := ⟨goR,none,aux (goL true) none (fun _ => none)⟩) rfl ?_
    unfold boot
    rw [act_aux]
    have e : clock (k+1) ++ c = clock k ++ true :: c := by
      simp [clock,List.replicate_succ']
    rw [e]
    have h := ih (true::c)
    cases he : timed k x <;> rw [he] at h <;> exact h

theorem load (w x c : Code) :
    Steps (machine m) .load (loading (w ++ x) (clock w.length) c) (w.length+1) (.go m.init)
      (mem (initial m x) (w.reverse ++ c)) := by
  induction w generalizing c with
  | nil =>
    refine .step (q' := .go m.init) (c := ⟨some ((tape x).head,.left),none,
      aux none goR (fun _ => none)⟩) rfl ?_
    unfold loading
    rw [act_aux]
    cases x <;> cases c <;> exact .refl _ _
  | cons b w ih =>
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,
      clock,List.replicate_succ]
    refine .step (q' := .load) (c := ⟨goR,none,aux goR (goL b) (fun _ => none)⟩) rfl ?_
    unfold loading
    rw [act_aux]
    have h := ih (b::c)
    unfold clock at h
    cases hx : w ++ x <;> cases he : List.replicate w.length true <;>
      rw [hx,he] at h <;> exact h

theorem step (s : State Q W) (w : Code) (b : Bool) (h : stopped m s ≠ true) :
    Steps (machine m) (.go s.q) (mem s (b::w)) 1 (.go (advance m s b).q)
      (mem (advance m s b) w) := by
  cases e : instruction m s with
  | none => simp [stopped,e] at h
  | some f =>
    obtain ⟨q,a,c,o,he⟩ : ∃ q a c o, f b = (q,a,c,o) := ⟨_,_,_,_,rfl⟩
    simp only [advance,e,he]
    refine .step (q' := .go q) (c := ⟨a,emit o,aux none goR c⟩) ?_ ?_
    · change m.next s.q s.src.head (fun i => (s.work i).head) = some f at e
      simp [machine,delta,mem,StandardMachine.read,Bank.map,aux,tape,e,he]
    · have eq : act (mem s (b::w)) ⟨a,emit o,aux none goR c⟩ =
          mem ⟨q,s.src.act a,fun i => (s.work i).act (c i),s.out ++ o.toList⟩ w := by
        unfold mem act
        simp only [out_emit]
        congr 1
        funext i
        rcases i with (_|_)|j
        · rfl
        · exact moveR b w
        · rfl
      rw [eq]
      exact .refl _ _

theorem finish (s : State Q W) (w : Code) (h : stopped m s = true ∨ w = []) :
    ∃ t, Steps (machine m) (.go s.q) (mem s w) 1 .done t ∧
      t.dst = output (result m s) := by
  let c : Bank (Aux W) Cmd := ⟨none,emit (some (stopped m s)),fun _ => none⟩
  refine ⟨act (mem s w) c,.step (q' := .done) (c := c) ?_ (.refl _ _),?_⟩
  · change (match instruction m s, w.head? with
      | some f, some b =>
        let (p,a,d,o) := f b
        some (Phase.go p, Bank.mk a (emit o) (aux none goR d))
      | _, _ => some (.done,c)) = _
    rcases h with h|rfl
    · rw [Option.isNone_iff_eq_none.mp h]
    · cases instruction m s <;> rfl
  · exact out_emit s.out (some (stopped m s))

theorem loop (s : State Q W) (w : Code) :
    ∃ k t, Steps (machine m) (.go s.q) (mem s w) k .done t ∧
      t.dst = output (result m (execute m s w)) ∧ k ≤ w.length+1 := by
  induction w generalizing s with
  | nil =>
    obtain ⟨t,ht,ho⟩ := finish m s [] (.inr rfl)
    exact ⟨_,t,ht,ho,le_rfl⟩
  | cons b w ih =>
    by_cases h : stopped m s = true
    · obtain ⟨t,ht,ho⟩ := finish m s (b::w) (.inl h)
      rw [frozen m s h]
      exact ⟨_,t,ht,ho,by omega⟩
    obtain ⟨k,t,ht,ho,hk⟩ := ih (advance m s b)
    exact ⟨_,t,(step m s w b h).append ht,ho,by simp; omega⟩

theorem runs (x w : Code) :
    ∃ k, Runs (machine m) (pair w.reverse x) (simulate m x w) k ∧ k ≤ 3*w.length+4 := by
  have a : Steps (machine m) .start (start (Aux W) (pair w.reverse x)) 1 .mark
      (boot (timed w.reverse.length (w.reverse ++ x)) [] []) := by
    refine .step (q' := .mark) (c := ⟨goR,none,fun _ => none⟩) rfl ?_
    have e : (fun _ : Aux W => blank) = aux (W := W) blank blank (fun _ => blank) := by
      funext i
      rcases i with (_|_)|j <;> rfl
    unfold start act
    simp only [StandardMachine.Tape.act,e]
    rw [show pair w.reverse x = timed w.reverse.length (w.reverse ++ x) by rfl]
    cases timed w.reverse.length (w.reverse ++ x) <;> exact .refl _ _
  have b := mark m w.reverse.length (w.reverse ++ x) []
  rw [List.append_nil] at b
  have d := load m w.reverse x []
  rw [List.append_nil,List.reverse_reverse] at d
  obtain ⟨k,t,ht,ho,hk⟩ := loop m (initial m x) w
  exact ⟨_,⟨_,_,((a.append b).append d).append ht,rfl,ho⟩,by simp; omega⟩

end Clock
end TemporalFiber.SamplerProgram

namespace TemporalFiber.SamplerProgram
open ComplexityClasses StandardMachine BitPrograms StandardClasses
open scoped Classical
variable {Q W : Type} [Fintype Q] [Fintype W] (m : Sampler Q W)

def capped (s : Code) := simulate m (fstCode s) (skip s)

theorem rev_poly : poly (fun x : Code => x.reverse) := by
  obtain ⟨t,_,h,_⟩ := CookSimulation.standard_map Computability.computableInPolyTime_list_reverse
  exact ⟨t,h⟩

theorem tail_poly : poly skip := ⟨_,skip_poly⟩

/-- A front end supplies a well-formed pair on every input. It copies the
reversed coin block before the input, so pushing restores forward order. -/
theorem cutoff_program : poly (capped m) := by
  have prep := poly_pair (poly_comp tail_poly rev_poly) poly_fst
  obtain ⟨p,hp⟩ := prep
  obtain ⟨t,a,ha⟩ := pipeline_sound hp
  let b : Hardware := ⟨Clock.Phase Q,Clock.Aux W,inferInstance,inferInstance,Clock.machine m⟩
  let u := (t.add (p.add (.const 2))).add (((Poly.const 3).mul p).add (.const 4))
  refine ⟨u,single_leaf ⟨a.seq b,fun s => ?_⟩⟩
  obtain ⟨i,hi,hi'⟩ := ha s
  obtain ⟨j,hj,hj'⟩ := Clock.runs m (fstCode s) (skip s)
  refine ⟨_,compose_runs hi hj,?_⟩
  have h := hp.length s
  simp only [Function.comp_apply,pair_length,List.length_reverse] at h
  simp only [Function.comp_apply,pair_length,List.length_reverse,u,Poly.eval]
  omega

def lastBit (x : Code) := x.reverse.take 1

theorem last_poly : poly lastBit :=
  poly_take (k := fun _ => 1) (poly_const (clock 1)) rev_poly

theorem init_poly : poly List.dropLast := by
  rw [← delay_eq]
  exact ⟨_,scan_poly delay⟩

def combine : Scanner Bool := ⟨false,fun q b => (q || b,none),fun q => some q⟩
def conjoin : Scanner Bool := ⟨true,fun q b => (q && b,none),fun q => some q⟩

def trial (s : Code) : Code :=
  let r := capped m s
  scanBits conjoin true (lastBit r ++ PanelCodec.other (pair (fstCode s) r.dropLast))

theorem trial_poly : poly (trial m) := by
  have h := cutoff_program m
  have v := poly_comp (poly_pair poly_fst (poly_comp h init_poly)) PanelCodec.other_program
  have u := poly_comp h last_poly
  exact poly_comp (poly_append u v)
    (show poly (scanBits conjoin true) from ⟨_,scan_poly conjoin⟩)

theorem other_bit (s : Code) : ∃ b, PanelCodec.other s = [b] := by
  unfold PanelCodec.other
  split
  · exact ⟨_,rfl⟩
  · split
    · exact ⟨_,rfl⟩
    · split <;> exact ⟨_,rfl⟩

def success (x : Code) (s : State Q W) :=
  stopped m s = true ∧ PanelCodec.other (pair x s.out) = [true]

omit [Fintype Q] [Fintype W] in
theorem trial_eq (x w : Code) :
    trial m (pair x w) = [decide (success m x (execute m (initial m x) w))] := by
  have dl (y : Code) (b : Bool) : (y ++ [b]).dropLast = y := by
    induction y with
    | nil => rfl
    | cons a y ih => cases y <;> simp_all
  simp only [trial,capped,simulate,result,fst_pair,snd_pair,lastBit,List.reverse_append,
    List.reverse_singleton,List.singleton_append,List.take_succ_cons,List.take_zero,
    dl]
  obtain ⟨b,hb⟩ := other_bit (pair x (execute m (initial m x) w).out)
  rw [hb]
  simp [scanBits,conjoin]
  apply Bool.eq_iff_iff.mpr
  simp [success,hb]

def one (q : Poly) : Test q := fun x w => success m x (execute m (initial m x) (List.ofFn w))

def triple (q : Poly) := (q.add q).add q

def three (q : Poly) (s : Code) :=
  let x := fstCode s
  let w := skip s
  let n := q.eval x.length
  let run := fun v => trial m (pair x v)
  scanBits combine false (run (w.take n) ++ run ((w.drop n).take n) ++ run (w.drop (n+n)))

set_option maxHeartbeats 900000 in
theorem three_poly (q : Poly) : poly (three m q) := by
  have hn := poly_comp poly_fst (poly_eval q)
  have h2 := poly_comp poly_fst (poly_eval (q.add q))
  have u := poly_comp (poly_pair poly_fst (poly_take hn tail_poly)) (trial_poly m)
  have v := poly_comp (poly_pair poly_fst (poly_take hn (poly_skip hn tail_poly))) (trial_poly m)
  have w := poly_comp (poly_pair poly_fst (poly_skip h2 tail_poly)) (trial_poly m)
  exact poly_comp (poly_append (poly_append u v) w)
    (show poly (scanBits combine false) from ⟨_,scan_poly combine⟩)

theorem cut_lists {a b : ℕ} (w : Word (a+b)) :
    (List.ofFn w).take a = List.ofFn (ThreeTrials.cut a b w).1 ∧
    (List.ofFn w).drop a = List.ofFn (ThreeTrials.cut a b w).2 := by
  constructor
  · apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl
  · apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
    rfl

theorem blocks_lists {n : ℕ} (w : Word (n+n+n)) :
    (List.ofFn w).take n = List.ofFn (ThreeTrials.blocks n w).1.1 ∧
    ((List.ofFn w).drop n).take n = List.ofFn (ThreeTrials.blocks n w).1.2 ∧
    (List.ofFn w).drop (n+n) = List.ofFn (ThreeTrials.blocks n w).2 := by
  obtain ⟨a,b⟩ := cut_lists (a := n+n) (b := n) w
  obtain ⟨c,d⟩ := cut_lists (a := n) (b := n) (ThreeTrials.cut (n+n) n w).1
  rw [← a,List.take_take,Nat.min_eq_left (by omega : n ≤ n+n)] at c
  rw [← a,List.drop_take,Nat.add_sub_cancel_left] at d
  exact ⟨c,d,b⟩

omit [Fintype Q] [Fintype W] in
theorem three_ok (q : Poly) (x : Code) (w : Word ((triple q).eval x.length)) :
    three m q (pair x (List.ofFn w)) = [true] ↔ ThreeTrials.accept (one m q x) w := by
  obtain ⟨a,b,c⟩ := blocks_lists (n := q.eval x.length) w
  simp only [three,fst_pair,snd_pair,trial_eq]
  simp [scanBits,combine,ThreeTrials.accept,one,or_assoc]
  erw [a,b,c]

theorem three_trial_rp (q : Poly) (L : Code → Prop)
    (yes : ∀ x, L x → Fintype.card (Word (q.eval x.length)) ≤ 4 * hits (one m q x))
    (no : ∀ x, ¬L x → ∀ w, ¬one m q x w) : RP standard L := by
  let p : Test (triple q) := fun x => ThreeTrials.accept (one m q x)
  obtain ⟨t,h⟩ := guard_poly (triple q) (three_poly m q)
  refine ⟨triple q,t,p,⟨_,h,guarded_correct (three m q) (three_ok m q)⟩,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have e : 37 * Fintype.card (Word ((triple q).eval x.length)) ≤ 64 * hits (p x) :=
      ThreeTrials.amplify (one m q x) (yes x hx)
    omega
  · intro hx
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun w => ThreeTrials.reject_all _ (no x hx) w.val w.property⟩

end TemporalFiber.SamplerProgram

namespace TemporalFiber.SamplerProgram
open MeasureTheory SamplerCutoff ComplexityClasses
open scoped Classical ENNReal

def coin : Measure Bool := Measure.uniformOfFinset Finset.univ

instance coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp [coin, Measure.uniformOfFinset_apply, ENNReal.div_self]

def fair : Measure Tape := Measure.infinitePi fun _ : ℕ => coin

instance fair_prob : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

theorem measurable_prefix (k : ℕ) : Measurable (prefixWord k) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem cylinder_mass {k : ℕ} (w : Word k) :
    fair.real {t | prefixWord k t = w} * (Fintype.card (Word k) : ℝ) = 1 := by
  let a : ℕ → Bool := fun i => if h : i < k then w ⟨i,h⟩ else false
  have e : {t | prefixWord k t = w} =
      Set.pi (↑(Finset.range k)) (fun i => {a i}) := by
    ext t
    constructor
    · intro h i hi
      have hi' := Finset.mem_range.mp hi
      change t i = a i
      simp only [a,dite_eq_left hi']
      exact congrFun (show prefixWord k t = w from h) ⟨i,hi'⟩
    · intro h
      funext i
      simpa [a,prefixWord] using (show t i.val = a i.val from
        h i.val (Finset.mem_range.mpr i.isLt))
  rw [e,Measure.real,fair,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [coin,Measure.uniformOfFinset_apply_singleton,Word]

theorem fair_prefix_count (k : ℕ) (p : Word k → Prop) :
    fair.real {t | p (prefixWord k t)} * (Fintype.card (Word k) : ℝ) =
      (Fintype.card {w // p w} : ℝ) := by
  let f := fun w : {w // p w} => {t | prefixWord k t = w.val}
  have e : {t | p (prefixWord k t)} = ⋃ w ∈ Finset.univ, f w := by
    ext t
    simp only [Finset.mem_univ,Set.iUnion_true,Set.mem_iUnion,f,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨w,h⟩ => h.symm ▸ w.property⟩
  rw [e,measureReal_biUnion_finset,Finset.sum_mul]
  · simp only [f,cylinder_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun t hi hj =>
      hij (Subtype.ext ((show prefixWord k t = i.val from hi).symm.trans hj))
  · exact fun w _ => (measurable_prefix k) (measurableSet_singleton w.val)

variable {Q W : Type} (m : Sampler Q W)

def machine (x : Code) : Machine (State Q W) :=
  ⟨initial m x,fun _ => true,fun s b => advance m s (b.getD false),success m x⟩

theorem run_eq (x : Code) (t : Tape) (k : ℕ) :
    run (machine m x) t k =
      (execute m (initial m x) (List.ofFn (prefixWord k t)),k) := by
  induction k with
  | zero => simp [run,machine,execute]
  | succ k ih =>
    rw [run,ih,List.ofFn_succ']
    simp [machine,execute,List.foldl_append,prefixWord]
    rfl

end TemporalFiber.SamplerProgram

namespace TemporalFiber.SamplerProgram
open MeasureTheory SamplerCutoff ComplexityClasses
open scoped Classical ENNReal
variable {Q W : Type} (m : Sampler Q W) (x : Code)

def stateAt (t : Tape) (k : ℕ) := (run (machine m x) t k).1
def halted (t : Tape) (k : ℕ) := stopped m (stateAt m x t k) = true
def terminates (t : Tape) := ∃ k, halted m x t k

theorem absorbed (t : Tape) {k l : ℕ} (h : halted m x t k) (le : k ≤ l) :
    stateAt m x t l = stateAt m x t k := by
  induction l, le using Nat.le_induction with
  | base => rfl
  | succ l _ ih =>
    have e : instruction m (stateAt m x t k) = none := Option.isNone_iff_eq_none.mp h
    change advance m (stateAt m x t l) (t (run (machine m x) t l).2) = _
    rw [ih]
    simp [advance,e]

theorem measurable_halted (k : ℕ) : MeasurableSet {t | halted m x t k} := by
  simp only [halted,stateAt,run_eq]
  exact (measurable_prefix k) (Set.to_countable
    {w : Word k | stopped m (execute m (initial m x) (List.ofFn w)) = true}).measurableSet

theorem measurable_terminates : MeasurableSet {t | terminates m x t} := by
  unfold terminates
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion (measurable_halted m x)

theorem exists_index (t : Tape) : ∃ k, halted m x t k ∨ ¬terminates m x t := by
  by_cases h : terminates m x t
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,.inl hk⟩
  exact ⟨0,.inr h⟩

/-- The default index on divergent runs is zero. The extended duration
below charges infinity for those runs. -/
def index (t : Tape) := Nat.find (exists_index m x t)

theorem measurable_index : Measurable (index m x) :=
  measurable_find (exists_index m x) fun k =>
    (measurable_halted m x k).union (measurable_terminates m x).compl

theorem at_index {t : Tape} (h : terminates m x t) : halted m x t (index m x t) :=
  (Nat.find_spec (exists_index m x t)).resolve_right (not_not.mpr h)

def duration (t : Tape) : ℝ≥0∞ := if terminates m x t then ↑(index m x t) else ∞

theorem measurable_duration : Measurable (duration m x) :=
  Measurable.ite (measurable_terminates m x)
    ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_index m x)) measurable_const

theorem finite_mean {P : ℕ} (h : ∫⁻ t, duration m x t ∂fair ≤ P) :
    (∀ᵐ t ∂fair, terminates m x t) ∧ Integrable (fun t => (index m x t : ℝ)) fair ∧
    (∫ t, (index m x t : ℝ) ∂fair) ≤ P := by
  have ne := (lt_of_le_of_lt h (ENNReal.natCast_lt_top P)).ne
  have hm := measurable_duration m x
  have hf := ae_lt_top hm ne
  have ht : ∀ᵐ t ∂fair, terminates m x t := by
    filter_upwards [hf] with t ht
    by_contra hn
    simp [duration,hn] at ht
  have eq : (fun t => (duration m x t).toReal) =ᵐ[fair] fun t => (index m x t : ℝ) := by
    filter_upwards [ht] with t ht
    simp [duration,ht]
  refine ⟨ht,((integrable_toReal_iff hm.aemeasurable
    (hf.mono fun _ a => a.ne)).mpr ne).congr eq,?_⟩
  rw [← integral_congr_ae eq,integral_toReal hm.aemeasurable hf]
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top P) h

def event : Set Tape := {t | terminates m x t ∧ success m x (stateAt m x t (index m x t))}

theorem event_iff (t : Tape) (k : ℕ) :
    success m x (stateAt m x t k) ↔ t ∈ event m x ∧ index m x t ≤ k := by
  constructor
  · intro h
    have ht : terminates m x t := ⟨k,h.1⟩
    have le : index m x t ≤ k := Nat.find_min' (exists_index m x t) (.inl h.1)
    rw [absorbed m x t (at_index m x ht) le] at h
    exact ⟨⟨ht,h⟩,le⟩
  · rintro ⟨⟨ht,h⟩,le⟩
    rwa [absorbed m x t (at_index m x ht) le]

end TemporalFiber.SamplerProgram

namespace TemporalFiber.SamplerProgram
open MeasureTheory SamplerCutoff ComplexityClasses StandardClasses BitPrograms
open PanelVerifier PanelCodec AlternativeMass
open scoped Classical ENNReal

variable {Q W : Type} (m : Sampler Q W) {n T : ℕ}

def solutions (M : Margins n T) := Finset.univ.filter fun X => realizes X M

def language (x : Code) := ∃ w, other (pair x w) = [true]

theorem valid_of_yes {x : Code} (h : language x) :
    ∃ (n T : ℕ) (M : Margins n T) (X : Panel n T), x = observation M X ∧
      Restricted M ∧ realizes X M ∧ 2 ≤ (solutions M).card := by
  obtain ⟨w,hw⟩ := h
  cases ho : readObservation x with
  | none => simp [other,ho] at hw
  | some a =>
    cases hy : readPanel a.n a.T w with
    | none => simp [other,ho,hy] at hw
    | some Y =>
      rw [Fast.observation_sound ho,Fast.readPanel_sound hy] at hw
      obtain ⟨hr,hx,hy',hd⟩ := (other_iff _ _ _).mp hw
      refine ⟨_,_,_,_,Fast.observation_sound ho,hr,hx,Finset.one_lt_card.mpr ?_⟩
      exact ⟨Y,by simp [solutions,hy'],a.observed,by simp [solutions,hx],
        (different_iff _ _).mp hd⟩

def law (n T : ℕ) (x : Code) (E : Set (Option (Panel n T))) :=
  fair.real {t | (if terminates m x t then
    readPanel n T (stateAt m x t (index m x t)).out else none) ∈ E}

theorem law_event (M : Margins n T) (X : Panel n T) (hr : Restricted M)
    (hx : realizes X M) :
    law m n T (observation M X) (accept (solutions M) X) =
      fair.real (event m (observation M X)) := by
  unfold law
  congr 1
  ext t
  by_cases h : terminates m (observation M X) t
  · have hs : stopped m (stateAt m (observation M X) t
        (index m (observation M X) t)) = true := at_index m _ h
    simp only [event,Set.mem_ofPred_eq,h,ite_true,success,hs,true_and]
    cases e : readPanel n T (stateAt m (observation M X) t
        (index m (observation M X) t)).out with
    | none => simp [other,e]
    | some Y =>
      rw [Fast.readPanel_sound e,other_iff]
      simp [solutions,different_iff,hr,hx]
  · simp [event,h]

theorem expected_hits (q : Poly) (x : Code)
    (hp : 0 < q.eval x.length)
    (he : ∫⁻ t, duration m x t ∂fair ≤ q.eval x.length)
    (ha : 1/2 ≤ fair.real (event m x)) :
    Fintype.card (Word (4*q.eval x.length)) ≤
      4 * hits (one m (.mul (.const 4) q) x) := by
  obtain ⟨_,hi,hb⟩ := finite_mean m x he
  have h := SamplerCutoff.quarter (machine m x) hp hi hb (event m x) ha id
    (fair_prefix_count _) (fun t => event_iff m x t _)
  have e : SamplerCutoff.test (machine m x) (k := 4*q.eval x.length) =
      one m (.mul (.const 4) q) x := by
    funext w
    unfold SamplerCutoff.test
    rw [run_eq]
    have ew : prefixWord (4*q.eval x.length)
        (fun i => if h : i < 4*q.eval x.length then w ⟨i,h⟩ else false) = w := by
      funext i
      simp [prefixWord]
    rw [ew]
    rfl
  rw [e] at h
  exact h

theorem bounded_hits (q : Poly) (x : Code)
    (hb : ∀ t, halted m x t (q.eval x.length))
    (ha : 1/4 ≤ fair.real (event m x)) :
    Fintype.card (Word (q.eval x.length)) ≤ 4 * hits (one m q x) := by
  have e : event m x = {t | one m q x (prefixWord (q.eval x.length) t)} := by
    ext t
    have h := event_iff m x t (q.eval x.length)
    have le : index m x t ≤ q.eval x.length :=
      Nat.find_min' (exists_index m x t) (.inl (hb t))
    rw [and_iff_left le] at h
    simp only [stateAt,run_eq] at h
    exact h.symm
  have h := mul_le_mul_of_nonneg_right ha
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Word (q.eval x.length))))
  rw [e,fair_prefix_count] at h
  have hr : (Fintype.card (Word (q.eval x.length)) : ℝ) ≤
      4 * (Fintype.card {w // one m q x w} : ℝ) := by linarith
  unfold hits
  exact_mod_cast hr

variable [Fintype Q] [Fintype W]

theorem expected_rp (q : Poly)
    (spec : ∀ {n T} (M : Margins n T) (X : Panel n T), Restricted M → realizes X M →
      0 < q.eval (observation M X).length ∧
      (∫⁻ t, duration m (observation M X) t ∂fair) ≤ q.eval (observation M X).length ∧
      law m n T (observation M X) = uniform (solutions M)) :
    RP standard language := by
  apply three_trial_rp m (.mul (.const 4) q)
  · intro x h
    obtain ⟨n,T,M,X,rfl,hr,hx,hc⟩ := valid_of_yes h
    obtain ⟨hp,he,hl⟩ := spec M X hr hx
    apply expected_hits m q _ hp he
    rw [← law_event m M X hr hx,hl]
    exact half _ _ (by simp [solutions,hx]) hc
  · exact fun _ h _ a => h ⟨_,a.2⟩

theorem tv_rp (q : Poly)
    (spec : ∀ {n T} (M : Margins n T) (X : Panel n T), Restricted M → realizes X M →
      (∀ t, halted m (observation M X) t (q.eval (observation M X).length)) ∧
      TVLe (law m n T (observation M X)) (uniform (solutions M)) (1/4)) :
    RP standard language := by
  apply three_trial_rp m q
  · intro x h
    obtain ⟨n,T,M,X,rfl,hr,hx,hc⟩ := valid_of_yes h
    obtain ⟨hb,hl⟩ := spec M X hr hx
    apply bounded_hits m q _ hb
    rw [← law_event m M X hr hx]
    exact AlternativeMass.quarter _ _ (by simp [solutions,hx]) hc hl
  · exact fun _ h _ a => h ⟨_,a.2⟩

end TemporalFiber.SamplerProgram
