module
public import Mathlib.Data.Fintype.Sum
public import TemporalFiber.CookSimulation
public import TemporalFiber.StandardClasses
public import TemporalFiber.PanelVerifier
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.List.OfFn

@[expose] public section
namespace TemporalFiber.PanelCodec
open ComplexityClasses PanelVerifier BitPrograms

variable {n T : ℕ}

theorem value_bits (k : ℕ) : value k.bits = k := by
  induction k using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih =>
    rw [Nat.bits_append_bit _ _ h, value, ih]
    cases b <;> simp [Nat.bit]; omega

/-- Low bits first. The unary prefix measures the number of bits, not the value. -/
def field (k : ℕ) (s : Code) : Code := pair k.bits s

def readField (s : Code) : ℕ × Code :=
  let p := (unpack s).getD ([],[])
  (value p.1,p.2)

@[simp] theorem read_field (k : ℕ) (s : Code) : readField (field k s) = (k,s) := by
  simp [readField, field, value_bits]

theorem field_length (k : ℕ) (s : Code) :
    (field k s).length = 2*k.size + 1 + s.length := by
  rw [field, pair_length, Nat.size_eq_bits_len]

def array : {n : ℕ} → (Fin n → ℕ) → Code → Code
  | 0, _, s => s
  | _+1, f, s => field (f 0) (array (Fin.tail f) s)

def readArray : (n : ℕ) → Code → (Fin n → ℕ) × Code
  | 0, s => (Fin.elim0,s)
  | n+1, s =>
    let p := readField s
    let r := readArray n p.2
    (Fin.cons p.1 r.1,r.2)

@[simp] theorem read_array (f : Fin n → ℕ) (s : Code) :
    readArray n (array f s) = (f,s) := by
  induction n with
  | zero =>
    have e : Fin.elim0 = f := funext fun i => Fin.elim0 i
    simp [readArray,array,e]
  | succ n ih => simp [array,readArray,ih,Fin.cons_self_tail]

theorem array_length (f : Fin n → ℕ) (s : Code) :
    (array f s).length = n + 2*(∑ i, (f i).size) + s.length := by
  induction n with
  | zero => simp [array]
  | succ n ih =>
    rw [array,field_length,ih,Fin.sum_univ_succ]
    simp only [Fin.tail]
    omega

def body (M : Margins n T) := array M.r (array M.c (array M.d []))
def encode (M : Margins n T) := field n (field T (body M))

theorem body_bound (M : Margins n T) : n + T + (T-1) ≤ (body M).length := by
  simp only [body, array_length, List.length_nil]
  omega

theorem dimensions (M : Margins n T) : n ≤ (encode M).length ∧ T ≤ (encode M).length := by
  have := body_bound M
  rw [encode,field_length,field_length]
  omega

def instanceOf (M : Margins n T) : Instance (encode M).length :=
  ⟨n,T,M,(dimensions M).1,(dimensions M).2⟩

def readBody (n T : ℕ) (s : Code) : Margins n T :=
  let r := readArray n s
  let c := readArray T r.2
  let d := readArray (T-1) c.2
  ⟨r.1,c.1,d.1⟩

@[simp] theorem read_body (M : Margins n T) : readBody n T (body M) = M := by
  simp [readBody, body]

/-- Check bounds before iterating over any dimension. Re-encoding checks
all field lengths, high zero bits, truncation, and the end of the input. -/
def checkBody (x : Code) (n T : ℕ) (s : Code) : Option (Instance x.length) :=
  if h : n ≤ x.length ∧ T ≤ x.length ∧ n+T+(T-1) ≤ s.length then
    let M := readBody n T s
    if encode M = x then some ⟨n,T,M,h.1,h.2.1⟩ else none
  else none

def parse : Parser := fun x =>
  let a := readField x
  let b := readField a.2
  checkBody x a.1 b.1 b.2

@[simp] theorem parse_encode (M : Margins n T) :
    parse (encode M) = some (instanceOf M) := by
  have e : readField (encode M) = (n,field T (body M)) := read_field _ _
  unfold parse
  rw [e]
  dsimp only
  rw [read_field]
  dsimp only
  unfold checkBody
  rw [dite_eq_left ⟨(dimensions M).1,(dimensions M).2,body_bound M⟩,read_body,ite_eq_left rfl]
  rfl

theorem canonical {x : Code} {a : Instance x.length} (h : parse x = some a) :
    encode a.margins = x := by
  simp only [parse,checkBody] at h
  split at h
  · split at h
    · cases h
      assumption
    · contradiction
  · contradiction

theorem field_append (k : ℕ) (s r : Code) :
    field k s ++ r = field k (s ++ r) := by simp [field,pair]

theorem array_append (f : Fin n → ℕ) (s r : Code) :
    array f s ++ r = array f (s ++ r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [array,field_append,ih,array]

theorem trailing (M : Margins n T) {r : Code} (hr : r ≠ []) :
    parse (encode M ++ r) = none := by
  have eq : encode M ++ r ≠ encode M := by
    intro h
    exact hr (by simpa using congrArg List.length h)
  have e : readBody n T (body M ++ r) = M := by
    simp only [body,array_append,readBody,read_array]
  have a : readField (encode M ++ r) = (n,field T (body M ++ r)) := by
    rw [encode,field_append,field_append,read_field]
  simp only [parse,a,read_field]
  unfold checkBody
  split
  · simp [e, Ne.symm eq]
  · rfl

def panel (X : Panel n T) : Code := List.ofFn ((rows n T).symm X)

def readPanel (n T : ℕ) (w : Code) : Option (Panel n T) :=
  if h : w.length = n*T then some (rows n T (fun i => w[i.val]'(by omega))) else none

@[simp] theorem read_panel (X : Panel n T) :
    readPanel n T (panel X) = some X := by
  simp [readPanel,panel]

def observation (M : Margins n T) (X : Panel n T) := pair (encode M) (panel X)

structure Observation where
  n : ℕ
  T : ℕ
  margins : Margins n T
  observed : Panel n T

def readObservation (s : Code) : Option Observation := do
  let (x,w) ← unpack s
  let a ← parse x
  let X ← readPanel a.n a.T w
  return ⟨a.n,a.T,a.margins,X⟩

@[simp] theorem read_observation (M : Margins n T) (X : Panel n T) :
    readObservation (observation M X) = some ⟨n,T,M,X⟩ := by
  simp [readObservation,observation,instanceOf]

/-- Bounded comparison over labels occurring in the input columns. -/
def distinctLengths (M : Margins n T) : Prop :=
  ∀ b ∈ labels M, ∀ c ∈ labels M, len M b = len M c → b = c

local instance (M : Margins n T) : Decidable (Restricted M) := by
  have eq : Set.InjOn (len M) ↑(labels M) ↔ distinctLengths M := by
    constructor
    · exact fun h _ hb _ hc e => h hb hc e
    · exact fun h b hb c hc e => h b hb c hc e
  unfold Restricted
  rw [eq]
  unfold distinctLengths Function.Injective
  infer_instance

local instance (M : Margins n T) (X : Panel n T) : Decidable (realizes X M) := by
  unfold realizes
  infer_instance

def validDec (M : Margins n T) {k : ℕ} (h : n*T ≤ k) (w : Word k) :
    Decidable (valid M h w) := by
  unfold valid
  infer_instance

def testWord (x : Code) (w : Word (width.eval x.length)) : Bool :=
  match parse x with
  | none => false
  | some a => @decide _ (validDec a.margins (k := width.eval x.length) (Nat.mul_le_mul a.rows_le a.cols_le) w)

theorem testWord_iff (x : Code) (w : Word (width.eval x.length)) :
    testWord x w = true ↔ verify parse x w := by
  unfold testWord verify
  cases parse x <;> simp
  exact Iff.rfl

def check (x w : Code) : Bool :=
  if h : w.length = width.eval x.length then
    testWord x (fun i => w[i.val]'(by omega))
  else false

theorem check_iff (x w : Code) :
    check x w = true ↔ ∃ u, w = List.ofFn u ∧ verify parse x u := by
  constructor
  · intro h
    unfold check at h
    split at h
    · rename_i e
      obtain ⟨u,rfl⟩ := StandardClasses.exists_word e
      exact ⟨u,rfl,(testWord_iff x u).mp (by simpa using h)⟩
    · contradiction
  · rintro ⟨u,rfl,hu⟩
    simp [check,testWord_iff,hu]

def verifier (s : Code) : Code :=
  match unpack s with
  | none => [false]
  | some (x,w) => [check x w]

theorem verifier_correct : StandardClasses.Correct (verify parse) verifier := by
  intro x w
  simp [verifier,check_iff]

def other (s : Code) : Code :=
  match unpack s with
  | none => [false]
  | some (obs,w) =>
    match readObservation obs with
    | none => [false]
    | some a =>
      match readPanel a.n a.T w with
      | none => [false]
      | some X => [decide (Restricted a.margins ∧ realizes a.observed a.margins ∧
          realizes X a.margins ∧ X ≠ a.observed)]

theorem other_iff (M : Margins n T) (X Y : Panel n T) :
    other (pair (observation M X) (panel Y)) = [true] ↔
      Restricted M ∧ realizes X M ∧ realizes Y M ∧ different X Y := by
  simp [other,different_iff]

theorem bad_observation (obs w : Code) (h : readObservation obs = none) :
    other (pair obs w) = [false] := by simp [other,h]

theorem verify_of_program {t : Poly} (h : StandardMachine.Program verifier t) :
    StandardClasses.standard.verify (verify parse) (time t (.const 1)) := by
  refine ⟨verifier, StandardClasses.Program_mono h ?_,verifier_correct⟩
  intro s
  simp [time,Poly.eval]

theorem membership_of_program {t : Poly} (h : StandardMachine.Program verifier t) :
    SharpP StandardClasses.standard (count parse) ∧
    NP StandardClasses.standard (fun x => 0 < count parse x) :=
  membership _ _ t (.const 1) (verify_of_program h)

end TemporalFiber.PanelCodec

namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability BitPrograms

abbrev bits := (id : Code → Code)
variable {A Γ : Type} {e : A → List Γ}
abbrev Num (e : A → List Γ) (f : A → ℕ) := ComputableInPolyTime e unaryUnit f
abbrev Bin (e : A → List Γ) (f : A → Code) := ComputableInPolyTime e bits f
abbrev Flag (e : A → List Γ) (f : A → Bool) := ComputableInPolyTime e encodeBool f
abbrev ext (e : A → List Γ) := encodeProdList e unaryUnit

theorem lift [Fintype Γ] {B Δ : Type} {b : B → List Δ} {f : A → B} (h : ComputableInPolyTime e b f) :
    ComputableInPolyTime (ext e) b (fun z => f z.1) :=
  (computableInPolyTime_fst e unaryUnit).comp h

theorem idx [Fintype Γ] : Num (ext e) Prod.snd := computableInPolyTime_snd e unaryUnit

theorem constN [Fintype Γ] (k : ℕ) : Num e (fun _ => k) := computableInPolyTime_const e _ _
theorem constC [Fintype Γ] (w : Code) : Bin e (fun _ => w) := computableInPolyTime_const e _ _
theorem constB [Fintype Γ] (b : Bool) : Flag e (fun _ => b) := computableInPolyTime_const e _ _

variable {f g : A → Code} {a b : A → ℕ}

theorem len (h : Bin e f) : Num e (fun x => (f x).length) :=
  h.comp (computableInPolyTime_length bits)

theorem add (ha : Num e a) (hb : Num e b) : Num e (fun x => a x + b x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary

theorem mul (ha : Num e a) (hb : Num e b) : Num e (fun x => a x * b x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary

theorem sub (ha : Num e a) (hb : Num e b) : Num e (fun x => a x - b x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary

theorem eqN (ha : Num e a) (hb : Num e b) : Flag e (fun x => decide (a x = b x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary

theorem lt (ha : Num e a) (hb : Num e b) : Flag e (fun x => decide (a x < b x)) :=
  (ha.prodMk hb).comp computableInPolyTime_lt_unary

theorem cat (hf : Bin e f) (hg : Bin e g) : Bin e (fun x => f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

theorem atBit (hf : Bin e f) (ha : Num e a) : Flag e (fun x => (f x).getD (a x) false) :=
  (hf.prodMk ha).comp computableInPolyTime_list_getD

theorem block [Fintype Γ] (ha : Num e a) (b : Bool) : Bin e (fun x => List.replicate (a x) b) :=
  (ha.prodMk (constB b)).comp computableInPolyTime_list_replicate

theorem pairP [Fintype Γ] (hf : Bin e f) (hg : Bin e g) : Bin e (fun x => pair (f x) (g x)) :=
  cat (block (len hf) true) (cat (constC [false]) (cat hf hg))

theorem eqC [Fintype Γ] (hf : Bin e f) (hg : Bin e g) :
    Flag e (fun x => decide (f x = g x)) := by
  have he := (eqN (len hf) (len hg)).and ((len hf).forall_lt
    ((atBit (lift hf) idx).beq_bool (atBit (lift hg) idx)))
  refine he.of_eq fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h,k⟩
    apply List.ext_getElem h
    intro i hi hj
    simpa [List.getD,hi,hj] using k i hi
  · intro h
    simp [h]

def prefixOnes (w : Code) (i : ℕ) := (List.range i).all fun j => w.getD j false

theorem prefixP [Fintype Γ] (hf : Bin e f) (ha : Num e a) :
    Flag e (fun x => prefixOnes (f x) (a x)) :=
  ha.forall_lt (atBit (lift hf) idx)

theorem prefix_cons (w : Code) (b : Bool) (i : ℕ) :
    prefixOnes (b::w) (i+1) = (b && prefixOnes w i) := by
  simp [prefixOnes,List.range_succ_eq_map,List.all_map,Function.comp_def,List.getD]

def incBits (w : Code) (c : Bool) :=
  ((List.range w.length).map fun i => xor (c && prefixOnes w i) (w.getD i false)) ++
    if c && prefixOnes w w.length then [true] else []

theorem incBits_eq (w : Code) (c : Bool) : incBits w c = scanBits carry c w := by
  induction w generalizing c with
  | nil => cases c <;> rfl
  | cons b w ih =>
    change incBits (b::w) c = xor c b :: scanBits carry (c && b) w
    rw [← ih]
    simp [incBits,List.range_succ_eq_map,prefix_cons,Function.comp_def,List.getD,
      Bool.and_assoc,show prefixOnes (b::w) 0 = true from rfl]

theorem incP : Bin bits increment := by
  have h := computableInPolyTime_id bits
  have h1 := prefixP (lift h) (idx (e := bits))
  have h2 := atBit (lift h) (idx (e := bits))
  have hx := (h1.beq_bool h2).not
  have ht := (prefixP h (len h)).ite (constC [true]) (constC [])
  refine (cat ((len h).build_bool_list hx) ht).of_eq fun x => ?_
  change _ = scanBits carry true x
  rw [← incBits_eq]
  simp [incBits]
  intro a _
  cases prefixOnes x a <;> cases x[a]?.getD false <;> rfl

theorem scan_false (w : Code) : scanBits carry false w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change xor false b :: scanBits carry (false && b) w = _
    simp [ih]

theorem increment_bits (n : ℕ) : increment n.bits = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b
    · change true :: scanBits carry false n.bits = (2*n+1).bits
      rw [scan_false,Nat.bit1_bits]
    · change false :: increment n.bits = (2*n+1+1).bits
      rw [ih,show 2*n+1+1 = 2*(n+1) by omega,Nat.bit0_bits _ (by omega)]

theorem bitsP : Bin unaryUnit Nat.bits := by
  let step : (ℕ × ℕ) × Code → Code := fun z => increment z.2
  have eq (x k : ℕ) : iterUnary step (fun _ => []) x k = k.bits := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterUnary_succ,ih]; exact increment_bits k
  have hp := (computableInPolyTime_snd (ext unaryUnit) bits).comp incP
  refine ((computableInPolyTime_id unaryUnit).iterate_unary (step := step)
    (constC []) hp Polynomial.X ?_).of_eq (fun x => eq x x)
  intro x k hk
  rw [eq,Nat.size_eq_bits_len,Polynomial.eval_X]
  exact (Nat.size_le.mpr k.lt_two_pow_self).trans (by simpa using hk)

theorem fieldP [Fintype Γ] (ha : Num e a) (hf : Bin e f) : Bin e (fun x => field (a x) (f x)) :=
  pairP (ha.comp bitsP) hf

end TemporalFiber.PanelCodec.Fast


namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability BitPrograms PanelVerifier Finset
variable {A Γ : Type} {e : A → List Γ} {a b : A → ℕ} {f : A → Code}

def tally (k : ℕ) (p : ℕ → Bool) := ((List.range k).filter p).length

theorem tally_sum (k : ℕ) (p : ℕ → Bool) :
    tally k p = ∑ i : Fin k, (p i.val).toNat := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (p i).toNat)]
  unfold tally
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,sum_range_succ]
    cases hp : p k <;> simp [hp]

theorem tallyP {p : A → ℕ → Bool} (ha : Num e a)
    (hp : Flag (ext e) (fun z => p z.1 z.2)) :
    Num e (fun x => tally (a x) (p x)) := ha.count_lt hp

def cell (T : ℕ) (w : Code) (i j : ℕ) := w.getD (j + T*i) false
def rowSum (T : ℕ) (w : Code) (i : ℕ) := tally T (cell T w i)
def colSum (n T : ℕ) (w : Code) (j : ℕ) := tally n (fun i => cell T w i j)
def joint (n T : ℕ) (w : Code) (j : ℕ) :=
  tally n (fun i => cell T w i j && cell T w i (j+1))

def matrixOf (n T : ℕ) (w : Code) : Panel n T := fun i j => cell T w i j

def margins (n T : ℕ) (w : Code) : Margins n T :=
  ⟨fun i => rowSum T w i,fun j => colSum n T w j,fun j => joint n T w j⟩

theorem realizes_iff {n T : ℕ} (w : Code) (M : Margins n T) :
    realizes (matrixOf n T w) M ↔ margins n T w = M := by
  cases M
  simp [realizes,margins,weight,matrixOf,rowSum,colSum,joint,tally_sum,
    funext_iff, Boundary,left,right]

theorem matrix_panel {n T : ℕ} (X : Panel n T) : matrixOf n T (panel X) = X := by
  funext i j
  change (List.ofFn ((rows n T).symm X)).getD (finProdFinEquiv (i,j)).val false = _
  have h := (finProdFinEquiv (i,j)).isLt
  simp only [List.getD,List.getElem?_ofFn,h, ↓reduceDIte,Option.getD_some]
  exact congrFun (congrFun ((rows n T).apply_symm_apply X) i) j

variable [Fintype Γ] {i j : A → ℕ}

omit [Fintype Γ] in
theorem cellP (ht : Num e b) (hw : Bin e f) (hi : Num e i) (hj : Num e j) :
    Flag e (fun x => cell (b x) (f x) (i x) (j x)) :=
  atBit hw (add hj (mul ht hi))

theorem rowP (ht : Num e b) (hw : Bin e f) (hi : Num e i) :
    Num e (fun x => rowSum (b x) (f x) (i x)) :=
  ht.count_lt (cellP (lift ht) (lift hw) (lift hi) idx)

theorem colP (hn : Num e a) (ht : Num e b) (hw : Bin e f) (hj : Num e j) :
    Num e (fun x => colSum (a x) (b x) (f x) (j x)) :=
  hn.count_lt (cellP (lift ht) (lift hw) idx (lift hj))

theorem jointP (hn : Num e a) (ht : Num e b) (hw : Bin e f) (hj : Num e j) :
    Num e (fun x => joint (a x) (b x) (f x) (j x)) :=
  hn.count_lt ((cellP (lift ht) (lift hw) idx (lift hj)).and
    (cellP (lift ht) (lift hw) idx (add (lift hj) (constN 1))))

theorem array_flat (k : ℕ) (v : ℕ → ℕ) (s : Code) :
    array (fun i : Fin k => v i.val) s =
      (List.range k).flatMap (fun i => field (v i) []) ++ s := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.append_assoc,field_append]
    simp only [array,List.nil_append]
    exact congrArg (field (v 0)) (ih (fun i => v (i+1)))

theorem arrayP {v : A → ℕ → ℕ} (ha : Num e a)
    (hv : Num (ext e) (fun z => v z.1 z.2)) (hs : Bin e f) :
    Bin e (fun x => array (fun i : Fin (a x) => v x i.val) (f x)) := by
  exact (cat (ha.build_flatMap_bool (fieldP hv (constC []))) hs).of_eq
    (fun x => (array_flat _ (v x) _).symm)

theorem encodeP (hn : Num e a) (ht : Num e b) (hw : Bin e f) :
    Bin e (fun x => encode (margins (a x) (b x) (f x))) := by
  have hr := rowP (lift ht) (lift hw) idx
  have hc := colP (lift hn) (lift ht) (lift hw) idx
  have hd := jointP (lift hn) (lift ht) (lift hw) idx
  exact fieldP hn (fieldP ht (arrayP (v := fun x => rowSum (b x) (f x)) hn hr
    (arrayP (v := fun x => colSum (a x) (b x) (f x)) ht hc
      (arrayP (v := fun x => joint (a x) (b x) (f x)) (sub ht (constN 1)) hd (constC [])))))

end TemporalFiber.PanelCodec.Fast

namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability PanelVerifier Finset

def every (k : ℕ) (p : ℕ → Bool) := (List.range k).all p
def someIdx (k : ℕ) (p : ℕ → Bool) := (List.range k).any p

theorem every_iff (k : ℕ) (p : ℕ → Bool) :
    every k p = true ↔ ∀ i : Fin k, p i.val = true := by
  simp [every,Fin.forall_iff]

theorem some_iff (k : ℕ) (p : ℕ → Bool) :
    someIdx k p = true ↔ ∃ i : Fin k, p i.val = true := by
  simp [someIdx,Fin.exists_iff]

theorem tally_card (k : ℕ) (p : ℕ → Bool) :
    tally k p = (univ.filter fun i : Fin k => p i.val).card := by
  rw [tally_sum]
  simp [Bool.toNat]

def marked (n T : ℕ) (w : Code) (t j : ℕ) :=
  decide (j < t) && decide (joint n T w j = 0)

def same (n T : ℕ) (w : Code) (s t : ℕ) :=
  every (T-1) fun j => marked n T w s j == marked n T w t j

def widthAt (n T : ℕ) (w : Code) (t : ℕ) := tally T (same n T w t)

def fresh (n T : ℕ) (w : Code) (t : ℕ) :=
  every T fun j => !(decide (j < t) && same n T w j t)

variable {n T : ℕ}

theorem same_iff (w : Code) (s t : Fin T) :
    same n T w s t = true ↔ label (margins n T w) s = label (margins n T w) t := by
  rw [same,every_iff,Finset.ext_iff]
  apply forall_congr'
  intro j
  rw [beq_iff_eq,Bool.eq_iff_iff]
  simp only [marked,Bool.and_eq_true,decide_eq_true_eq,label,mem_filter,mem_univ,true_and]
  exact Iff.rfl

theorem width_eq (w : Code) (t : Fin T) :
    widthAt n T w t = PanelVerifier.len (margins n T w) (label (margins n T w) t) := by
  rw [widthAt,tally_card]
  simp only [PanelVerifier.len,same_iff]
  simp only [eq_comm]

theorem fresh_iff (w : Code) (t : Fin T) :
    fresh n T w t = true ↔ ∀ j : Fin T, label (margins n T w) j =
      label (margins n T w) t → t ≤ j := by
  rw [fresh,every_iff]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,decide_eq_true_eq,same_iff]
  exact forall_congr' fun j => by rw [not_and, ← Fin.lt_def]; exact
    ⟨fun h e => le_of_not_gt (fun hj => h hj e), fun h hj e => not_lt_of_ge (h e) hj⟩

theorem label_count (n T : ℕ) (w : Code) :
    tally T (fresh n T w) = (labels (margins n T w)).card := by
  rw [tally_card]
  let M := margins n T w
  apply card_bij (fun t _ => label M t)
  · exact fun t _ => mem_image_of_mem _ (mem_univ t)
  · intro i hi j hj e
    exact le_antisymm ((fresh_iff w i).mp (mem_filter.mp hi).2 j e.symm)
      ((fresh_iff w j).mp (mem_filter.mp hj).2 i e)
  · intro b hb
    obtain ⟨t,_,rfl⟩ := mem_image.mp hb
    let s := univ.filter (fun j => label M j = label M t)
    have hs : s.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have eq := (mem_filter.mp (min'_mem s hs)).2
    refine ⟨s.min' hs,mem_filter.mpr ⟨mem_univ _,(fresh_iff w _).mpr ?_⟩,eq⟩
    intro j hj
    exact min'_le s j (mem_filter.mpr ⟨mem_univ _,hj.trans eq⟩)

def restrictScan (n T : ℕ) (w : Code) :=
  (every T fun j => decide (colSum n T w j = 1)) &&
  ((every (T-1) fun j => decide (joint n T w j < 2)) &&
  ((every n fun i => decide (0 < rowSum T w i)) &&
  ((every n fun i => every n fun j =>
    !(decide (rowSum T w i = rowSum T w j)) || decide (i = j)) &&
  (decide (tally T (fresh n T w) = 2*n) &&
  ((every T fun i => every T fun j =>
    !(decide (widthAt n T w i = widthAt n T w j)) || same n T w i j) &&
  (every T fun j => every n fun i => decide (widthAt n T w j < rowSum T w i)))))))

theorem restrict_iff (n T : ℕ) (w : Code) :
    restrictScan n T w = true ↔ Restricted (margins n T w) := by
  have imp (p q : Bool) : ((!p || q) = true) ↔ (p = true → q = true) := by
    cases p <;> cases q <;> decide
  simp only [restrictScan,Bool.and_eq_true,every_iff,imp,decide_eq_true_eq,
    label_count,width_eq,same_iff, Restricted]
  apply and_congr_right; intro _
  apply and_congr
  · exact forall_congr' fun _ => Nat.lt_succ_iff
  apply and_congr_right; intro _
  apply and_congr
  · simp only [Function.Injective,← Fin.ext_iff]
    exact ⟨fun h i j => h i j,fun h i j => @h i j⟩
  apply and_congr_right; intro _
  unfold Set.InjOn labels
  simp only [Finset.mem_coe,Finset.forall_mem_image,Finset.mem_univ,forall_true_left]
  exact Iff.rfl

end TemporalFiber.PanelCodec.Fast
namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability PanelVerifier BitPrograms
variable {A Γ : Type} {e : A → List Γ} {a b i j k : A → ℕ} {f g : A → Code} [Fintype Γ]

theorem markedP (hn : Num e a) (ht : Num e b) (hw : Bin e f)
    (hi : Num e i) (hj : Num e j) :
    Flag e (fun x => marked (a x) (b x) (f x) (i x) (j x)) :=
  (lt hj hi).and (eqN (jointP hn ht hw hj) (constN 0))

theorem sameP (hn : Num e a) (ht : Num e b) (hw : Bin e f)
    (hi : Num e i) (hj : Num e j) :
    Flag e (fun x => same (a x) (b x) (f x) (i x) (j x)) :=
  (sub ht (constN 1)).forall_lt
    ((markedP (lift hn) (lift ht) (lift hw) (lift hi) idx).beq_bool
      (markedP (lift hn) (lift ht) (lift hw) (lift hj) idx))

theorem widthP (hn : Num e a) (ht : Num e b) (hw : Bin e f) (hi : Num e i) :
    Num e (fun x => widthAt (a x) (b x) (f x) (i x)) :=
  ht.count_lt (sameP (lift hn) (lift ht) (lift hw) (lift hi) idx)

theorem freshP (hn : Num e a) (ht : Num e b) (hw : Bin e f) (hi : Num e i) :
    Flag e (fun x => fresh (a x) (b x) (f x) (i x)) :=
  ht.forall_lt ((lt idx (lift hi)).and (sameP (lift hn) (lift ht) (lift hw) idx (lift hi))).not

theorem restrictP (hn : Num e a) (ht : Num e b) (hw : Bin e f) :
    Flag e (fun x => restrictScan (a x) (b x) (f x)) := by
  have n := lift hn
  have t := lift ht
  have w := lift hw
  have c := ht.forall_lt (eqN (colP n t w idx) (constN 1))
  have d := (sub ht (constN 1)).forall_lt (lt (jointP n t w idx) (constN 2))
  have r := hn.forall_lt (lt (constN 0) (rowP t w idx))
  have inj := hn.forall_lt (n.forall_lt
    ((eqN (lift (rowP t w idx)) (rowP (lift t) (lift w) idx)).not.or
      (eqN (lift (idx (e := e))) idx)))
  have size := eqN (ht.count_lt (freshP n t w idx)) (mul (constN 2) hn)
  have u := widthP n t w idx
  have dist := ht.forall_lt (t.forall_lt
    ((eqN (lift u) (widthP (lift n) (lift t) (lift w) idx)).not.or
      (sameP (lift n) (lift t) (lift w) (lift (idx (e := e))) idx)))
  have small := ht.forall_lt (n.forall_lt (lt (lift u) (rowP (lift t) (lift w) idx)))
  exact c.and (d.and (r.and (inj.and (size.and (dist.and small)))))

/-- Search only explicit dimensions. The array entries themselves are
derived from the candidate, even if the input contains huge binary fields. -/
def search (x : Code) (p : ℕ → ℕ → Bool) :=
  someIdx (x.length+1) fun n => someIdx (x.length+1) (p n)

theorem searchP {p : A → ℕ → ℕ → Bool} (hx : Bin e g)
    (hp : Flag (ext (ext e)) (fun z => p z.1.1 z.1.2 z.2)) :
    Flag e (fun x => search (g x) (p x)) := by
  have h := add (len hx) (constN 1)
  exact h.exists_lt ((lift h).exists_lt hp)

def agrees (x w : Code) (n T : ℕ) :=
  decide (encode (margins n T w) = x) && restrictScan n T w

theorem matchesP (hx : Bin e g) (hw : Bin e f) (hn : Num e a) (ht : Num e b) :
    Flag e (fun x => agrees (g x) (f x) (a x) (b x)) :=
  (eqC (encodeP hn ht hw) hx).and (restrictP hn ht hw)

end TemporalFiber.PanelCodec.Fast
namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability PanelVerifier BitPrograms
variable {A Γ : Type} {e : A → List Γ} {a b i j k : A → ℕ} {f g : A → Code} [Fintype Γ]

theorem dropP (ha : Num e a) (hf : Bin e f) : Bin e (fun x => (f x).drop (a x)) := by
  refine ((sub (len hf) ha).build_bool_list
    (atBit (lift hf) (add (lift ha) idx))).of_eq fun x => ?_
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_drop] at hj
  have h : a x + i < (f x).length := by omega
  simp [List.getD, h]

theorem takeP (ha : Num e a) (hf : Bin e f) : Bin e (fun x => (f x).take (a x)) := by
  refine ((sub (len hf) (sub (len hf) ha)).build_bool_list
    (atBit (lift hf) idx)).of_eq fun x => ?_
  apply List.ext_getElem
  · simp; omega
  intro i hi hj
  simp only [List.length_take] at hj
  have h : i < (f x).length := by omega
  simp [List.getD,h]

def testPair (s : Code) (p : Code → Code → Bool) :=
  someIdx (s.length+1) fun k =>
    let r := s.drop (k+1)
    let x := r.take k
    let w := r.drop k
    decide (pair x w = s) && p x w

theorem testPair_iff (s : Code) (p : Code → Code → Bool) :
    testPair s p = true ↔ ∃ x w, s = pair x w ∧ p x w = true := by
  rw [testPair,some_iff]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
    exact ⟨_,_,hk.1.symm,hk.2⟩
  · rintro ⟨x,w,rfl,h⟩
    refine ⟨⟨x.length,by rw [pair_length]; omega⟩,?_⟩
    have e : (pair x w).drop (x.length+1) = x ++ w := by
      let pre := List.replicate x.length true ++ [false]
      have hpre : pre.length = x.length+1 := by simp [pre]
      rw [show pair x w = pre ++ (x ++ w) by simp [pre,pair], ← hpre]
      simp
    simp [e,h]

theorem unpack_sound {s x w : Code} (h : unpack s = some (x,w)) : s = pair x w := by
  induction s generalizing x w with
  | nil => contradiction
  | cons b s ih =>
    cases b
    · simp [unpack] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · rw [unpack] at h
      cases e : unpack s with
      | none => simp [e] at h
      | some r =>
        obtain ⟨u,_|⟨v,t⟩⟩ := r
        · simp [e] at h
        · simp [e] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [ih e]
          simp [pair,List.replicate_succ]

theorem testPair_eq (s : Code) (p : Code → Code → Bool) :
    testPair s p = match unpack s with
      | none => false
      | some (x,w) => p x w := by
  apply Bool.eq_iff_iff.mpr
  rw [testPair_iff]
  constructor
  · rintro ⟨x,w,rfl,h⟩
    simp [h]
  · cases h : unpack s with
    | none => simp
    | some z => exact fun hp => ⟨z.1,z.2,unpack_sound h,hp⟩

theorem testPairP {p : Code → Code → Bool} (hs : Bin e f)
    (hp : ∀ {D Λ : Type} [Fintype Λ] {d : D → List Λ} {x w : D → Code},
      Bin d x → Bin d w → Flag d (fun z => p (x z) (w z))) :
    Flag e (fun z => testPair (f z) p) := by
  have r := dropP (add (idx (e := e)) (constN 1)) (lift hs)
  have x := takeP idx r
  have w := dropP idx r
  exact (add (len hs) (constN 1)).exists_lt
    ((eqC (pairP x w) (lift hs)).and (hp x w))

def scan (x w : Code) := decide (w.length = x.length*x.length) &&
  search x fun n T => agrees x w n T &&
    decide (w.drop (n*T) = List.replicate (w.length - n*T) false)

theorem scanP (hx : Bin e f) (hw : Bin e g) : Flag e (fun z => scan (f z) (g z)) := by
  have u := lift (lift hw)
  have n := lift (idx (e := e))
  have t := idx (e := ext e)
  have l := mul n t
  exact (eqN (len hw) (mul (len hx) (len hx))).and
    ((add (len hx) (constN 1)).exists_lt ((lift (add (len hx) (constN 1))).exists_lt
      ((matchesP (lift (lift hx)) u n t).and
        (eqC (dropP l u) (block (sub (len u) l) false)))))

end TemporalFiber.PanelCodec.Fast
namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability PanelVerifier BitPrograms
variable {n T k : ℕ}

theorem drop_cut {j : ℕ} (h : j ≤ k) (u : Word k) :
    (List.ofFn u).drop j = List.ofFn (cut h u).2 := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem matrix_cut (h : n*T ≤ k) (u : Word k) :
    matrixOf n T (List.ofFn u) = rows n T (cut h u).1 := by
  funext i j
  have hi := (finProdFinEquiv (i,j)).isLt.trans_le h
  change (List.ofFn u).getD (finProdFinEquiv (i,j)).val false = _
  simp only [List.getD,List.getElem?_ofFn,hi, ↓reduceDIte,Option.getD_some]
  rfl

theorem padding (h : n*T ≤ k) (u : Word k) :
    (List.ofFn u).drop (n*T) = List.replicate ((List.ofFn u).length-n*T) false ↔
      (cut h u).2 = fun _ => false := by
  rw [drop_cut h,List.length_ofFn,← List.ofFn_const,List.ofFn_inj]

theorem scan_sound (x : Code) (u : Word (width.eval x.length))
    (hs : scan x (List.ofFn u) = true) : verify parse x u := by
  simp only [scan,Bool.and_eq_true,search,some_iff,agrees,decide_eq_true_eq,restrict_iff] at hs
  obtain ⟨_,n,t,⟨he,hr⟩,hz⟩ := hs
  let M := margins n.val t.val (List.ofFn u)
  have hdim : (n:ℕ)*t.val ≤ width.eval x.length := Nat.mul_le_mul
    (Nat.le_of_lt_succ n.isLt) (Nat.le_of_lt_succ t.isLt)
  have hp : parse x = some ⟨n.val,t.val,M,Nat.le_of_lt_succ n.isLt,Nat.le_of_lt_succ t.isLt⟩ := by
    have aux (s : Code) (e : encode M = s) :
        ∃ a b, parse s = some ⟨n.val,t.val,M,a,b⟩ := by
      subst s
      exact ⟨_,_,parse_encode M⟩
    obtain ⟨_,_,h⟩ := aux x he
    exact h
  unfold verify
  rw [hp]
  refine ⟨hr,?_,(padding hdim u).mp hz⟩
  have r := (realizes_iff (List.ofFn u) M).mpr rfl
  rw [matrix_cut hdim] at r
  exact r

theorem scan_complete (x : Code) (u : Word (width.eval x.length))
    (h : verify parse x u) : scan x (List.ofFn u) = true := by
  unfold verify at h
  cases hp : parse x with
  | none => rw [hp] at h; contradiction
  | some a =>
    rw [hp] at h
    have hd : a.n*a.T ≤ width.eval x.length := Nat.mul_le_mul a.rows_le a.cols_le
    have he : margins a.n a.T (List.ofFn u) = a.margins := by
      rw [← realizes_iff,matrix_cut hd]
      exact h.2.1
    simp only [scan,Bool.and_eq_true,search,some_iff,agrees,decide_eq_true_eq,restrict_iff]
    refine ⟨List.length_ofFn,⟨a.n,Nat.lt_succ_of_le a.rows_le⟩,
      ⟨a.T,Nat.lt_succ_of_le a.cols_le⟩,⟨?_,?_⟩,(padding hd u).mpr h.2.2⟩
    · exact (congrArg encode he).trans (canonical hp)
    · exact he.symm ▸ h.1

theorem scan_eq (x w : Code) : scan x w = check x w := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff]
  constructor
  · intro hs
    have h : w.length = width.eval x.length := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
    obtain ⟨u,rfl⟩ := StandardClasses.exists_word h
    exact ⟨u,rfl,scan_sound x u hs⟩
  · rintro ⟨u,rfl,h⟩
    exact scan_complete x u h

theorem verifierP : Bin bits verifier := by
  have h := testPairP (p := scan) (computableInPolyTime_id bits) (fun hx hw => scanP hx hw)
  refine (h.comp computableInPolyTime_list_encodeBool_to_list).of_eq fun s => ?_
  simp only [Function.comp_apply,id_eq,testPair_eq,verifier]
  cases unpack s <;> simp [scan_eq]

end TemporalFiber.PanelCodec.Fast
namespace TemporalFiber.PanelCodec
open ComplexityClasses PanelVerifier BitPrograms StandardClasses

theorem verifier_program : ∃ t, StandardMachine.Program verifier t := by
  obtain ⟨t,_,h,_⟩ := CookSimulation.standard_map Fast.verifierP
  exact ⟨t,h⟩

theorem verify_program : ∃ t, standard.verify (verify parse) (time t (.const 1)) := by
  obtain ⟨t,h⟩ := verifier_program
  exact ⟨t,verify_of_program h⟩

theorem panel_membership :
    SharpP standard (count parse) ∧ NP standard (fun x => 0 < count parse x) := by
  obtain ⟨_,h⟩ := verifier_program
  exact membership_of_program h

end TemporalFiber.PanelCodec

namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability PanelVerifier BitPrograms
variable {A Γ : Type} {e : A → List Γ} {a b i j k : A → ℕ} {f g : A → Code} [Fintype Γ]

def comparePanels (x u w : Code) (n T : ℕ) : Bool :=
  agrees x u n T && (decide (u.length = n*T) &&
    (decide (w.length = n*T) && (decide (encode (margins n T w) = x) &&
      !(decide (w = u)))))

def alternatives (obs w : Code) :=
  testPair obs fun x u => search x (comparePanels x u w)

theorem alternativesP (ho : Bin e f) (hw : Bin e g) :
    Flag e (fun z => alternatives (f z) (g z)) := by
  have r := dropP (add (idx (e := e)) (constN 1)) (lift ho)
  have x := takeP idx r
  have u := dropP idx r
  have hx := lift (lift x)
  have hu := lift (lift u)
  have hy := lift (lift (lift hw))
  have hn := lift (idx (e := ext e))
  have ht := idx (e := ext (ext e))
  have l := mul hn ht
  have inner := (matchesP hx hu hn ht).and ((eqN (len hu) l).and
    ((eqN (len hy) l).and ((eqC (encodeP hn ht hy) hx).and (eqC hy hu).not)))
  have dim := add (len x) (constN 1)
  exact (add (len ho) (constN 1)).exists_lt ((eqC (pairP x u) (lift ho)).and
    (dim.exists_lt ((lift dim).exists_lt inner)))

variable {n T : ℕ}

theorem panel_length (X : Panel n T) : (panel X).length = n*T := List.length_ofFn

theorem panel_inj {X Y : Panel n T} : panel X = panel Y ↔ X = Y := by
  simp [panel,List.ofFn_inj]

theorem panel_of_length {w : Code} (h : w.length = n*T) :
    ∃ X : Panel n T, w = panel X := by
  obtain ⟨u,rfl⟩ := StandardClasses.exists_word h
  exact ⟨rows n T u,by simp [panel]⟩

theorem readPanel_sound {w : Code} {X : Panel n T} (h : readPanel n T w = some X) :
    w = panel X := by
  have e : w.length = n*T := by
    by_contra hn
    simp [readPanel,hn] at h
  obtain ⟨Y,rfl⟩ := panel_of_length e
  rw [read_panel] at h
  rw [Option.some.inj h]

theorem observation_sound {obs : Code} {a : Observation} (h : readObservation obs = some a) :
    obs = observation a.margins a.observed := by
  unfold readObservation at h
  cases hu : unpack obs with
  | none => simp [hu] at h
  | some z =>
    obtain ⟨x,w⟩ := z
    cases hp : parse x with
    | none => simp [hu,hp] at h
    | some d =>
      cases hw : readPanel d.n d.T w with
      | none => simp [hu,hp,hw] at h
      | some X =>
        simp [hu,hp,hw] at h
        subst a
        exact (unpack_sound hu).trans (congrArg₂ pair (canonical hp).symm (readPanel_sound hw))

theorem encode_inj {M N : Margins n T} (h : encode M = encode N) : M = N := by
  have e := congrArg (fun x => readBody n T (readField (readField x).2).2) h
  simpa [encode] using e

theorem compare_iff (x : Code) (X Y : Panel n T) :
    comparePanels x (panel X) (panel Y) n T = true ↔
      ∃ M : Margins n T, encode M = x ∧ Restricted M ∧ realizes X M ∧
        realizes Y M ∧ different X Y := by
  have eq (Z : Panel n T) (M : Margins n T) :
      realizes Z M ↔ margins n T (panel Z) = M := by
    rw [← realizes_iff,matrix_panel]
  simp only [comparePanels,agrees,Bool.and_eq_true,decide_eq_true_eq,restrict_iff,
    panel_length,true_and,Bool.not_eq_true',decide_eq_false_iff_not,panel_inj,
    different_iff,eq]
  constructor
  · rintro ⟨⟨h,r⟩,k,d⟩
    exact ⟨_,h,r,rfl,encode_inj (k.trans h.symm),d⟩
  · rintro ⟨M,h,r,e,k,d⟩
    exact ⟨⟨e.symm ▸ h,e.symm ▸ r⟩,k.symm ▸ h,d⟩

end TemporalFiber.PanelCodec.Fast
namespace TemporalFiber.PanelCodec.Fast
open ComplexityClasses Computability PanelVerifier BitPrograms

theorem alternatives_sound (s : Code) (h : testPair s alternatives = true) :
    other s = [true] := by
  rw [testPair_iff] at h
  obtain ⟨obs,w,rfl,h⟩ := h
  rw [alternatives,testPair_iff] at h
  obtain ⟨x,u,rfl,h⟩ := h
  simp only [search,some_iff] at h
  obtain ⟨n,t,h⟩ := h
  have lens := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨X,rfl⟩ := panel_of_length (n := n.val) (T := t.val)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp lens).1)
  obtain ⟨Y,rfl⟩ := panel_of_length (n := n.val) (T := t.val)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp lens).2).1)
  obtain ⟨M,he,hM⟩ := (compare_iff x X Y).mp h
  exact (congrArg (fun z => other (pair (pair z (panel X)) (panel Y))) he.symm).trans
    ((other_iff M X Y).mpr hM)

theorem alternatives_complete (s : Code) (h : other s = [true]) :
    testPair s alternatives = true := by
  cases hs : unpack s with
  | none => simp [other,hs] at h
  | some q =>
    obtain ⟨obs,w⟩ := q
    rw [unpack_sound hs] at h ⊢
    cases ho : readObservation obs with
    | none => simp [other,ho] at h
    | some a =>
      cases hw : readPanel a.n a.T w with
      | none => simp [other,ho,hw] at h
      | some Y =>
        rw [observation_sound ho,readPanel_sound hw] at h ⊢
        have hy := (other_iff a.margins a.observed Y).mp h
        rw [testPair_iff]
        refine ⟨_,_,rfl,?_⟩
        rw [alternatives,testPair_iff]
        refine ⟨encode a.margins,panel a.observed,rfl,?_⟩
        simp only [search,some_iff]
        exact ⟨⟨a.n,Nat.lt_succ_of_le (dimensions a.margins).1⟩,
          ⟨a.T,Nat.lt_succ_of_le (dimensions a.margins).2⟩,
          (compare_iff _ a.observed Y).mpr ⟨a.margins,rfl,hy⟩⟩

theorem otherP : Bin bits other := by
  have h := testPairP (p := alternatives) (computableInPolyTime_id bits)
    (fun ho hw => alternativesP ho hw)
  refine (h.comp computableInPolyTime_list_encodeBool_to_list).of_eq fun s => ?_
  change [testPair s alternatives] = other s
  have single : ∃ b, other s = [b] := by
    unfold other
    split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · split <;> exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := single
  have e : testPair s alternatives = true ↔ other s = [true] :=
    ⟨alternatives_sound s, alternatives_complete s⟩
  rw [hb] at e ⊢
  exact congrArg (fun v => [v]) (Bool.eq_iff_iff.mpr (by simpa using e))

end TemporalFiber.PanelCodec.Fast

namespace TemporalFiber.PanelCodec
open ComplexityClasses

theorem other_program : ∃ t, StandardMachine.Program other t := by
  obtain ⟨t,_,h,_⟩ := CookSimulation.standard_map Fast.otherP
  exact ⟨t,h⟩

end TemporalFiber.PanelCodec
