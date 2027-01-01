module
public import TemporalFiber.StrongMatching
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section
namespace TemporalFiber.PositiveSAT
open ComplexityClasses StrongMatching
variable {α β : Type} {n : ℕ}

structure Codec (α : Type) where
  put : α → Code
  read : Code → Option (α × Code)
  round : ∀ a r, read (put a ++ r) = some (a,r)

def unary (k : ℕ) : Code := List.replicate k true ++ [false]

def readNat : Code → Option (ℕ × Code)
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => (readNat xs).map fun p => (p.1+1,p.2)

@[simp] theorem readNat_unary (k : ℕ) (r : Code) :
    readNat (unary k ++ r) = some (k,r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change readNat (true :: (unary k ++ r)) = _
    rw [readNat, ih]; rfl

def index (n : ℕ) : Codec (Fin n) where
  put i := unary i.val
  read xs := (readNat xs).bind fun p =>
    if h : p.1 < n then some (⟨p.1,h⟩,p.2) else none
  round i r := by simp

def bit : Codec Bool where
  put b := [b]
  read xs := match xs with
    | [] => none
    | b::ys => some (b,ys)
  round _ _ := rfl

def Codec.prod (a : Codec α) (b : Codec β) : Codec (α × β) where
  put p := a.put p.1 ++ b.put p.2
  read xs := (a.read xs).bind fun p =>
    (b.read p.2).map fun q => ((p.1,q.1),q.2)
  round p r := by simp [a.round,b.round]

def readMany (a : Codec α) : ℕ → Code → Option (List α × Code)
  | 0, xs => some ([],xs)
  | k+1, xs => (a.read xs).bind fun p =>
    (readMany a k p.2).map fun q => (p.1::q.1,q.2)

theorem many_round (a : Codec α) (l : List α) (r : Code) :
    readMany a l.length (l.flatMap a.put ++ r) = some (l,r) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [readMany,a.round,ih]

def Codec.list (a : Codec α) : Codec (List α) where
  put l := unary l.length ++ l.flatMap a.put
  read xs := (readNat xs).bind fun p => readMany a p.1 p.2
  round l r := by simp [many_round]

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := List (Lit n)
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

def clause (n : ℕ) := ((index n).prod bit).list
def triple (n : ℕ) := (index n).prod ((index n).prod (index n))

def names (t : Triple n) : Finset (Fin n) := {t.1,t.2.1,t.2.2}
def ThreeOK (cs : List (Clause n)) := ∀ c ∈ cs, c.length ≤ 3
def PosOK (cs : List (Triple n)) :=
  cs ≠ [] ∧ (∀ i : Fin n, ∃ c ∈ cs, i ∈ names c) ∧
  (∀ c ∈ cs, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2) ∧
  (cs.map names).Nodup

instance (cs : List (Clause n)) : Decidable (ThreeOK cs) := by unfold ThreeOK; infer_instance
instance (cs : List (Triple n)) : Decidable (PosOK cs) := by unfold PosOK; infer_instance

structure Formula {C : ℕ → Type} (ok : ∀ {n}, List (C n) → Prop) where
  vars : ℕ
  clauses : List (C vars)
  valid : ok clauses

abbrev Three := Formula (C := Clause) ThreeOK
abbrev Pos := Formula (C := Triple) PosOK

variable {C : ℕ → Type} {ok : ∀ {n}, List (C n) → Prop}

def formula (c : ∀ n, Codec (C n)) [∀ n (l : List (C n)), Decidable (ok l)] :
    Codec (Formula (C := C) (@ok)) where
  put F := unary F.vars ++ (c F.vars).list.put F.clauses
  read xs := (readNat xs).bind fun p =>
    ((c p.1).list.read p.2).bind fun q =>
      if h : ok q.1 then some (⟨p.1,q.1,h⟩,q.2) else none
  round F r := by
    rw [List.append_assoc, readNat_unary]
    simp only [Option.bind_some, Codec.round]
    simp [F.valid]

def Codec.decode (a : Codec α) (xs : Code) : Option α :=
  (a.read xs).bind fun p =>
    if p.2 = [] ∧ a.put p.1 = xs then some p.1 else none

theorem Codec.decode_put (a : Codec α) (x : α) : a.decode (a.put x) = some x := by
  have h := a.round x []
  rw [List.append_nil] at h
  simp [decode,h]

theorem Codec.canonical (a : Codec α) {xs : Code} {x : α}
    (h : a.decode xs = some x) : a.put x = xs := by
  unfold decode at h
  cases he : a.read xs with
  | none => simp [he] at h
  | some p =>
    rw [he] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hp
      cases h
      exact hp.2
    · contradiction

def encodeThree : Three → Code := (formula (ok := @ThreeOK) clause).put
def encodePos : Pos → Code := (formula (ok := @PosOK) triple).put
def decodeThree : Code → Option Three := (formula (ok := @ThreeOK) clause).decode
def decodePos : Code → Option Pos := (formula (ok := @PosOK) triple).decode

@[simp] theorem decodeThree_encode (F : Three) :
    decodeThree (encodeThree F) = some F := Codec.decode_put _ F
@[simp] theorem decodePos_encode (F : Pos) :
    decodePos (encodePos F) = some F := Codec.decode_put _ F


theorem Codec.trailing (a : Codec α) (x : α) {r : Code} (hr : r ≠ []) :
    a.decode (a.put x ++ r) = none := by simp [decode,a.round,hr]

theorem three_canonical {x : Code} {F : Three} (h : decodeThree x = some F) :
    encodeThree F = x := (formula (ok := @ThreeOK) clause).canonical h
theorem pos_canonical {x : Code} {F : Pos} (h : decodePos x = some F) :
    encodePos F = x := (formula (ok := @PosOK) triple).canonical h

def threeSat (F : Three) (v : Word F.vars) : Prop :=
  ∀ c ∈ F.clauses, ∃ l ∈ c, v l.1 = l.2

def posSat (F : Pos) (v : Word F.vars) : Prop :=
  ∀ c ∈ F.clauses, (v c.1).toNat + (v c.2.1).toNat + (v c.2.2).toNat = 1

variable {A : Type} {size : A → ℕ} (sat : ∀ a : A, Word (size a) → Prop)

def Solutions : Option A → Type
  | none => Empty
  | some a => {v : Word (size a) // sat a v}

instance (o : Option A) : Finite (Solutions sat o) := by
  cases o <;> simp only [Solutions] <;> infer_instance

def bits : ∀ o, Solutions sat o → Code
  | none, x => nomatch x
  | some _, v => List.ofFn v.val

def pair (x w : Code) := unary x.length ++ x ++ w

def unpair (s : Code) : Option (Code × Code) := (readNat s).bind fun p =>
  if p.1 ≤ p.2.length then some (p.2.take p.1,p.2.drop p.1) else none

@[simp] theorem unpair_pair (x w : Code) : unpair (pair x w) = some (x,w) := by
  simp [unpair,pair]

def ThreeSol (x : Code) := Solutions (size := fun F : Three => F.vars) threeSat (decodeThree x)
def PosSol (x : Code) := Solutions (size := fun F : Pos => F.vars) posSat (decodePos x)

instance (x : Code) : Finite (ThreeSol x) := by unfold ThreeSol; infer_instance
instance (x : Code) : Finite (PosSol x) := by unfold PosSol; infer_instance

def threeEquiv (F : Three) : ThreeSol (encodeThree F) ≃ {v // threeSat F v} := by
  unfold ThreeSol
  rw [decodeThree_encode]
  exact Equiv.refl _
def posEquiv (F : Pos) : PosSol (encodePos F) ≃ {v // posSat F v} := by
  unfold PosSol
  rw [decodePos_encode]
  exact Equiv.refl _

theorem invalidThree {x : Code} (h : decodeThree x = none) : IsEmpty (ThreeSol x) := by
  unfold ThreeSol
  rw [h]
  exact inferInstanceAs (IsEmpty Empty)
theorem invalidPos {x : Code} (h : decodePos x = none) : IsEmpty (PosSol x) := by
  unfold PosSol
  rw [h]
  exact inferInstanceAs (IsEmpty Empty)

def threeWitness : WitnessCode ThreeSol := fun x v =>
  pair x (bits (size := fun F : Three => F.vars) threeSat (decodeThree x) v)
def posWitness : WitnessCode PosSol := fun x v =>
  pair x (bits (size := fun F : Pos => F.vars) posSat (decodePos x) v)


instance (F : Three) (v : Word F.vars) : Decidable (threeSat F v) := by
  unfold threeSat; infer_instance
instance (F : Pos) (v : Word F.vars) : Decidable (posSat F v) := by
  unfold posSat; infer_instance

variable [∀ a v, Decidable (sat a v)]

def restore : ∀ o, Code → Option (Solutions sat o)
  | none, _ => none
  | some a, w =>
    if h : w.length = size a then
      let v : Word (size a) := fun i => w.get ⟨i.val, by omega⟩
      if hv : sat a v then some ⟨v,hv⟩ else none
    else none

theorem restore_bits (o : Option A) (v : Solutions sat o) :
    restore sat o (bits sat o v) = some v := by
  cases o with
  | none => exact Empty.elim v
  | some a =>
    change {w // sat a w} at v
    change restore sat (some a) (List.ofFn v.val) = some v
    rw [restore, dite_eq_left (List.length_ofFn)]
    have he : (fun i : Fin (size a) => (List.ofFn v.val).get
        ⟨i.val,by simp⟩) = v.val := by funext i; simp
    simp only [he, dite_eq_left v.property]
    rfl

def parseWitness (d : Code → Option A) (s : Code) :
    Option (Σ x, Solutions sat (d x)) :=
  (unpair s).bind fun p => (restore sat (d p.1) p.2).map fun v => ⟨p.1,v⟩

theorem witness_round (d : Code → Option A) (x : Code) (v : Solutions sat (d x)) :
    parseWitness sat d (pair x (bits sat _ v)) = some ⟨x,v⟩ := by
  simp [parseWitness, restore_bits]

def readThreeWitness : Code → Option (Σ x, ThreeSol x) :=
  parseWitness (size := fun F : Three => F.vars) threeSat decodeThree
def readPosWitness : Code → Option (Σ x, PosSol x) :=
  parseWitness (size := fun F : Pos => F.vars) posSat decodePos

theorem three_round (x : Code) (v : ThreeSol x) :
    readThreeWitness (threeWitness x v) = some ⟨x,v⟩ :=
  witness_round (size := fun F : Three => F.vars) threeSat decodeThree x v

theorem pos_round (x : Code) (v : PosSol x) :
    readPosWitness (posWitness x v) = some ⟨x,v⟩ :=
  witness_round (size := fun F : Pos => F.vars) posSat decodePos x v


theorem flat_bound (l : List α) (f : α → Code) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

@[simp] theorem unary_length (k : ℕ) : (unary k).length = k+1 := by simp [unary]

theorem clause_length (c : Clause n) (h : c.length ≤ 3) :
    ((clause n).put c).length ≤ 4 + 3*(n+1) := by
  have he := flat_bound c ((index n).prod bit).put (n+1) (by
    intro l _
    simp [Codec.prod,index,bit])
  have hm := Nat.mul_le_mul_right (n+1) h
  change (unary c.length ++ c.flatMap ((index n).prod bit).put).length ≤ _
  rw [List.length_append,unary_length]
  omega

theorem triple_length (c : Triple n) : ((triple n).put c).length ≤ 3*n := by
  simp [triple,Codec.prod,index]
  omega

theorem three_length (F : Three) :
    let n := F.vars
    let m := F.clauses.length
    n+m+2 ≤ (encodeThree F).length ∧
    (encodeThree F).length ≤ n+m+2 + m*(4+3*(n+1)) := by
  have he := flat_bound F.clauses (clause F.vars).put (4+3*(F.vars+1))
    (fun c hc => clause_length c (F.valid c hc))
  simp only [encodeThree,formula,Codec.list,List.length_append,unary_length]
  omega

theorem pos_length (F : Pos) :
    let n := F.vars
    let m := F.clauses.length
    n+m+2 ≤ (encodePos F).length ∧
    (encodePos F).length ≤ n+m+2 + 3*m*n := by
  have he := flat_bound F.clauses (triple F.vars).put (3*F.vars)
    (fun c _ => triple_length c)
  rw [← Nat.mul_assoc, Nat.mul_comm F.clauses.length 3] at he
  simp only [encodePos,formula,Codec.list,List.length_append,unary_length]
  omega


theorem three_bounds {x : Code} {F : Three} (h : decodeThree x = some F) :
    F.vars ≤ x.length ∧ F.clauses.length ≤ x.length := by
  rw [← three_canonical h]
  have := (three_length F).1
  omega

theorem pos_bounds {x : Code} {F : Pos} (h : decodePos x = some F) :
    F.vars ≤ x.length ∧ F.clauses.length ≤ x.length := by
  rw [← pos_canonical h]
  have := (pos_length F).1
  omega


theorem three_trailing (F : Three) {r : Code} (hr : r ≠ []) :
    decodeThree (encodeThree F ++ r) = none :=
  (formula (ok := @ThreeOK) clause).trailing F hr

theorem pos_trailing (F : Pos) {r : Code} (hr : r ≠ []) :
    decodePos (encodePos F ++ r) = none :=
  (formula (ok := @PosOK) triple).trailing F hr

-- An unused variable, an empty clause, and an out-of-range literal.
example : decodeThree [true,false,false] = some ⟨1,[],by decide⟩ := by rfl
example : decodeThree [false,true,false,false] = some ⟨0,[[]],by decide⟩ := by rfl
example : decodeThree [false,true,false,true,false,false,true] = none := by rfl

-- Positive clauses are compared as sets, including reordered duplicates.
example : ¬ PosOK (n := 3) [(0,1,2),(2,0,1)] := by decide
example : PosOK (n := 3) [(0,1,2)] := by decide

end TemporalFiber.PositiveSAT
