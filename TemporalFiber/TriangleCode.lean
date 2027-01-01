module
public import TemporalFiber.StrongMatching

@[expose] public section
namespace TemporalFiber.TriangleCode
open ComplexityClasses StrongMatching TriangleNumbers

def unary : ℕ → Code
  | 0 => [false]
  | n+1 => true :: unary n

def readNat : Code → ℕ × Code
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => let p := readNat xs; (p.1+1, p.2)

@[simp] theorem read_unary (n : ℕ) (xs : Code) :
    readNat (unary n ++ xs) = (n,xs) := by
  induction n <;> simp_all [unary, readNat]

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n+1 := by
  induction n <;> simp_all [unary]

variable {a b n : ℕ}
abbrev Rows (a b n : ℕ) := Fin n → Fin a × Fin b

def rows : {n : ℕ} → Rows a b n → Code
  | 0, _ => []
  | _+1, f => unary (f 0).1.val ++ unary (f 0).2.val ++ rows (Fin.tail f)

def readRows (a b : ℕ) : (n : ℕ) → Code → Option (Rows a b n × Code)
  | 0, xs => some (Fin.elim0, xs)
  | n+1, xs => do
    let (i,ys) := readNat xs
    let (j,zs) := readNat ys
    if h : i < a ∧ j < b then
      let (f,rest) ← readRows a b n zs
      return (Fin.cons (⟨i,h.1⟩,⟨j,h.2⟩) f, rest)
    else none

@[simp] theorem read_rows (f : Rows a b n) (xs : Code) :
    readRows a b n (rows f ++ xs) = some (f,xs) := by
  induction n with
  | zero => have : Fin.elim0 = f := funext fun i => Fin.elim0 i
            simp [readRows, rows, this]
  | succ n ih => simp [rows, readRows, ih, Fin.cons_self_tail]

theorem rows_length (f : Rows a b n) : (rows f).length ≤ n*(a+b) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    have := ih (Fin.tail f)
    simp only [rows, List.length_append, unary_length, Nat.succ_mul]
    omega

def encode (D : Gadget) : Code :=
  unary D.u ++ unary D.v ++ unary D.w ++ unary D.n ++
    rows D.graph.X ++ rows D.graph.Y ++ rows D.graph.Z

theorem dims (D : Gadget) : D.u ≤ D.n ∧ D.v ≤ D.n ∧ D.w ≤ D.n := by
  have h := D.graph.base_bound D.balanced D.covered
  unfold Graph.base at h
  omega

theorem encode_length (D : Gadget) :
    (encode D).length ≤ 4*(D.n+1) + 6*(D.n*D.n) := by
  obtain ⟨hu,hv,hw⟩ := dims D
  have bound {a b : ℕ} (f : Rows a b D.n) (ha : a ≤ D.n) (hb : b ≤ D.n) :=
    (rows_length f).trans (Nat.mul_le_mul_left D.n (Nat.add_le_add ha hb))
  have x := bound D.graph.X hu hw
  have y := bound D.graph.Y hv hw
  have z := bound D.graph.Z hu hv
  simp only [Nat.mul_add] at x y z
  simp only [encode, List.length_append, unary_length]
  omega

def single : Gadget :=
  ⟨1,1,1,1, ⟨fun _ => (0,0), fun _ => (0,0), fun _ => (0,0),
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _⟩, by decide, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => ⟨0, Subsingleton.elim _ _⟩,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

instance {u v w : ℕ} (G : Graph u v w n n n) : Decidable G.balance := by
  unfold Graph.balance Balanced
  infer_instance

instance {u v w : ℕ} (G : Graph u v w n n n) : Decidable G.covered := by
  unfold Graph.covered Function.Surjective
  infer_instance

def parse (xs : Code) : Option Gadget := do
  let (u,s) := readNat xs
  let (v,t) := readNat s
  let (w,r) := readNat t
  let (n,d) := readNat r
  let (X,e) ← readRows u w n d
  let (Y,f) ← readRows v w n e
  let (Z,_) ← readRows u v n f
  if h : Function.Injective X ∧ Function.Injective Y ∧ Function.Injective Z then
    let G : Graph u v w n n n := ⟨X,Y,Z,h.1,h.2.1,h.2.2⟩
    if k : 0 < n ∧ G.balance ∧ G.covered then
      return ⟨u,v,w,n,G,k.1,k.2.1,k.2.2⟩
    else none
  else none

@[simp] theorem read_rows_end (f : Rows a b n) :
    readRows a b n (rows f) = some (f,[]) := by simpa using read_rows f []

private theorem bindSome {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

theorem parse_encode (D : Gadget) : parse (encode D) = some D := by
  unfold encode
  simp only [List.append_assoc]
  unfold parse
  rw [read_unary]
  dsimp only
  rw [read_unary]
  dsimp only
  rw [read_unary]
  dsimp only
  rw [read_unary]
  simp only [read_rows, read_rows_end, bindSome]
  rw [dite_eq_left ⟨D.graph.sx, D.graph.sy, D.graph.sz⟩]
  rw [dite_eq_left ⟨D.positive, D.balanced, D.covered⟩]
  rfl

/-- Re-encoding rejects truncated unary fields and trailing bits. -/
def decode (xs : Code) : Gadget :=
  let D := (parse xs).getD single
  if encode D = xs then D else single

@[simp] theorem decode_encode (D : Gadget) : decode (encode D) = D := by
  simp [decode, parse_encode]

theorem decode_invalid (xs : Code) (h : ∀ D, encode D ≠ xs) : decode xs = single := by
  simp [decode, h]

theorem decode_bound (xs : Code) : (decode xs).n ≤ xs.length + 1 := by
  by_cases h : ∃ D, encode D = xs
  · obtain ⟨D,rfl⟩ := h
    rw [decode_encode]
    simp only [encode, List.length_append, unary_length]
    omega
  · rw [decode_invalid xs (not_exists.mp h)]
    exact Nat.succ_le_succ (Nat.zero_le _)

def edges : Poly := .add .size (.const 1)
abbrev Part (x : Code) := (decode x).graph.Partition
def numeric : Spec Part := StrongMatching.numeric decode edges decode_bound

def route {S T : Code → Type} (first : Stage S T) (second : Stage T Part) : Route S T :=
  ⟨decode, edges, decode_bound, first, second⟩

def pair (x w : Code) : Code := unary x.length ++ x ++ w
def unpair (s : Code) : Code × Code :=
  let (k,t) := readNat s
  (t.take k,t.drop k)

@[simp] theorem unpair_pair (x w : Code) : unpair (pair x w) = (x,w) := by
  simp [pair, unpair]

def partWitness : WitnessCode Part := fun x p =>
  pair x (rows fun i => (p.val.1 i, p.val.2 i))

local instance (f : Fin n → Fin n) : Decidable (Function.Bijective f) := by
  unfold Function.Bijective Function.Surjective
  infer_instance

local instance {u v w : ℕ} (G : Graph u v w n n n) (i j k : Fin n) :
    Decidable (G.triangle i j k) := by
  unfold Graph.triangle
  infer_instance

noncomputable def readPart (x w : Code) : Option (Part x) := do
  let (f,_) ← readRows (decode x).n (decode x).n (decode x).n w
  let y := fun i => (f i).1
  let z := fun i => (f i).2
  if h : Function.Bijective y ∧ Function.Bijective z ∧
      ∀ i, (decode x).graph.triangle i (y i) (z i) then
    return ⟨(Equiv.ofBijective y h.1, Equiv.ofBijective z h.2.1), h.2.2⟩
  else none

theorem readPart_rows (x : Code) (p : Part x) :
    readPart x (rows fun i => (p.val.1 i, p.val.2 i)) = some p := by
  unfold readPart
  rw [read_rows_end, bindSome]
  dsimp only
  rw [dite_eq_left ⟨p.val.1.bijective, p.val.2.bijective, p.property⟩]
  apply congrArg some
  apply Subtype.ext
  exact Prod.ext (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)

noncomputable def decodePart (s : Code) : Option (Σ x, Part x) := do
  let (x,w) := unpair s
  let p ← readPart x w
  if partWitness x p = s then return ⟨x,p⟩ else none

@[simp] theorem decode_partWitness (x : Code) (p : Part x) :
    decodePart (partWitness x p) = some ⟨x,p⟩ := by
  unfold decodePart partWitness
  rw [unpair_pair]
  dsimp only
  rw [readPart_rows, bindSome, ite_eq_left rfl]
  rfl

end TemporalFiber.TriangleCode
