module
public import TemporalFiber.StandardClasses
public import TemporalFiber.TriangleCode

@[expose] public section
namespace TemporalFiber.NumericProgram
open ComplexityClasses MatchingBounds StrongMatching
open TriangleCode (decode Part unary readNat rows)

/-- Counts include the fallback gadget for malformed strings. -/
theorem numeric_decode_count (x : Code) :
    Nat.card (decode x).graph.Partition = Nat.card (decode x).raw.normalize.Sol :=
  Nat.card_congr (decode x).solutions

def column : {n : ℕ} → (Fin n → ℕ) → Code
  | 0, _ => []
  | _+1, f => unary (f 0) ++ column (fun i => f i.succ)

def readColumn : (n : ℕ) → Code → (Fin n → ℕ) × Code
  | 0, s => (Fin.elim0,s)
  | n+1, s =>
    let (k,t) := readNat s
    let (f,u) := readColumn n t
    (Fin.cons k f,u)

@[simp] theorem read_column {n : ℕ} (f : Fin n → ℕ) (s : Code) :
    readColumn n (column f ++ s) = (f,s) := by
  induction n with
  | zero => simp [readColumn,column,Subsingleton.elim (Fin.elim0 : Fin 0 → ℕ) f]
  | succ n ih =>
    simp only [column,List.append_assoc,readColumn,TriangleCode.read_unary,ih]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

/-- Unary target and three columns in the original edge order. -/
def inst (d : Input) : Code :=
  unary d.B ++ unary d.n ++ column d.X ++ column d.Y ++ column d.Z

def readInst (s : Code) : Input × Code :=
  let b := readNat s
  let n := readNat b.2
  let x := readColumn n.1 n.2
  let y := readColumn n.1 x.2
  let z := readColumn n.1 y.2
  (⟨n.1,x.1,y.1,z.1,b.1⟩,z.2)

@[simp] theorem read_inst (d : Input) (s : Code) :
    readInst (inst d ++ s) = (d,s) := by
  simp only [inst,List.append_assoc]
  unfold readInst
  rw [TriangleCode.read_unary]
  dsimp only
  rw [TriangleCode.read_unary,read_column,read_column,read_column]

def witness : OutputCode := fun d p =>
  TriangleCode.pair (inst d) (rows fun i => (p.val.1 i,p.val.2 i))

theorem column_bound {n b : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i < b) :
    (column f).length ≤ n*b := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    have := h 0
    rw [column,List.length_append,TriangleCode.unary_length,Nat.succ_mul]
    omega

def instSize (n b : Poly) : Poly :=
  ((b.add n).add (.const 2)).add ((.const 3 : Poly).mul (n.mul b))

theorem inst_bound {S : Code → Type} (g : Spec S) (x : Code) :
    (inst (g.out x)).length ≤ (instSize g.rows g.target).eval x.length := by
  have hn := g.row_bound x
  have hb := g.target_bound x
  have ht := Nat.mul_le_mul_right (g.target.eval x.length) hn
  have hx := (column_bound (g.out x).X (fun i => (g.values x i).1)).trans ht
  have hy := (column_bound (g.out x).Y (fun i => (g.values x i).2.1)).trans ht
  have hz := (column_bound (g.out x).Z (fun i => (g.values x i).2.2)).trans ht
  simp only [inst,List.length_append,TriangleCode.unary_length,instSize,Poly.eval]
  omega

def witnessSize (n b : Poly) : Poly :=
  (((instSize n b).mul (.const 2)).add (.const 1)).add (n.mul (n.add n))

theorem witness_bound {S : Code → Type} (g : Spec S) (x : Code) (p : (g.out x).Sol) :
    (witness (g.out x) p).length ≤ (witnessSize g.rows g.target).eval x.length := by
  have hi := inst_bound g x
  have hn := g.row_bound x
  have hr := (TriangleCode.rows_length (fun i => (p.val.1 i,p.val.2 i))).trans
    (Nat.mul_le_mul hn (Nat.add_le_add hn hn))
  simp only [witness,TriangleCode.pair,List.length_append,TriangleCode.unary_length,
    witnessSize,Poly.eval]
  omega

open StandardClasses BitPrograms

theorem pair_eq (x w : Code) : TriangleCode.pair x w = pair x w := by
  have h (n : ℕ) : unary n = List.replicate n true ++ [false] := by
    induction n <;> simp_all [unary,List.replicate_succ]
  simp [TriangleCode.pair,pair,h,List.append_assoc]

def indices (d : Input) (p : d.Sol) : Code := rows fun i => (p.val.1 i,p.val.2 i)

/-- A singleton partition uses two zero indices. Every larger partition
has at least four delimiters, even before counting the index bits. -/
theorem short_iff {n : ℕ} (y z : Equiv.Perm (Fin n)) :
    (rows (fun i => (y i,z i))).length < 3 ↔ n < 2 := by
  match n with
  | 0 => simp [rows]
  | 1 =>
    simp [rows]
  | n+2 =>
    simp only [rows,List.length_append,TriangleCode.unary_length]
    omega

def repair (w : Code) : Code :=
  if w.length < 3 then indices Input.yes Input.witness else w

theorem repair_poly : poly repair := by
  let t := indices Input.yes Input.witness
  let k := fun w : Code => t.length * (3 - w.length)
  have hs := poly_sub (k := fun _ => 3) (j := fun w => w.length)
    (poly_const (clock 3)) poly_clock
  have hk : poly (fun w => clock (k w)) := by
    apply poly_congr (poly_comp hs (poly_eval (.mul (.const t.length) .size)))
    intro w
    simp [k,Poly.eval,clock]
  apply poly_congr (poly_append (poly_take hk (poly_const t)) (poly_skip hk poly_id))
  intro w
  unfold repair
  split
  next h =>
    have ht : t.length = 6 := by rfl
    have hw : w.length ≤ k w := by unfold k; rw [ht]; omega
    have he : t.length ≤ k w := by unfold k; rw [ht]; omega
    rw [List.take_of_length_le he,List.drop_eq_nil_of_le hw,List.append_nil]
  next h => simp [k,Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]

theorem indices_cast {a b c : Input} (e : b = c) (f : a.Sol ≃ b.Sol)
    (h : (a.Sol ≃ b.Sol) = (a.Sol ≃ c.Sol)) (s : a.Sol) :
    indices c ((cast h f) s) = indices b (f s) := by
  subst c
  rfl

theorem transport_indices (d : Input) (hv : d.Valid) (s : d.Sol) :
    indices d.normalize (d.transport hv s) = repair (indices d s) := by
  have h := short_iff s.val.1 s.val.2
  change (indices d s).length < 3 ↔ d.n < 2 at h
  unfold repair
  rw [if_congr h rfl rfl]
  have hn := d.necessary hv s
  by_cases ht : d.n < 2
  · simp only [Input.transport,dite_eq_left hn,ht,↓reduceDIte,↓reduceIte,id,eq_mpr_eq_cast,cast_cast]
    erw [indices_cast (a := d) (b := Input.yes) (c := d.normalize) (by simp only [Input.normalize,ite_eq_left hn,ht,↓reduceIte])]
    rfl
  · simp only [Input.transport,dite_eq_left hn,ht,↓reduceDIte,↓reduceIte,id,eq_mpr_eq_cast,cast_cast]
    erw [indices_cast (a := d) (b := d) (c := d.normalize) (by simp only [Input.normalize,ite_eq_left hn,ht,↓reduceIte])]
    rfl

def send (build : Code → Code) (s : Code) : Code :=
  pair (build (fstCode s)) (repair (skip s))

theorem send_poly {build : Code → Code} (hb : poly build) : poly (send build) :=
  poly_pair (poly_comp poly_fst hb) (poly_comp ⟨_,skip_poly⟩ repair_poly)

theorem solutions_indices (d : Gadget) (p : d.graph.Partition) :
    repair (rows fun i => (p.val.1 i,p.val.2 i)) =
      indices d.raw.normalize (d.solutions p) := by
  exact (transport_indices d.raw d.valid
    (d.graph.reduction (TriangleNumbers.Graph.radix d.positive d.graph) p)).symm

theorem send_spec {S : Code → Type} (g : Spec S) (x : Code) (p : S x) (w : Code)
    (h : repair w = indices (g.out x) (g.forward x p)) :
    send (fun t => inst (g.out t)) (TriangleCode.pair x w) =
      witness (g.out x) (g.forward x p) := by
  unfold send witness
  rw [pair_eq,pair_eq,fst_pair,snd_pair,h]
  rfl

theorem send_numeric (D : Code → Gadget) (l : Poly) (h : ∀ x, (D x).n ≤ l.eval x.length)
    (x : Code) (p : (D x).graph.Partition) :
    send (fun t => inst ((numeric D l h).out t))
      (TriangleCode.pair x (rows fun i => (p.val.1 i,p.val.2 i))) =
      witness ((numeric D l h).out x) ((numeric D l h).forward x p) :=
  send_spec (numeric D l h) x p _ (solutions_indices (D x) p)

theorem send_correct (x : Code) (p : Part x) :
    send (fun t => inst (TriangleCode.numeric.out t)) (TriangleCode.partWitness x p) =
      witness (TriangleCode.numeric.out x) (TriangleCode.numeric.forward x p) := by
  unfold TriangleCode.numeric TriangleCode.partWitness
  exact send_numeric TriangleCode.decode TriangleCode.edges TriangleCode.decode_bound x p

/-- Both maps share the same instance builder.
The sender runs it on the extracted input and repairs the supplied indices. -/
noncomputable def costOfBuild (hb : poly (fun t => inst (TriangleCode.numeric.out t))) :
    Cost standard TriangleCode.numeric TriangleCode.partWitness inst witness where
  build := ⟨_,hb.choose,instSize TriangleCode.numeric.rows TriangleCode.numeric.target,
    inst_bound TriangleCode.numeric,hb.choose_spec⟩
  builds _ := rfl
  send := ⟨_,(send_poly hb).choose,(send_poly hb).choose,
    (send_poly hb).choose_spec.length,(send_poly hb).choose_spec⟩
  correct := send_correct

open TriangleNumbers

/-- Balance gives the correct total, and the digit bands put every entry
below the target. Thus normalization needs only the row count. -/
theorem normalize_gadget (d : Gadget) :
    d.raw.normalize = if d.n < 2 then Input.yes else d.raw := by
  have h : d.raw.Small := by
    intro i
    obtain ⟨_,a,b,c⟩ := d.graph.ordered (Graph.radix d.positive d.graph) i i i
    exact ⟨a.trans (b.trans c),b.trans c,c⟩
  unfold Input.normalize
  rw [ite_eq_left (And.intro d.raw_total h)]
  rfl

/-- Unary arithmetic on values computed from the same input. -/
def NatPoly (f : Code → ℕ) := poly (fun x => clock (f x))

namespace NatPoly
variable {a b : Code → ℕ}

theorem const (n : ℕ) : NatPoly (fun _ => n) := poly_const _

theorem add (ha : NatPoly a) (hb : NatPoly b) : NatPoly (fun s => a s + b s) := by
  apply poly_congr (poly_append ha hb)
  intro s
  simp [clock]

theorem sub (ha : NatPoly a) (hb : NatPoly b) : NatPoly (fun s => a s - b s) :=
  poly_sub ha hb

theorem max (ha : NatPoly a) (hb : NatPoly b) : NatPoly (fun s => Max.max (a s) (b s)) := by
  apply poly_congr (ha.add (hb.sub ha))
  intro s
  exact congrArg clock (show a s + (b s - a s) = Max.max (a s) (b s) by omega)

theorem mul (ha : NatPoly a) (hb : NatPoly b) : NatPoly (fun s => a s * b s) := by
  have u := poly_comp (poly_timed ha (poly_timed hb (poly_const [])))
    ⟨_,boundedFold_poly Unary.clean Unary.size_bound⟩
  apply poly_congr (poly_skip (hb.add (const 1)) u)
  intro s
  simp only [Function.comp_apply,fold_timed,Unary.iter,List.append_nil]
  rw [show b s + 1 = (clock (b s)).length + 1 by simp [clock]]
  simp [timed]

theorem pow (ha : NatPoly a) (n : ℕ) : NatPoly (fun s => a s ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul ha

theorem field (ha : NatPoly a) : poly (fun s => unary (a s)) := by
  apply poly_congr (poly_append ha (poly_const [false]))
  intro s
  generalize a s = n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

end NatPoly

/-- Select without assuming that branching is free. Both candidates are
computed and the selected prefix and suffix are concatenated. -/
theorem poly_zero {a : Code → ℕ} {f g : Code → Code}
    (ha : NatPoly a) (hf : poly f) (hg : poly g) :
    poly (fun s => if a s = 0 then f s else g s) := by
  have lf : NatPoly (fun s => (f s).length) := poly_comp hf poly_clock
  have lg : NatPoly (fun s => (g s).length) := poly_comp hg poly_clock
  have h := (NatPoly.const 1).sub ha
  apply poly_congr (poly_append (poly_take (h.mul lf) hf) (poly_skip (h.mul lg) hg))
  intro s
  by_cases he : a s = 0
  · simp [he]
  · simp [he,Nat.sub_eq_zero_of_le (show 1 ≤ a s by omega)]

def rest (s : Code) := (splitTime s).2
def number (i : ℕ) (s : Code) := (splitTime (rest^[i] s)).1

theorem rest_poly (i : ℕ) : poly (rest^[i]) := by
  induction i with
  | zero => exact poly_id
  | succ i ih =>
    rw [Function.iterate_succ']
    exact poly_comp ih (poly_congr ⟨_,scan_poly payload⟩ payload_eq)

theorem number_poly (i : ℕ) : NatPoly (number i) :=
  poly_comp (rest_poly i) (poly_congr ⟨_,scan_poly lead⟩ lead_eq)

@[simp] theorem split_unary (n : ℕ) (s : Code) :
    splitTime (unary n ++ s) = (n,s) := by
  induction n <;> simp_all [unary,splitTime]

def radix (s : Code) := Graph.base (number 0 s) (number 1 s) (number 2 s)

theorem radix_poly : NatPoly radix :=
  (NatPoly.const 2).mul ((number_poly 0).max ((number_poly 1).max (number_poly 2)))

def header (s : Code) := unary (Graph.target (radix s)) ++ unary (number 3 s)

theorem header_poly : poly header :=
  poly_append ((NatPoly.const 19).mul (radix_poly.pow 6)).field (number_poly 3).field

theorem fields_encode (d : Gadget) :
    radix (TriangleCode.encode d) = d.q ∧ number 3 (TriangleCode.encode d) = d.n := by
  simp [radix,Gadget.q,number,TriangleCode.encode,List.append_assoc,
    Function.iterate_succ_apply',rest]

/-- The two endpoints are zero-based in the edge table. The arithmetic
uses one-based digits, with the second endpoint subtracted in X. -/
def xValue (q i j : ℕ) := 2*q^6 + (i+1)*q - (j+1)
def yValue (q i j : ℕ) := 7*q^6 + (i+1)*q^2 + (j+1)
def zValue (q i j : ℕ) := 10*q^6 - ((j+1)*q^2 + (i+1)*q)

variable {q i j : Code → ℕ}

theorem x_poly (hq : NatPoly q) (hi : NatPoly i) (hj : NatPoly j) :
    NatPoly (fun s => xValue (q s) (i s) (j s)) :=
  (((NatPoly.const 2).mul (hq.pow 6)).add ((hi.add (.const 1)).mul hq)).sub
    (hj.add (.const 1))

theorem y_poly (hq : NatPoly q) (hi : NatPoly i) (hj : NatPoly j) :
    NatPoly (fun s => yValue (q s) (i s) (j s)) :=
  (((NatPoly.const 7).mul (hq.pow 6)).add ((hi.add (.const 1)).mul (hq.pow 2))).add
    (hj.add (.const 1))

theorem z_poly (hq : NatPoly q) (hi : NatPoly i) (hj : NatPoly j) :
    NatPoly (fun s => zValue (q s) (i s) (j s)) :=
  ((NatPoly.const 10).mul (hq.pow 6)).sub
    (((hj.add (.const 1)).mul (hq.pow 2)).add ((hi.add (.const 1)).mul hq))

theorem value_spec (d : Gadget) (k : Fin d.n) :
    xValue d.q (d.graph.X k).1 (d.graph.X k).2 = d.raw.X k ∧
    yValue d.q (d.graph.Y k).1 (d.graph.Y k).2 = d.raw.Y k ∧
    zValue d.q (d.graph.Z k).1 (d.graph.Z k).2 = d.raw.Z k :=
  ⟨rfl,rfl,rfl⟩

def columns (d : Gadget) := column d.raw.X ++ column d.raw.Y ++ column d.raw.Z

/-- A nonzero error flag and a singleton both select the fixed yes-instance.
The default gadget has exactly one edge per family. -/
def assemble (bad : Code → ℕ) (body : Code → Code) (s : Code) :=
  if bad s + (2 - number 3 s) = 0 then header s ++ body s else inst Input.yes

theorem assemble_poly {bad : Code → ℕ} {body : Code → Code}
    (hb : NatPoly bad) (hc : poly body) : poly (assemble bad body) :=
  poly_zero (hb.add ((NatPoly.const 2).sub (number_poly 3)))
    (poly_append header_poly hc) (poly_const _)

theorem assemble_correct {bad : Code → ℕ} {body : Code → Code}
    (hb : ∀ s, bad s = 0 ↔ ∃ d, TriangleCode.encode d = s)
    (hc : ∀ d, body (TriangleCode.encode d) = columns d) (s : Code) :
    assemble bad body s = inst (TriangleCode.decode s).raw.normalize := by
  unfold assemble
  by_cases h : bad s = 0
  · obtain ⟨d,rfl⟩ := (hb s).mp h
    obtain ⟨hr,hn⟩ := fields_encode d
    rw [TriangleCode.decode_encode,normalize_gadget,h,hn,Nat.zero_add]
    by_cases ht : d.n < 2
    · rw [ite_eq_left ht,ite_eq_right (by omega)]
    · rw [ite_eq_right ht,ite_eq_left (by omega),hc]
      unfold header
      rw [hr,hn]
      simp only [inst,columns,List.append_assoc]
      rfl
  · have he := TriangleCode.decode_invalid s (fun d hd => h ((hb s).mpr ⟨d,hd⟩))
    rw [he,normalize_gadget,ite_eq_right (show bad s + (2 - number 3 s) ≠ 0 by omega),
      ite_eq_left (show TriangleCode.single.n < 2 by decide)]

/-- The index is part of the computation, not a fixed scanner parameter.
Skipping fields never increases the intermediate tape length. -/
theorem seek_poly (hi : NatPoly i) {f : Code → Code} (hf : poly f) :
    poly (fun s => rest^[i s] (f s)) := by
  have clean : Clean (scanner payload) rest scanTime := by
    have h : scanBits payload payload.init = rest := funext payload_eq
    rw [← h]
    exact scan_clean payload
  have bound (s : Code) (k : ℕ) (_ : k < (splitTime s).1) :
      (rest^[k] (splitTime s).2).length ≤ Poly.size.eval s.length := by
    change _ ≤ s.length
    clear ‹k < _›
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have := split_bound s
      omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.le_add_left _ _).trans ((split_bound _).trans ih)
  apply poly_congr (poly_comp (poly_timed hi hf) ⟨_,boundedFold_poly clean bound⟩)
  intro s
  exact fold_timed _ _ _

theorem lookup_poly (hi : NatPoly i) : NatPoly (fun s => number (i s) s) :=
  poly_comp (seek_poly hi poly_id) (poly_congr ⟨_,scan_poly lead⟩ lead_eq)

theorem seek_rows {a b n : ℕ} (f : TriangleCode.Rows a b n) (s : Code) :
    rest^[2*n] (rows f ++ s) = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    simpa only [rows,List.append_assoc,Function.iterate_succ_apply',
      Function.iterate_zero_apply,rest,split_unary] using ih (Fin.tail f)

theorem lookup_rows {a b n : ℕ} (f : TriangleCode.Rows a b n) (s : Code) (k : Fin n) :
    number (2*k.val) (rows f ++ s) = (f k).1.val ∧
    number (2*k.val+1) (rows f ++ s) = (f k).2.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero => simp [number,rows,List.append_assoc,rest]
    | succ k =>
      have h := ih (Fin.tail f) k
      rw [Fin.val_succ,Nat.mul_succ,show 2*k.val+2+1 = (2*k.val+1)+2 by omega]
      unfold number at *
      rw [Function.iterate_add_apply rest (2*k.val) 2,
        Function.iterate_add_apply rest (2*k.val+1) 2]
      simpa only [rows,List.append_assoc,Function.iterate_succ_apply',
        Function.iterate_zero_apply,rest,split_unary,Fin.tail] using h

def table (s : Code) (t : ℕ) := rest^[2 * number 3 s * t] (rest^[4] s)

theorem tables_encode (d : Gadget) :
    table (TriangleCode.encode d) 0 = rows d.graph.X ++ (rows d.graph.Y ++ rows d.graph.Z) ∧
    table (TriangleCode.encode d) 1 = rows d.graph.Y ++ rows d.graph.Z ∧
    table (TriangleCode.encode d) 2 = rows d.graph.Z := by
  have h : rest^[4] (TriangleCode.encode d) =
      rows d.graph.X ++ (rows d.graph.Y ++ rows d.graph.Z) := by
    simp [TriangleCode.encode,List.append_assoc,Function.iterate_succ_apply',rest]
  simp only [table,h,(fields_encode d).2,Nat.mul_zero,Nat.mul_one,
    Function.iterate_zero_apply,Nat.mul_two,Function.iterate_add_apply,seek_rows]
  simp

def entry (v : ℕ → ℕ → ℕ → ℕ) (t k : ℕ) (s : Code) :=
  v (radix s) (number (2*k) (table s t)) (number (2*k+1) (table s t))

theorem entry_poly (v : ℕ → ℕ → ℕ → ℕ)
    (hv : ∀ {a b c : Code → ℕ}, NatPoly a → NatPoly b → NatPoly c →
      NatPoly (fun s => v (a s) (b s) (c s))) (t : ℕ) (hi : NatPoly i) :
    NatPoly (fun s => entry v t (i s) s) := by
  have ht : poly (fun s => table s t) :=
    seek_poly (((NatPoly.const 2).mul (number_poly 3)).mul (.const t)) (rest_poly 4)
  have h (k : Code → ℕ) (hk : NatPoly k) :
      NatPoly (fun s => number (k s) (table s t)) :=
    poly_comp (seek_poly hk ht) (poly_congr ⟨_,scan_poly lead⟩ lead_eq)
  have hd := (NatPoly.const 2).mul hi
  exact hv radix_poly (h _ hd) (h _ (hd.add (.const 1)))

theorem entry_encode (d : Gadget) (k : Fin d.n) :
    entry xValue 0 k (TriangleCode.encode d) = d.raw.X k ∧
    entry yValue 1 k (TriangleCode.encode d) = d.raw.Y k ∧
    entry zValue 2 k (TriangleCode.encode d) = d.raw.Z k := by
  obtain ⟨tx,ty,tz⟩ := tables_encode d
  have hz := lookup_rows d.graph.Z [] k
  rw [List.append_nil] at hz
  have hx := lookup_rows d.graph.X (rows d.graph.Y ++ rows d.graph.Z) k
  have hy := lookup_rows d.graph.Y (rows d.graph.Z) k
  simp only [entry,tx,ty,tz,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,(fields_encode d).1]
  exact value_spec d k

theorem entry_fields_poly (hi : NatPoly i) :
    poly (fun s => unary (entry xValue 0 (i s) s)) ∧
    poly (fun s => unary (entry yValue 1 (i s) s)) ∧
    poly (fun s => unary (entry zValue 2 (i s) s)) :=
  ⟨(entry_poly _ x_poly 0 hi).field, (entry_poly _ y_poly 1 hi).field,
    (entry_poly _ z_poly 2 hi).field⟩

/-- Stack programs whose scratch space can be reused by a bounded loop. -/
def Reusable (f : Code → Code) : Prop :=
  ∃ (Q W : Type) (_ : Fintype Q) (_ : Fintype W) (m : Controller Q W) (p : Poly),
    Clean m f p

namespace Stack
variable {Q R W V α : Type}

abbrev Aux (W V : Type) := Option (Option W ⊕ Option V)

def pack (x y : α) (a : Option W → α) (b : Option V → α) : Option (Aux W V) → α
  | none => x
  | some none => y
  | some (some (.inl i)) => a i
  | some (some (.inr j)) => b j

def la (s : Option (Aux W V) → α) (i : Option W) := s (some (some (.inl i)))
def lb (s : Option (Aux W V) → α) (i : Option V) := s (some (some (.inr i)))

def mem (W V : Type) (x y a b : Code) : Store (Aux W V) :=
  pack x y (load W a) (load V b)

theorem pack_change (x y : Code) (a : Store W) (b : Store V)
    (i j : Action) (c : Ops W) (d : Ops V) :
    change (pack x y a b) (pack i j c d) =
      pack (applyOp x i) (applyOp y j) (change a c) (change b d) := by
  funext k
  rcases k with _|(_|(k|k)) <;> rfl

theorem main_change (x : Code) (c : Action) :
    change (load W x) (mainOp W c) = load W (applyOp x c) := by
  funext i; cases i <;> rfl

def op (W V : Type) (i j a b : Action) : Ops (Aux W V) :=
  pack i j (mainOp W a) (mainOp V b)

theorem move_mem (x y a b : Code) (i j c d : Action) :
    change (mem W V x y a b) (op W V i j c d) =
      mem W V (applyOp x i) (applyOp y j) (applyOp a c) (applyOp b d) := by
  unfold mem op
  rw [pack_change,main_change,main_change]

inductive Phase (Q R : Type)
  | start | copy | runA (q : Q) | revA | feed | runB (r : R) | revB | outB | outA | done
  deriving Fintype

variable (cat : Bool) (m : Controller Q W) (n : Controller R V)

/-- In concatenation mode retain the first result in reverse. In composition
mode pass it to the second controller instead. -/
def combine : Controller (Phase Q R) (Aux W V) where
  init := .start
  next q s :=
    let idle := op W V none none none none
    match q with
    | .start => match s none with
      | some v => some (.start,op W V pop (put v) none none)
      | none => some (.copy,idle)
    | .copy => match s (some none) with
      | some v => some (.copy,op W V none pop (put v) (if cat then put v else none))
      | none => some (.runA m.init,idle)
    | .runA q => match m.next q (la (W := W) (V := V) s) with
      | some (r,c) => some (.runA r,pack none none c (mainOp V none))
      | none => some (.revA,idle)
    | .revA => match la (W := W) (V := V) s none with
      | some v => some (.revA,op W V none (put v) pop none)
      | none => some ((if cat then .runB n.init else .feed),idle)
    | .feed => match s (some none) with
      | some v => some (.feed,op W V none pop none (put v))
      | none => some (.runB n.init,idle)
    | .runB r => match n.next r (lb (W := W) (V := V) s) with
      | some (t,c) => some (.runB t,pack none none (mainOp W none) c)
      | none => some (.revB,idle)
    | .revB => match lb (W := W) (V := V) s none with
      | some v => some (.revB,op W V none none (put v) pop)
      | none => some (.outB,idle)
    | .outB => match la (W := W) (V := V) s none with
      | some v => some (.outB,op W V (put v) none pop none)
      | none => some (.outA,idle)
    | .outA => match s (some none) with
      | some v => some (.outA,op W V (put v) pop none none)
      | none => some (.done,idle)
    | .done => none

theorem sweep {U T : Type} (c : Controller U T) (p r : U)
    (shape : Code → Code → Store T)
    (last : ∀ y, Exec c p (shape [] y) 1 r (shape [] y))
    (step : ∀ v x y, Exec c p (shape (v::x) y) 1 p (shape x (v::y))) (x y : Code) :
    Exec c p (shape x y) (x.length+1) r (shape [] (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact last y
  | cons v x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show x.length+1+1 = 1+(x.length+1) by omega]
    exact (step v x y).append (ih (v::y))

theorem start (x y : Code) :
    Exec (combine cat m n) .start (mem W V x y [] []) (x.length+1)
      .copy (mem W V [] (x.reverse ++ y) [] []) := by
  refine sweep (combine cat m n) .start .copy (fun x y => mem W V x y [] []) ?_ ?_ x y
  · intro z
    refine .step (q' := .copy) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .start) (a := op W V pop (put v) none none) rfl ?_
    rw [move_mem]
    exact .refl _ _

theorem copy (x y : Code) :
    Exec (combine cat m n) .copy (mem W V [] x y (if cat then y else [])) (x.length+1)
      (.runA m.init) (mem W V [] [] (x.reverse ++ y) (if cat then (x.reverse ++ y) else [])) := by
  refine sweep (combine cat m n) .copy (.runA m.init) (fun x y => mem W V [] x y (if cat then y else [])) ?_ ?_ x y
  · intro z
    refine .step (q' := (.runA m.init)) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .copy) (a := op W V none pop (put v) (if cat then put v else none)) rfl ?_
    rw [move_mem]
    cases cat <;> exact .refl _ _

theorem revA (b x y : Code) :
    Exec (combine cat m n) .revA (mem W V [] y x b) (x.length+1)
      (if cat then .runB n.init else .feed) (mem W V [] (x.reverse ++ y) [] b) := by
  refine sweep (combine cat m n) .revA (if cat then .runB n.init else .feed) (fun x y => mem W V [] y x b) ?_ ?_ x y
  · intro z
    refine .step (q' := (if cat then .runB n.init else .feed)) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .revA) (a := op W V none (put v) pop none) rfl ?_
    rw [move_mem]
    exact .refl _ _

theorem feed (x y : Code) :
    Exec (combine cat m n) .feed (mem W V [] x [] y) (x.length+1)
      (.runB n.init) (mem W V [] [] [] (x.reverse ++ y)) := by
  refine sweep (combine cat m n) .feed (.runB n.init) (fun x y => mem W V [] x [] y) ?_ ?_ x y
  · intro z
    refine .step (q' := (.runB n.init)) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .feed) (a := op W V none pop none (put v)) rfl ?_
    rw [move_mem]
    exact .refl _ _

theorem revB (a x y : Code) :
    Exec (combine cat m n) .revB (mem W V [] a y x) (x.length+1)
      .outB (mem W V [] a (x.reverse ++ y) []) := by
  refine sweep (combine cat m n) .revB .outB (fun x y => mem W V [] a y x) ?_ ?_ x y
  · intro z
    refine .step (q' := .outB) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .revB) (a := op W V none none (put v) pop) rfl ?_
    rw [move_mem]
    exact .refl _ _

theorem outB (a x y : Code) :
    Exec (combine cat m n) .outB (mem W V y a x []) (x.length+1)
      .outA (mem W V (x.reverse ++ y) a [] []) := by
  refine sweep (combine cat m n) .outB .outA (fun x y => mem W V y a x []) ?_ ?_ x y
  · intro z
    refine .step (q' := .outA) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .outB) (a := op W V (put v) none pop none) rfl ?_
    rw [move_mem]
    exact .refl _ _

theorem outA (x y : Code) :
    Exec (combine cat m n) .outA (mem W V y x [] []) (x.length+1)
      .done (mem W V (x.reverse ++ y) [] [] []) := by
  refine sweep (combine cat m n) .outA .done (fun x y => mem W V y x [] []) ?_ ?_ x y
  · intro z
    refine .step (q' := .done) (a := op W V none none none none) rfl ?_
    rw [move_mem]; exact .refl _ _
  · intro v t z
    refine .step (q' := .outA) (a := op W V (put v) pop none none) rfl ?_
    rw [move_mem]
    exact .refl _ _

theorem runA (b : Code) {q s k r t} (h : Exec m q s k r t)
    (halt : m.next r (tops t) = none) :
    Exec (combine cat m n) (.runA q) (pack [] [] s (load V b)) (k+1)
      .revA (pack [] [] t (load V b)) := by
  induction h with
  | refl q s =>
    refine .step (q' := .revA) (a := op W V none none none none) ?_ ?_
    · change m.next q (la (tops (pack [] [] s (load V b)))) = none at halt
      simp [combine,halt]
    · unfold op
      rw [pack_change,idle_store,idle_store]
      exact .refl _ _
  | @step q s q' c k r t he _ ih =>
    refine .step (q' := .runA q') (a := pack none none c (mainOp V none)) ?_ ?_
    · change m.next q (la (tops (pack [] [] s (load V b)))) = _ at he
      simp [combine,he]
    · rw [pack_change,idle_store]
      exact ih halt

theorem runB (b : Code) {q s k r t} (h : Exec n q s k r t)
    (halt : n.next r (tops t) = none) :
    Exec (combine cat m n) (.runB q) (pack [] b (load W []) s) (k+1)
      .revB (pack [] b (load W []) t) := by
  induction h with
  | refl q s =>
    refine .step (q' := .revB) (a := op W V none none none none) ?_ ?_
    · change n.next q (lb (tops (pack [] b (load W []) s))) = none at halt
      simp [combine,halt]
    · unfold op
      rw [pack_change,idle_store,idle_store]
      exact .refl _ _
  | @step q s q' c k r t he _ ih =>
    refine .step (q' := .runB q') (a := pack none none (mainOp W none) c) ?_ ?_
    · change n.next q (lb (tops (pack [] b (load W []) s))) = _ at he
      simp [combine,he]
    · rw [pack_change,idle_store]
      exact ih halt

theorem beginExec (x : Code) :
    Exec (combine cat m n) .start (load _ x) (x.length+1+(x.length+1))
      (.runA m.init) (mem W V [] [] x (if cat then x else [])) := by
  have h : load (Aux W V) x = mem W V x [] [] [] := by
    funext i; rcases i with _|(_|((_|i)|(_|i))) <;> rfl
  rw [h]
  have hc := copy cat m n x.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at hc
  cases cat <;> exact (start _ m n x []).append (by simpa using hc)

theorem finishExec (a z : Code) :
    Exec (combine cat m n) .revB (mem W V [] a [] z)
      (z.length+1+(z.length+1)+(a.length+1)) .done (load _ (a.reverse ++ z)) := by
  have h (x : Code) : load (Aux W V) x = mem W V x [] [] [] := by
    funext i; rcases i with _|(_|((_|i)|(_|i))) <;> rfl
  rw [h]
  have ho := outB cat m n a z.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at ho
  have hr := revB cat m n a z []
  rw [List.append_nil] at hr
  exact (hr.append ho).append (outA cat m n a z)

theorem middle (x y : Code) :
    ∃ k, Exec (combine cat m n) .revA (mem W V [] [] y (if cat then x else []))
      k (.runB n.init) (mem W V [] (if cat then y.reverse else []) []
        (if cat then x else y)) ∧ k ≤ 2*y.length+2 := by
  cases cat
  · have h := revA false m n [] y []
    have g := feed false m n y.reverse []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h g
    exact ⟨_,h.append g,by omega⟩
  · have h := revA true m n x y []
    rw [List.append_nil] at h
    exact ⟨_,h,by omega⟩

def cost (p r : Poly) : Poly :=
  let l := Poly.size.add p
  (.const 10 : Poly).mul ((l.add (r.comp l)).add (.const 1))

theorem clean {f g : Code → Code} {p r : Poly} (hf : Clean m f p) (hg : Clean n g r) :
    Clean (combine cat m n) (fun x => if cat then f x ++ g x else g (f x)) (cost p r) := by
  intro x
  let b := if cat then x else f x
  let a := if cat then (f x).reverse else []
  obtain ⟨i,q,hi,eq,bi⟩ := hf x
  obtain ⟨j,t,hj,et,bj⟩ := hg b
  obtain ⟨k,hk,bk⟩ := middle cat m n x (f x)
  have first := (beginExec cat m n x).append (runA cat m n _ hi eq)
  have both := ((first.append hk).append (runB cat m n a hj et)).append
    (finishExec cat m n a (g b))
  have e : a.reverse ++ g b = (if cat then f x ++ g x else g (f x)) := by
    cases cat <;> simp [a,b]
  rw [e] at both
  refine ⟨_,.done,both,rfl,?_⟩
  have fy : (f x).length ≤ x.length + i := hi.length none
  have gz : (g b).length ≤ b.length + j := hj.length none
  have bl : b.length ≤ x.length + p.eval x.length := by
    unfold b; split <;> omega
  have al : a.length ≤ (f x).length := by cases cat <;> simp [a]
  have := bj.trans (r.mono bl)
  simp only [cost,Poly.eval]
  omega

end Stack

namespace Reusable
variable {f g : Code → Code} {a b : Code → ℕ}

theorem ofClean {Q W : Type} [Fintype Q] [Fintype W] {m : Controller Q W} {p : Poly}
    (h : Clean m f p) : Reusable f := ⟨Q,W,inferInstance,inferInstance,m,p,h⟩

theorem toPoly (h : Reusable f) : poly f := by
  obtain ⟨Q,W,hq,hw,m,p,h⟩ := h
  exact ⟨_,program h.implements⟩

theorem comp (hf : Reusable f) (hg : Reusable g) : Reusable (fun x => g (f x)) := by
  obtain ⟨Q,W,hq,hw,m,p,h⟩ := hf
  obtain ⟨R,V,hr,hv,n,r,e⟩ := hg
  exact ofClean (Stack.clean false m n h e)

theorem append (hf : Reusable f) (hg : Reusable g) :
    Reusable (fun x => f x ++ g x) := by
  obtain ⟨Q,W,hq,hw,m,p,h⟩ := hf
  obtain ⟨R,V,hr,hv,n,r,e⟩ := hg
  exact ofClean (Stack.clean true m n h e)

theorem congr (hf : Reusable f) (h : ∀ s, f s = g s) : Reusable g := funext h ▸ hf

theorem scan {Q : Type} [Fintype Q] (c : Scanner Q) :
    Reusable (scanBits c c.init) := ofClean (scan_clean c)

theorem self : Reusable (fun x => x) := by
  apply (scan (Q := Unit) ⟨(),fun _ b => ((),some b),fun _ => none⟩).congr
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (List.cons b) ih

theorem symbol (v : StandardMachine.Symbol) : Reusable (fun _ => v.toList) := by
  apply (scan (Q := Unit) ⟨(),fun _ _ => ((),none),fun _ => v⟩).congr
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem const (x : Code) : Reusable (fun _ => x) := by
  induction x with
  | nil => exact symbol none
  | cons b x ih => exact (symbol (some b)).append ih

theorem length (hf : Reusable f) : Reusable (fun x => clock (f x).length) := by
  apply hf.comp (g := fun x => clock x.length)
  apply (scan (Q := Unit) ⟨(),fun _ _ => ((),some true),fun _ => none⟩).congr
  intro x
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,clock,List.replicate_succ]
    exact congrArg (List.cons true) ih

theorem time (ha : Reusable (fun s => clock (a s))) (hf : Reusable f) :
    Reusable (fun s => timed (a s) (f s)) :=
  ha.append ((const [false]).append hf)

theorem pairCode (hf : Reusable f) (hg : Reusable g) :
    Reusable (fun s => pair (f s) (g s)) := time hf.length (hf.append hg)

theorem fold {L : Poly} (hf : Reusable f)
    (hl : ∀ s : Code, ∀ k < (splitTime s).1, (f^[k] (splitTime s).2).length ≤ L.eval s.length) :
    Reusable (boundedFold f) := by
  obtain ⟨Q,W,hq,hw,m,p,h⟩ := hf
  exact ofClean (boundedFold_clean h hl)

theorem second : Reusable skip := by
  have h := (ofClean remove_clean).fold (L := .size) (by
    intro s k _
    rw [tails,List.length_drop]
    have := split_bound s
    change _ ≤ s.length
    omega)
  exact h.congr (by intro s; simp [boundedFold,tails,skip])

theorem headCount : Reusable (fun s => clock (splitTime s).1) :=
  (scan lead).congr lead_eq

theorem tailCode : Reusable rest := (scan payload).congr payload_eq

theorem first : Reusable fstCode := by
  have h := scan delay
  rw [delay_eq] at h
  have ht := h.fold (L := .size) (by
    intro s k _
    rw [drop_iter,List.length_take]
    have := split_bound s
    change _ ≤ s.length
    omega)
  have hs : Reusable (fun s => clock ((rest s).length - (splitTime s).1)) := by
    apply ((time headCount tailCode.length).comp second).congr
    intro s; simp [skip,clock]
  apply ((time hs tailCode).comp ht).congr
  intro s
  rw [fold_timed,drop_iter]
  change _ = (rest s).take (splitTime s).1
  by_cases he : (splitTime s).1 ≤ (rest s).length
  · rw [Nat.sub_sub_self he]
  · rw [Nat.sub_eq_zero_of_le (by omega : (rest s).length ≤ (splitTime s).1),
      Nat.sub_zero,List.take_length,List.take_of_length_le (by omega)]

end Reusable

namespace Collect

def state (x : Code) (k : ℕ) (z : Code) := pair x (timed k z)
def index (s : Code) := (splitTime (skip s)).1
def acc (s : Code) := rest (skip s)

@[simp] theorem getX (x z : Code) (k : ℕ) : fstCode (state x k z) = x := fst_pair _ _
@[simp] theorem getK (x z : Code) (k : ℕ) : index (state x k z) = k := by
  simp [index,state,snd_pair]
@[simp] theorem getAcc (x z : Code) (k : ℕ) : acc (state x k z) = z := by
  simp [acc,rest,state,snd_pair]

def step (e : Code → ℕ → Code) (s : Code) :=
  state (fstCode s) (index s + 1) (acc s ++ e (fstCode s) (index s))

def collect (e : Code → ℕ → Code) (x : Code) : ℕ → Code
  | 0 => []
  | k+1 => collect e x k ++ e x k

variable (e : Code → ℕ → Code)

theorem iter (x : Code) (k : ℕ) :
    (step e)^[k] (state x 0 []) = state x k (collect e x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [step,collect]

theorem state_length (x z : Code) (k : ℕ) :
    (state x k z).length = 2*x.length+1+(k+1+z.length) := by
  rw [state,pair_length]
  simp [timed,clock]; omega

/-- The first argument to the row program has a fixed length. On arbitrary
tapes, including incomplete states, decoding cannot increase any component. -/
theorem parts (s : Code) :
    (fstCode s).length ≤ s.length ∧ index s ≤ s.length ∧ (acc s).length ≤ s.length := by
  have h := split_bound s
  have g := split_bound (skip s)
  have hs : (skip s).length ≤ s.length := by simp only [skip,List.length_drop]; omega
  unfold fstCode index acc rest
  rw [List.length_take]
  omega

def bound (p : Poly) : Poly :=
  let n := Poly.size
  let l := ((.const 3 : Poly).mul n).add (.const 1)
  ((.const 6 : Poly).mul (n.add (.const 1))).add (n.mul (p.comp l))

theorem loop_bound {p : Poly}
    (he : ∀ x k, (e x k).length ≤ p.eval (k+1+x.length))
    (s : Code) (k : ℕ) (hk : k < (splitTime s).1) :
    ((step e)^[k] (splitTime s).2).length ≤ (bound p).eval s.length := by
  let u := fun j => (step e)^[j] (splitTime s).2
  let n := s.length
  let c := p.eval (3*n+1)
  have hs := split_bound s
  have inv (j : ℕ) (hj : j ≤ k) :
      (fstCode (u j)).length ≤ n ∧ index (u j) ≤ n+j ∧ (acc (u j)).length ≤ n+j*c := by
    induction j with
    | zero =>
      have h := parts (splitTime s).2
      simp only [u,Function.iterate_zero_apply,n,Nat.zero_mul,Nat.add_zero]
      omega
    | succ j ih =>
      obtain ⟨hx,hi,hz⟩ := ih (by omega)
      have hc : (e (fstCode (u j)) (index (u j))).length ≤ c :=
        (he _ _).trans (p.mono (by unfold n at *; omega))
      rw [show u (j+1) = step e (u j) from Function.iterate_succ_apply' _ _ _]
      simp only [step,getX,getK,getAcc,List.length_append,Nat.succ_mul]
      omega
  change (u k).length ≤ 6*(n+1)+n*c
  have hkn : k ≤ n := by unfold n; omega
  cases k with
  | zero => change (splitTime s).2.length ≤ _; unfold n; omega
  | succ k =>
    obtain ⟨hx,hi,hz⟩ := inv (k+1) le_rfl
    have hm := Nat.mul_le_mul_right c hkn
    rw [show u (k+1) = step e (u k) from Function.iterate_succ_apply' _ _ _] at hx hi hz ⊢
    simp only [step,getX,getK,getAcc,state_length] at hx hi hz ⊢
    omega

end Collect

namespace Collect

variable {e : Code → ℕ → Code}

theorem reusable (he : Reusable (fun s => e (rest s) (splitTime s).1))
    {a : Code → ℕ} (ha : Reusable (fun s => clock (a s))) :
    Reusable (fun s => collect e s (a s)) := by
  have hi : Reusable (fun s => clock (index s)) :=
    Reusable.second.comp Reusable.headCount
  have hz : Reusable acc := Reusable.second.comp Reusable.tailCode
  have hrow : Reusable (fun s => e (fstCode s) (index s)) := by
    apply ((Reusable.time hi Reusable.first).comp he).congr
    intro s; simp [rest]
  have hn : Reusable (fun s => clock (index s + 1)) := by
    apply (hi.append (Reusable.const [true])).congr
    intro s; simp [clock,List.replicate_succ']
  have hs : Reusable (step e) :=
    Reusable.first.pairCode (Reusable.time hn (hz.append hrow))
  obtain ⟨p,hp⟩ := he.toPoly
  have hlen (x : Code) (k : ℕ) : (e x k).length ≤ p.eval (k+1+x.length) := by
    have h := hp.length (timed k x)
    simp only [rest,split_timed] at h
    rw [show k+1+x.length = (timed k x).length by simp [timed,clock]; omega]
    exact h
  have hl := hs.fold (loop_bound e hlen)
  have init : Reusable (fun s => state s 0 []) :=
    Reusable.self.pairCode (Reusable.const (timed 0 []))
  apply (((Reusable.time ha init).comp hl).comp hz).congr
  intro s
  rw [fold_timed,iter,getAcc]

end Collect

def RN (a : Code → ℕ) := Reusable (fun s => clock (a s))

namespace RN
variable {a b : Code → ℕ}

theorem const (k : ℕ) : RN (fun _ => k) := Reusable.const _

theorem add (ha : RN a) (hb : RN b) : RN (fun s => a s + b s) := by
  apply (Reusable.append ha hb).congr
  intro s; simp [clock]

theorem sub (ha : RN a) (hb : RN b) : RN (fun s => a s - b s) := by
  apply ((Reusable.time hb ha).comp Reusable.second).congr
  intro s; simp [skip,clock]

theorem max (ha : RN a) (hb : RN b) : RN (fun s => Max.max (a s) (b s)) := by
  apply Reusable.congr (ha.add (hb.sub ha))
  intro s
  exact congrArg clock (show a s + (b s - a s) = Max.max (a s) (b s) by omega)

theorem mul (ha : RN a) (hb : RN b) : RN (fun s => a s * b s) := by
  have h := (Reusable.ofClean Unary.clean).fold Unary.size_bound
  have prep := Reusable.time ha (Reusable.time hb (Reusable.const []))
  apply (((prep.comp h).comp Reusable.tailCode)).congr
  intro s
  simp only [fold_timed,Unary.iter,List.append_nil,rest,split_timed]

theorem pow (ha : RN a) (k : ℕ) : RN (fun s => a s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul ha

theorem field (ha : RN a) : Reusable (fun s => unary (a s)) := by
  apply (Reusable.append ha (Reusable.const [false])).congr
  intro s
  generalize a s = n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

theorem seek {f : Code → Code} (ha : RN a) (hf : Reusable f) :
    Reusable (fun s => rest^[a s] (f s)) := by
  have h := Reusable.tailCode.fold (L := .size) (by
    intro s k _
    change _ ≤ s.length
    clear ‹k < _›
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have := split_bound s
      omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.le_add_left _ _).trans ((split_bound _).trans ih))
  exact ((Reusable.time ha hf).comp h).congr (fun s => fold_timed _ _ _)

theorem lookup {f : Code → Code} (ha : RN a) (hf : Reusable f) :
    RN (fun s => number (a s) (f s)) := (ha.seek hf).comp Reusable.headCount

end RN

def emitRow (v : ℕ → ℕ → ℕ → ℕ) (t : ℕ) (s : Code) (k : ℕ) :=
  unary (entry v t k s)

def emitColumn (v : ℕ → ℕ → ℕ → ℕ) (t : ℕ) (s : Code) :=
  Collect.collect (emitRow v t) s (number 3 s)

def emitColumns (s : Code) :=
  emitColumn xValue 0 s ++ emitColumn yValue 1 s ++ emitColumn zValue 2 s

theorem column_program (v : ℕ → ℕ → ℕ → ℕ)
    (hv : ∀ {a b c : Code → ℕ}, RN a → RN b → RN c →
      RN (fun s => v (a s) (b s) (c s))) (t : ℕ) :
    Reusable (emitColumn v t) := by
  have nums (k : ℕ) : RN (fun s => number k (rest s)) :=
    (RN.const k).lookup Reusable.tailCode
  have hq : RN (fun s => radix (rest s)) :=
    (RN.const 2).mul ((nums 0).max ((nums 1).max (nums 2)))
  have ht : Reusable (fun s => table (rest s) t) :=
    (((RN.const 2).mul (nums 3)).mul (.const t)).seek
      ((RN.const 4).seek Reusable.tailCode)
  have hi : RN (fun s => (splitTime s).1) := Reusable.headCount
  have hd := (RN.const 2).mul hi
  apply Collect.reusable (e := emitRow v t) (a := number 3) _
    ((RN.const 3).lookup Reusable.self)
  exact (hv hq (hd.lookup ht) ((hd.add (.const 1)).lookup ht)).field

theorem columns_program : Reusable emitColumns := by
  have hx := column_program xValue (fun h a b =>
    (((RN.const 2).mul (h.pow 6)).add ((a.add (.const 1)).mul h)).sub
      (b.add (.const 1))) 0
  have hy := column_program yValue (fun h a b =>
    (((RN.const 7).mul (h.pow 6)).add ((a.add (.const 1)).mul (h.pow 2))).add
      (b.add (.const 1))) 1
  have hz := column_program zValue (fun h a b =>
    ((RN.const 10).mul (h.pow 6)).sub
      (((b.add (.const 1)).mul (h.pow 2)).add ((a.add (.const 1)).mul h))) 2
  exact (hx.append hy).append hz

theorem collect_front (e : Code → ℕ → Code) (s : Code) (n : ℕ) :
    Collect.collect e s (n+1) =
      e s 0 ++ Collect.collect (fun x k => e x (k+1)) s n := by
  induction n with
  | zero => simp [Collect.collect]
  | succ n ih =>
    rw [Collect.collect,ih,List.append_assoc]
    rfl

theorem collect_column (e : Code → ℕ → Code) (s : Code) {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ k : Fin n, e s k.val = unary (f k)) :
    Collect.collect e s n = column f := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [collect_front,column,← h 0]
    exact congrArg (List.append (e s 0))
      (ih (fun x k => e x (k+1)) (fun i => f i.succ) (fun i => h i.succ))

theorem columns_encode (d : Gadget) : emitColumns (TriangleCode.encode d) = columns d := by
  simp only [emitColumns,emitColumn,(fields_encode d).2,columns]

  exact congrArg₂ List.append
    (congrArg₂ List.append
      (collect_column (emitRow xValue 0) (TriangleCode.encode d) d.raw.X
        (fun k => congrArg unary (entry_encode d k).1))
      (collect_column (emitRow yValue 1) (TriangleCode.encode d) d.raw.Y
        (fun k => congrArg unary (entry_encode d k).2.1)))
    (collect_column (emitRow zValue 2) (TriangleCode.encode d) d.raw.Z
      (fun k => congrArg unary (entry_encode d k).2.2))

/-- All row calculations, normalization and witness transport are included.
Recognition of canonical triangle tables is supplied by Check.bad_iff below. -/
noncomputable def costOfRecognition {bad : Code → ℕ} (hp : NatPoly bad)
    (hb : ∀ s, bad s = 0 ↔ ∃ d, TriangleCode.encode d = s) :
    Cost standard TriangleCode.numeric TriangleCode.partWitness inst witness :=
  costOfBuild (by
    simp only [TriangleCode.numeric,StrongMatching.numeric]
    exact poly_congr (assemble_poly hp columns_program.toPoly)
      (assemble_correct hb columns_encode))

namespace Check

def total (n : ℕ) (f : ℕ → ℕ) := ∑ i : Fin n, f i.val

theorem total_zero {n : ℕ} {f : ℕ → ℕ} : total n f = 0 ↔ ∀ i : Fin n, f i.val = 0 := by
  simp [total]

theorem sum_program {n : Code → ℕ} (hn : RN n) (f : Code → ℕ → ℕ)
    (hf : RN (fun s => f (rest s) (splitTime s).1)) :
    RN (fun s => total (n s) (f s)) := by
  let e := fun s k => clock (f s k)
  apply (Collect.reusable (e := e) hf hn).congr
  intro s
  change Collect.collect e s (n s) = clock (total (n s) (f s))
  generalize n s = k
  induction k with
  | zero => simp [Collect.collect,total,clock]
  | succ k ih =>
    rw [Collect.collect,ih]
    simp [e,total,Fin.sum_univ_castSucc,clock]

def diff (a b : ℕ) := (a-b)+(b-a)
def eqBit (a b : ℕ) := 1 - diff a b

@[simp] theorem diff_zero (a b : ℕ) : diff a b = 0 ↔ a = b := by unfold diff; omega
theorem bit_eq (a b : ℕ) : eqBit a b = if a = b then 1 else 0 := by
  unfold eqBit diff; split <;> omega

def edgeError (n a b : ℕ) (f g : ℕ → ℕ) :=
  total n fun i => (f i+1-a) + (g i+1-b) +
    total n (fun j => eqBit (f i) (f j) * eqBit (g i) (g j) * diff i j)

def count (n : ℕ) (f : ℕ → ℕ) (t : ℕ) := total n (fun i => eqBit (f i) t)

def degreeError (n a : ℕ) (f g : ℕ → ℕ) :=
  total a fun t => diff (count n f t) (count n g t) + (1 - count n f t)

def Matches {a b n : ℕ} (r : TriangleCode.Rows a b n) (f g : ℕ → ℕ) :=
  ∀ i : Fin n, f i.val = (r i).1.val ∧ g i.val = (r i).2.val

theorem edge_iff {n a b : ℕ} {f g : ℕ → ℕ} :
    edgeError n a b f g = 0 ↔
      ∃ r : TriangleCode.Rows a b n, Function.Injective r ∧ Matches r f g := by
  simp only [edgeError,total_zero,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    let r : TriangleCode.Rows a b n := fun i =>
      (⟨f i.val,(h i).1.1⟩,⟨g i.val,(h i).1.2⟩)
    refine ⟨r,?_,fun i => ⟨rfl,rfl⟩⟩
    intro i j e
    have u : f i.val = f j.val := congrArg (fun p => p.1.val) e
    have v : g i.val = g j.val := congrArg (fun p => p.2.val) e
    apply Fin.ext
    simpa [bit_eq,u,v] using (h i).2 j
  · rintro ⟨r,hr,h⟩ i
    refine ⟨⟨by rw [(h i).1]; exact (r i).1.isLt,
      by rw [(h i).2]; exact (r i).2.isLt⟩,fun j => ?_⟩
    rw [bit_eq,bit_eq]
    split
    next u =>
      split
      next v =>
        have e : i = j := hr (Prod.ext (Fin.ext ((h i).1.symm.trans (u.trans (h j).1)))
          (Fin.ext ((h i).2.symm.trans (v.trans (h j).2))))
        simp [e,diff]
      next => simp
    next => simp

theorem count_eq {n a : ℕ} {f : ℕ → ℕ} {r : Fin n → Fin a}
    (h : ∀ i, f i.val = (r i).val) (t : Fin a) :
    count n f t.val = (Finset.univ.filter fun i => r i = t).card := by
  simp [count,total,bit_eq,h,Fin.val_inj,Finset.sum_boole]

theorem degree_iff {n a : ℕ} {f g : ℕ → ℕ} {r s : Fin n → Fin a}
    (hr : ∀ i, f i.val = (r i).val) (hs : ∀ i, g i.val = (s i).val) :
    degreeError n a f g = 0 ↔ Balanced r s ∧ Function.Surjective r := by
  simp only [degreeError,total_zero,Nat.add_eq_zero_iff,diff_zero,Nat.sub_eq_zero_iff_le,
    count_eq hr,count_eq hs, Nat.one_le_iff_ne_zero,
    Finset.card_ne_zero,Finset.filter_nonempty_iff,Finset.mem_univ,true_and,
    forall_and,Balanced,Function.Surjective]

def Vec (f : Code → ℕ → ℕ) := ∀ {x : Code → Code} {k : Code → ℕ},
    Reusable x → RN k → RN (fun s => f (x s) (k s))

variable {n a b : Code → ℕ} {f g : Code → ℕ → ℕ}

theorem liftRN (h : RN n) : RN (fun s => n (rest s)) :=
  Reusable.tailCode.comp h

theorem counter : RN (fun s => (splitTime s).1) := Reusable.headCount

theorem diffRN (ha : RN a) (hb : RN b) : RN (fun s => diff (a s) (b s)) :=
  (ha.sub hb).add (hb.sub ha)

theorem eqRN (ha : RN a) (hb : RN b) : RN (fun s => eqBit (a s) (b s)) :=
  (RN.const 1).sub (diffRN ha hb)

theorem edge_program (hn : RN n) (ha : RN a) (hb : RN b) (hf : Vec f) (hg : Vec g) :
    RN (fun s => edgeError (n s) (a s) (b s) (f s) (g s)) := by
  unfold edgeError
  refine sum_program hn _ ?_
  have hi := hf Reusable.tailCode counter
  have hj := hg Reusable.tailCode counter
  refine RN.add (((hi.add (.const 1)).sub (liftRN ha)).add
    ((hj.add (.const 1)).sub (liftRN hb))) ?_
  refine sum_program (liftRN hn) _ ?_
  have ht := Reusable.tailCode.comp Reusable.tailCode
  exact ((eqRN (liftRN hi) (hf ht counter)).mul (eqRN (liftRN hj) (hg ht counter))).mul
    (diffRN (liftRN counter) counter)

theorem count_program (hn : RN n) (hf : Vec f) :
    RN (fun s => count (n (rest s)) (f (rest s)) (splitTime s).1) := by
  unfold count
  refine sum_program (liftRN hn) _ ?_
  exact eqRN (hf (Reusable.tailCode.comp Reusable.tailCode) counter) (liftRN counter)

theorem degree_program (hn : RN n) (ha : RN a) (hf : Vec f) (hg : Vec g) :
    RN (fun s => degreeError (n s) (a s) (f s) (g s)) := by
  unfold degreeError
  refine sum_program ha _ ?_
  have h := count_program hn hf
  exact (diffRN h (count_program hn hg)).add ((RN.const 1).sub h)

def coord (t j : ℕ) (s : Code) (i : ℕ) := number (2*i+j) (table s t)

theorem coord_program (t j : ℕ) : Vec (coord t j) := by
  intro x k hx hk
  have hn := (RN.const 3).lookup hx
  have ht := (((RN.const 2).mul hn).mul (.const t)).seek ((RN.const 4).seek hx)
  exact (((RN.const 2).mul hk).add (.const j)).lookup ht

def width (n : ℕ) (f g : ℕ → ℕ) := total n (fun i => f i + 1 + (g i + 1))

theorem width_program (hn : RN n) (hf : Vec f) (hg : Vec g) :
    RN (fun s => width (n s) (f s) (g s)) := by
  unfold width
  refine sum_program hn _ ?_
  exact ((hf Reusable.tailCode counter).add (.const 1)).add
    ((hg Reusable.tailCode counter).add (.const 1))

def checkGraph (u v w n : ℕ) (x x' y y' z z' : ℕ → ℕ) :=
  (1-n) + (edgeError n u w x x' + (edgeError n v w y y' + (edgeError n u v z z' +
    (degreeError n u x z + (degreeError n v y z' + degreeError n w x' y')))))

theorem graph_iff {u v w n : ℕ} {x x' y y' z z' : ℕ → ℕ} :
    checkGraph u v w n x x' y y' z z' = 0 ↔
      ∃ G : Graph u v w n n n, 0 < n ∧ G.balance ∧ G.covered ∧
        Matches G.X x x' ∧ Matches G.Y y y' ∧ Matches G.Z z z' := by
  simp only [checkGraph,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le,edge_iff]
  constructor
  · rintro ⟨h,⟨X,hx,mx⟩,⟨Y,hy,my⟩,⟨Z,hz,mz⟩,a,b,c⟩
    obtain ⟨a₁,a₂⟩ := (degree_iff (r := fun i => (X i).1) (s := fun i => (Z i).1)
      (fun i => (mx i).1) (fun i => (mz i).1)).mp a
    obtain ⟨b₁,b₂⟩ := (degree_iff (r := fun i => (Y i).1) (s := fun i => (Z i).2)
      (fun i => (my i).1) (fun i => (mz i).2)).mp b
    obtain ⟨c₁,c₂⟩ := (degree_iff (r := fun i => (X i).2) (s := fun i => (Y i).2)
      (fun i => (mx i).2) (fun i => (my i).2)).mp c
    exact ⟨⟨X,Y,Z,hx,hy,hz⟩,h,⟨a₁,b₁,c₁⟩,⟨a₂,b₂,c₂⟩,mx,my,mz⟩
  · rintro ⟨G,h,⟨a,b,c⟩,⟨i,j,k⟩,mx,my,mz⟩
    exact ⟨h,⟨G.X,G.sx,mx⟩,⟨G.Y,G.sy,my⟩,⟨G.Z,G.sz,mz⟩,
      (degree_iff (r := fun l => (G.X l).1) (s := fun l => (G.Z l).1)
        (fun l => (mx l).1) (fun l => (mz l).1)).mpr ⟨a,i⟩,
      (degree_iff (r := fun l => (G.Y l).1) (s := fun l => (G.Z l).2)
        (fun l => (my l).1) (fun l => (mz l).2)).mpr ⟨b,j⟩,
      (degree_iff (r := fun l => (G.X l).2) (s := fun l => (G.Y l).2)
        (fun l => (mx l).2) (fun l => (my l).2)).mpr ⟨c,k⟩⟩

/-- A missing terminator may still return a number. Reconstruct a field only
when the original input contains enough bits for its canonical encoding. -/
def Reads (s x t : Code) := x.length ≤ s.length → s = x ++ t

theorem Reads.seq {s x t y r : Code} (h : Reads s x t) (g : Reads t y r) :
    Reads s (x ++ y) r := by
  intro a
  rw [List.length_append] at a
  have e := h (by omega)
  rw [e,List.length_append] at a
  rw [e,g (by omega),List.append_assoc]

theorem Reads.exact {s x t : Code} (h : Reads s x t) (e : x.length = s.length) :
    x = s := by
  have a := h e.le
  have b := congrArg List.length a
  rw [List.length_append] at b
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [ht] using a.symm

theorem read_one (s : Code) : Reads s (unary (splitTime s).1) (rest s) := by
  induction s with
  | nil => simp [Reads,unary,splitTime]
  | cons v s ih =>
    cases v
    · intro _; rfl
    · intro h
      change (true :: unary (splitTime s).1).length ≤ (true :: s).length at h
      exact congrArg (List.cons true) (ih (Nat.le_of_succ_le_succ h))

theorem read_header (s : Code) :
    Reads s (unary (number 0 s) ++ unary (number 1 s) ++ unary (number 2 s) ++
      unary (number 3 s)) (table s 0) := by
  simp only [table,Nat.mul_zero,Function.iterate_zero_apply]
  exact (((read_one s).seq (read_one (rest s))).seq (read_one (rest (rest s)))).seq
    (read_one (rest (rest (rest s))))

theorem read_edges {a b n : ℕ} (r : TriangleCode.Rows a b n) (s : Code)
    (h : Matches r (fun i => number (2*i+0) s) (fun i => number (2*i+1) s)) :
    Reads s (rows r) (rest^[2*n] s) := by
  induction n generalizing s with
  | zero => intro _; rfl
  | succ n ih =>
    have h0 := h 0
    change (splitTime s).1 = _ ∧ (splitTime (rest s)).1 = _ at h0
    rw [rows,← h0.1,← h0.2,Nat.mul_succ,Function.iterate_add_apply]
    refine ((read_one s).seq (read_one (rest s))).seq (ih (Fin.tail r) _ ?_)
    intro i
    have hi := h i.succ
    simp only [Fin.val_succ,Nat.mul_succ,Nat.add_zero,number,Fin.tail] at hi ⊢
    rw [show 2*i.val+2+1 = (2*i.val+1)+2 by omega,
      Function.iterate_add_apply rest (2*i.val) 2,
      Function.iterate_add_apply rest (2*i.val+1) 2] at hi
    exact hi

theorem width_rows {a b n : ℕ} {r : TriangleCode.Rows a b n} {x y : ℕ → ℕ}
    (h : Matches r x y) : width n x y = (rows r).length := by
  have len {k : ℕ} (p : TriangleCode.Rows a b k) :
      (rows p).length = ∑ i : Fin k, ((p i).1.val + 1 + ((p i).2.val + 1)) := by
    induction k with
    | zero => simp [rows]
    | succ k ih =>
      rw [rows,List.length_append,List.length_append,TriangleCode.unary_length,
        TriangleCode.unary_length,ih,Fin.sum_univ_succ]
      rfl
  rw [len]
  unfold width total
  apply Finset.sum_congr rfl
  intro i _
  simp only [(h i).1,(h i).2]

def graphError (s : Code) :=
  checkGraph (number 0 s) (number 1 s) (number 2 s) (number 3 s)
    (coord 0 0 s) (coord 0 1 s) (coord 1 0 s) (coord 1 1 s) (coord 2 0 s) (coord 2 1 s)

def expected (s : Code) :=
  number 0 s + number 1 s + number 2 s + number 3 s + 4 +
    width (number 3 s) (coord 0 0 s) (coord 0 1 s) +
    width (number 3 s) (coord 1 0 s) (coord 1 1 s) +
    width (number 3 s) (coord 2 0 s) (coord 2 1 s)

def bad (s : Code) := graphError s + diff (expected s) s.length

theorem bad_program : NatPoly bad := by
  have h (k : ℕ) : RN (number k) := (RN.const k).lookup Reusable.self
  have hg : RN graphError :=
    ((RN.const 1).sub (h 3)).add
      ((edge_program (h 3) (h 0) (h 2) (coord_program 0 0) (coord_program 0 1)).add
      ((edge_program (h 3) (h 1) (h 2) (coord_program 1 0) (coord_program 1 1)).add
      ((edge_program (h 3) (h 0) (h 1) (coord_program 2 0) (coord_program 2 1)).add
      ((degree_program (h 3) (h 0) (coord_program 0 0) (coord_program 2 0)).add
      ((degree_program (h 3) (h 1) (coord_program 1 0) (coord_program 2 1)).add
        (degree_program (h 3) (h 2) (coord_program 0 1) (coord_program 1 1)))))))
  have hw (t : ℕ) := width_program (h 3) (coord_program t 0) (coord_program t 1)
  have len : RN expected :=
    (((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (.const 4)).add (hw 0)).add
      (hw 1)).add (hw 2)
  exact Reusable.toPoly (hg.add (diffRN len Reusable.self.length))

theorem next_table (s : Code) (t : ℕ) : rest^[2*number 3 s] (table s t) = table s (t+1) := by
  unfold table
  rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply]

theorem sound (s : Code) (h : bad s = 0) : ∃ d, TriangleCode.encode d = s := by
  rw [bad,Nat.add_eq_zero_iff,diff_zero] at h
  obtain ⟨G,hp,hb,hc,hx,hy,hz⟩ := graph_iff.mp h.1
  let d : Gadget := ⟨_,_,_,_,G,hp,hb,hc⟩
  have rx := read_edges G.X (table s 0) hx
  have ry := read_edges G.Y (table s 1) hy
  have rz := read_edges G.Z (table s 2) hz
  rw [next_table] at rx ry
  refine ⟨d,((((read_header s).seq rx).seq ry).seq rz).exact ?_⟩
  have e := h.2
  rw [expected,width_rows hx,width_rows hy,width_rows hz] at e
  simp only [List.length_append,TriangleCode.unary_length]
  omega

theorem complete (d : Gadget) : bad (TriangleCode.encode d) = 0 := by
  let s := TriangleCode.encode d
  have hu : number 0 s = d.u := by simp [s,number,TriangleCode.encode,List.append_assoc]
  have hv : number 1 s = d.v := by simp [s,number,TriangleCode.encode,List.append_assoc,rest]
  have hw : number 2 s = d.w := by
    simp [s,number,TriangleCode.encode,List.append_assoc,Function.iterate_succ_apply',rest]
  have hn : number 3 s = d.n := (fields_encode d).2
  obtain ⟨tx,ty,tz⟩ := tables_encode d
  have hx : Matches d.graph.X (coord 0 0 s) (coord 0 1 s) := by
    intro i
    simp only [coord,s,tx,Nat.add_zero]
    exact lookup_rows _ _ _
  have hy : Matches d.graph.Y (coord 1 0 s) (coord 1 1 s) := by
    intro i
    simp only [coord,s,ty,Nat.add_zero]
    exact lookup_rows _ _ _
  have hz : Matches d.graph.Z (coord 2 0 s) (coord 2 1 s) := by
    intro i
    simp only [coord,s,tz,Nat.add_zero]
    simpa only [List.append_nil] using lookup_rows d.graph.Z [] i
  change bad s = 0
  rw [bad,Nat.add_eq_zero_iff,diff_zero,graphError,expected,hu,hv,hw,hn]
  refine ⟨graph_iff.mpr ⟨d.graph,d.positive,d.balanced,d.covered,hx,hy,hz⟩,?_⟩
  rw [width_rows hx,width_rows hy,width_rows hz]
  simp only [s,TriangleCode.encode,List.length_append,TriangleCode.unary_length]
  omega

theorem bad_iff (s : Code) : bad s = 0 ↔ ∃ d, TriangleCode.encode d = s := by
  refine ⟨sound s,?_⟩
  rintro ⟨d,rfl⟩
  exact complete d

end Check


/-- Total over all strings, with no hypothesis on the parser or on a
supplied partition. The sender's specification applies to valid witnesses. -/
noncomputable def numeric_cost :
    Cost standard TriangleCode.numeric TriangleCode.partWitness inst witness :=
  costOfRecognition Check.bad_program Check.bad_iff

noncomputable def route_cost {S T : Code → Type}
    {first : Stage S T} {second : Stage T Part}
    {src : WitnessCode S} {mid : WitnessCode T}
    (a : StageCost standard first src mid)
    (b : StageCost standard second mid TriangleCode.partWitness) :
    Cost standard (TriangleCode.route first second).result src inst witness :=
  (TriangleCode.route first second).cost (edge := TriangleCode.partWitness) a b numeric_cost

end TemporalFiber.NumericProgram
