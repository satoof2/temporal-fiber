module
public import TemporalFiber.TriangleStage
public import TemporalFiber.PositiveCost

@[expose] public section
noncomputable section
namespace TemporalFiber.TriangleStageCost
open ComplexityClasses TriangleGlue TriangleEquiv TriangleStage
open PositiveSAT hiding source build sourceEquiv impossible
open scoped Classical

variable (F : PositiveSAT.Pos)

def tiles : List (Tile F) :=
  [false,true].flatMap fun b => (raw F).filterMap fun a =>
    if h : a ∈ cells F b then some ⟨(b,a),h⟩ else none

theorem tiles_complete (s : Tile F) : s ∈ tiles F := by
  obtain ⟨⟨b,a⟩,h⟩ := s
  refine List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_filterMap.mpr
    ⟨a,raw_mem F a,?_⟩⟩
  simp [h]

def matchesRow (w : Word F.vars) (i : I F) (s : Tile F) : Bool :=
  decide (w s.val.2.1 = s.val.1 ∧ idx F s 2 = i)

def row (w : Word F.vars) (i : I F) : I F × I F :=
  match (tiles F).find? (matchesRow F w i) with
  | none => (i,i)
  | some s => (idx F s 1, idx F s 0)

theorem row_correct (w : Solution F) (i : I F) :
    row F w.val i = ((assignmentEquiv F w).val.1 i, (assignmentEquiv F w).val.2 i) := by
  unfold row
  cases h : (tiles F).find? (matchesRow F w.val i) with
  | none =>
    obtain ⟨s,hs,_⟩ := forward_exact F w 2 i
    exact (List.find?_eq_none.mp h s (tiles_complete F s) (decide_eq_true hs)).elim
  | some s =>
    have hs := List.find?_some h
    simp only [matchesRow, decide_eq_true_eq] at hs
    obtain ⟨ha,hb⟩ := (forward_lookup w s).mp hs.1
    rw [hs.2] at ha hb
    exact Prod.ext ha.symm hb.symm

def emit (x : Code) (w : Word (source x).vars) : Code :=
  TriangleCode.pair (build x) (TriangleCode.rows (row (source x) w))

theorem cast_code (y : Code) (D : StrongMatching.Gadget) (h : D = TriangleCode.decode y)
    (p : D.graph.Partition) :
    TriangleCode.partWitness y
      (Equiv.cast (congrArg (fun A : StrongMatching.Gadget => A.graph.Partition) h) p) =
      TriangleCode.pair y (TriangleCode.rows fun i => (p.val.1 i,p.val.2 i)) := by
  subst D
  rfl

def payload (D : StrongMatching.Gadget) (p : D.graph.Partition) :=
  TriangleCode.rows fun i => (p.val.1 i,p.val.2 i)

theorem transport_code (D : StrongMatching.Gadget) (p : D.graph.Partition) :
    TriangleCode.partWitness (TriangleCode.encode D) (transport D p) =
      TriangleCode.pair (TriangleCode.encode D) (payload D p) :=
  cast_code _ D (TriangleCode.decode_encode D).symm p

theorem solution_payload (w : Solution F) :
    TriangleCode.rows (row F w.val) = payload (buildGadget F) (assignmentEquiv F w) :=
  congrArg TriangleCode.rows (funext (row_correct F w))

private theorem compose_code {A B C D : Type} (a : A ≃ B) (b : B ≃ C) (c : C ≃ D)
    (out : D → Code) (s : A) (z : Code) (h : z = out (c (b (a s)))) :
    z = out (((a.trans b).trans c) s) := h

theorem emit_correct (x : Code) (s : PosSol x) :
    emit x (sourceEquiv x s).val =
      TriangleCode.partWitness (second.run x) (second.equiv x s) := by
  let w := sourceEquiv x s
  exact compose_code (sourceEquiv x) (assignmentEquiv (source x))
    (transport (buildGadget (source x))) (TriangleCode.partWitness (build x)) s
    (emit x w.val) ((congrArg (TriangleCode.pair (build x)) (solution_payload _ w)).trans
      (transport_code (buildGadget (source x)) (assignmentEquiv _ w)).symm)

def send (z : Code) : Code :=
  let p := TriangleCode.unpair z
  emit p.1 fun i => p.2[i.val]?.getD false

theorem unary_eq (n : ℕ) : PositiveSAT.unary n = TriangleCode.unary n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: PositiveSAT.unary n = _
    rw [ih,TriangleCode.unary]

private def decodedEquiv (o : Option PositiveSAT.Pos) :
    Solutions (size := fun F : PositiveSAT.Pos => F.vars) posSat o ≃ Solution (o.getD impossible) := by
  cases o with
  | some F => exact Equiv.refl _
  | none =>
    change Empty ≃ {v // posSat impossible v}
    have bad (s : {v // posSat impossible v}) := impossible_unsat s.val s.property
    exact ⟨Empty.elim, fun s => (bad s).elim, (fun a => nomatch a), fun s => (bad s).elim⟩

private theorem decoded_bits (o : Option PositiveSAT.Pos)
    (s : Solutions (size := fun F : PositiveSAT.Pos => F.vars) posSat o) :
    bits (size := fun F : PositiveSAT.Pos => F.vars) posSat o s =
      List.ofFn (decodedEquiv o s).val := by
  cases o with
  | none => exact nomatch s
  | some F => rfl

theorem witness_bits (x : Code) (s : PosSol x) :
    posWitness x s = TriangleCode.pair x (List.ofFn (sourceEquiv x s).val) := by
  unfold posWitness PositiveSAT.pair TriangleCode.pair
  rw [unary_eq]
  exact congrArg (fun z => TriangleCode.unary x.length ++ x ++ z) (decoded_bits (decodePos x) s)

theorem send_correct (x : Code) (s : PosSol x) :
    send (posWitness x s) = TriangleCode.partWitness (second.run x) (second.equiv x s) := by
  rw [witness_bits,send,TriangleCode.unpair_pair,← emit_correct]
  apply congrArg (emit x)
  funext i
  simp

def sendLength : Poly :=
  (((tablePoly.add (.const 1)).add tablePoly).add (edgePoly.mul (edgePoly.add edgePoly)))

theorem send_bound (z : Code) : (send z).length ≤ sendLength.eval z.length := by
  have rest (a : Code) : (TriangleCode.readNat a).2.length ≤ a.length := by
    induction a with
    | nil => exact le_rfl
    | cons b a ih =>
      cases b
      · exact Nat.le_succ _
      · exact ih.trans (Nat.le_succ _)
  let x := (TriangleCode.unpair z).1
  have hx : x.length ≤ z.length :=
    by simp only [x,TriangleCode.unpair,List.length_take]; exact (min_le_right _ _).trans (rest z)
  have ht := (table_bound x).trans (tablePoly.mono hx)
  have he := (edge_bound x).trans (edgePoly.mono hx)
  rw [decode_build] at he
  simp only [send,emit,TriangleCode.pair,List.length_append,TriangleCode.unary_length]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ht 1) ht)
    ((TriangleCode.rows_length _).trans (Nat.mul_le_mul he (Nat.add_le_add he he)))


/-- A position in a deduplicated table is recovered by first occurrence. -/
theorem rank_get {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) (i : Fin xs.length) : xs.idxOf (xs.get i) = i.val := by
  have lt := List.idxOf_lt_length_of_mem (xs.get_mem i)
  have eq : xs.get ⟨_,lt⟩ = xs.get i := List.getElem_idxOf lt
  exact congrArg Fin.val (List.nodup_iff_injective_get.mp h eq)

def edgeRank (c : Hue) (s : Tile F) := (edges F c).idxOf (line F s c)

theorem edgeRank_eq (c : Hue) (s : Tile F) : edgeRank F c s = (idx F s c).val := by
  unfold edgeRank
  rw [← lookup_idx F s c]
  exact rank_get (xs := edges F c) (ordered_nd _) (Fin.cast (edge_length F c).symm (idx F s c))

def endpoints (c : Hue) (a : Arc F) : ℕ × ℕ :=
  ((vertices F c).idxOf a.1, (vertices F (c+1)).idxOf a.2)

theorem endpoints_eq (c : Hue) (i : I F) :
    endpoints F c (fetch F c i) =
      ((TriangleGlue.pair F c i).1.val,(TriangleGlue.pair F c i).2.val) := by
  rw [← pair_spec F c i]
  exact Prod.ext (rank_get (xs := vertices F c) (ordered_nd _) _)
    (rank_get (xs := vertices F (c+1)) (ordered_nd _) _)

def putRow (p : ℕ × ℕ) := TriangleCode.unary p.1 ++ TriangleCode.unary p.2

theorem scan_rows {a b n : ℕ} (f : TriangleCode.Rows a b n) (g : Fin n → ℕ × ℕ)
    (h : ∀ i, g i = ((f i).1.val,(f i).2.val)) :
    (List.finRange n).flatMap (fun i => putRow (g i)) = TriangleCode.rows f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,h]
    exact congrArg (fun t => putRow ((f 0).1.val,(f 0).2.val) ++ t)
      (ih (Fin.tail f) (Fin.tail g) (fun i => h i.succ))

def table (c : Hue) (flip : Bool) : Code :=
  (edges F c).flatMap fun a =>
    let p := endpoints F c a
    putRow (if flip then p.swap else p)

theorem scan_edges (c : Hue) (f : Arc F → Code) :
    (edges F c).flatMap f = (List.finRange (N F)).flatMap (fun i => f (fetch F c i)) := by
  have eq : (List.finRange (N F)).map (fetch F c) = edges F c := by
    apply List.ext_getElem
    · simp [edge_length]
    · intro i hi hj
      simp [fetch]
  conv => lhs; rw [← eq]
  rw [List.flatMap_map]

def buildScan (x : Code) : Code :=
  let A := source x
  TriangleCode.unary (vertices A 0).length ++ TriangleCode.unary (vertices A 1).length ++
    TriangleCode.unary (vertices A 2).length ++ TriangleCode.unary (edges A 0).length ++
    table A 2 true ++ table A 1 false ++ table A 0 false

theorem buildScan_eq (x : Code) : buildScan x = build x := by
  let A := source x
  have direct (c : Hue) : table A c false = TriangleCode.rows (TriangleGlue.pair A c) := by
    unfold table
    rw [scan_edges]
    exact scan_rows _ (fun i => endpoints A c (fetch A c i)) (endpoints_eq A c)
  have rev : table A 2 true = TriangleCode.rows (fun i => (TriangleGlue.pair A 2 i).swap) := by
    unfold table
    rw [scan_edges]
    exact scan_rows _ (fun i => (endpoints A 2 (fetch A 2 i)).swap)
      (fun i => congrArg Prod.swap (endpoints_eq A 2 i))
  simp only [buildScan,edge_length,show source x = A from rfl,rev,direct]
  rfl

/-- Search by the actual edge. If no tile matches, repeat its rank as in `row`. -/
def scanRow (w : Word F.vars) (a : Arc F) : ℕ × ℕ :=
  match (tiles F).find? (fun s =>
      decide (w s.val.2.1 = s.val.1 ∧ line F s 2 = a)) with
  | none => let k := (edges F 2).idxOf a; (k,k)
  | some s => (edgeRank F 1 s,edgeRank F 0 s)

theorem scanRow_eq (w : Word F.vars) (i : I F) :
    scanRow F w (fetch F 2 i) = ((row F w i).1.val,(row F w i).2.val) := by
  have test : (fun s : Tile F =>
      decide (w s.val.2.1 = s.val.1 ∧ line F s 2 = fetch F 2 i)) = matchesRow F w i := by
    funext s
    simp only [matchesRow,← lookup_idx F s 2,(fetch_inj F 2).eq_iff]
  unfold scanRow row
  rw [test]
  cases (tiles F).find? (matchesRow F w i) with
  | none =>
    have hr : (edges F 2).idxOf (fetch F 2 i) = i.val :=
      rank_get (xs := edges F 2) (ordered_nd _) (Fin.cast (edge_length F 2).symm i)
    simp only [hr]
  | some s => exact Prod.ext (edgeRank_eq F 1 s) (edgeRank_eq F 0 s)

def sendScan (z : Code) : Code :=
  let p := TriangleCode.unpair z
  let A := source p.1
  let w : Word A.vars := fun i => p.2[i.val]?.getD false
  TriangleCode.pair (buildScan p.1)
    ((edges A 2).flatMap fun a => putRow (scanRow A w a))

theorem sendScan_eq (z : Code) : sendScan z = send z := by
  simp only [sendScan,send,emit,buildScan_eq,scan_edges]
  apply congrArg (TriangleCode.pair _)
  exact scan_rows _ (fun i => scanRow _ _ (fetch _ 2 i)) (scanRow_eq _ _)


namespace Parser
open PositiveSAT.Circuit BitPrograms
variable {D : Type} {d u : D → Code} {n : D → ℕ}

def tail (s : Code) := (splitTime s).2
def step (s : Code) := tail (tail (tail s))
def fieldOK (n : ℕ) (s : Code) := hasNat s && decide ((splitTime s).1 < n)
def tripleOK (n : ℕ) (s : Code) :=
  fieldOK n s && fieldOK n (tail s) && fieldOK n (tail (tail s))

theorem stepP : P step := (P.rest.seq P.rest).seq P.rest
theorem step_le (s : Code) : (step s).length ≤ s.length := by
  have h (a : Code) : (tail a).length ≤ a.length :=
    (Nat.le_add_left _ _).trans (split_bound a)
  exact (h _).trans ((h _).trans (h s))

theorem fieldP (a : C d u) (b : Circuit.N d n) :
    Bit d (fun x => fieldOK (n x) (u x)) := a.has.and (a.hd.lt b)

theorem tripleP (a : C d u) (b : Circuit.N d n) :
    Bit d (fun x => tripleOK (n x) (u x)) :=
  ((fieldP a b).and (fieldP a.rest b)).and (fieldP a.rest.rest b)

theorem field_iff (n : ℕ) (s : Code) :
    fieldOK n s = true ↔ ∃ i : Fin n, s = unary i.val ++ tail s := by
  simp only [fieldOK,Bool.and_eq_true,decide_eq_true_eq,hasNat_iff]
  constructor
  · exact fun h => ⟨⟨_,h.2⟩,h.1⟩
  · rintro ⟨i,h⟩
    have e := congrArg splitTime h
    rw [split_unary] at e
    exact ⟨by rw [e]; exact h,by rw [e]; exact i.isLt⟩

theorem triple_put {n : ℕ} (a : Triple n) (r : Code) :
    (triple n).put a ++ r =
      unary a.1.val ++ (unary a.2.1.val ++ (unary a.2.2.val ++ r)) := by
  simp [triple,Codec.prod,index]

theorem step_move {n : ℕ} (a : Triple n) (r : Code) :
    step ((triple n).put a ++ r) = r := by
  simp only [triple_put,step,tail,split_unary]

theorem triple_iff (n : ℕ) (s : Code) :
    tripleOK n s = true ↔ ∃ a r, True ∧ s = (triple n).put a ++ r := by
  simp only [tripleOK,Bool.and_eq_true,field_iff,triple_put]
  constructor
  · rintro ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨k,hk⟩⟩
    exact ⟨(i,j,k),_,trivial,hi.trans (congrArg (unary i.val ++ ·)
      (hj.trans (congrArg (unary j.val ++ ·) hk)))⟩
  · rintro ⟨a,r,_,rfl⟩
    simp only [tail,split_unary]
    exact ⟨⟨⟨a.1,rfl⟩,⟨a.2.1,rfl⟩⟩,⟨a.2.2,rfl⟩⟩

def layout (n : ℕ) (l : List (Triple n)) :=
  unary n ++ (unary l.length ++ l.flatMap (triple n).put)

def shape (s : Code) :=
  let m := (splitTime (splitTime s).2).1
  let t := (splitTime (splitTime s).2).2
  hasNat s && hasNat (splitTime s).2 &&
    decide (∀ j : Fin m, tripleOK (splitTime s).1 (step^[j.val] t) = true) &&
    decide (step^[m] t = [])

theorem shapeP (a : C d u) : Bit d (fun x => shape (u x)) := by
  have m := a.rest.hd
  have t := a.rest.rest
  have b := C.all m (fun z => tripleOK (splitTime (u z.1)).1
    (step^[z.2.val] (tail (tail (u z.1)))))
    (tripleP ((t.lift _).iter (indexN _ _) stepP step_le) (a.hd.lift _))
  apply (((a.has.and a.rest.has).and b).and (t.iter m stepP step_le).nz.not).eq
  intro x
  simp [shape,tail]
  rfl

theorem shape_iff (s : Code) : shape s = true ↔ ∃ n l, layout n l = s := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h,h'⟩,hs⟩,he⟩
    obtain ⟨l,e,_,t⟩ := (scan_list _ _ _ _ (triple_iff (splitTime s).1)
      step_move _ _ []).mp ⟨hs,he⟩
    rw [List.append_nil] at t
    refine ⟨_,l,?_⟩
    rw [layout,e,← t,← (hasNat_iff _).mp h',← (hasNat_iff _).mp h]
  · rintro ⟨n,l,rfl⟩
    rw [layout,split_unary,split_unary]
    have h (k : ℕ) (x : Code) : hasNat (unary k ++ x) = true := by
      rw [hasNat_iff,split_unary]
    have hh := (scan_list _ _ _ _ (triple_iff n) step_move l.length
      (l.flatMap (triple n).put) []).mpr ⟨l,rfl,fun _ _ => trivial,by simp⟩
    exact ⟨⟨⟨h _ _,h _ _⟩,hh.1⟩,hh.2⟩


def Test (d : D → Code) (p : D → Prop) :=
  ∃ b, Bit d b ∧ ∀ x, b x = true ↔ p x

variable {p q : D → Prop}

theorem Test.eq (a : Test d p) (h : ∀ x, p x ↔ q x) : Test d q :=
  (funext fun x => propext (h x)) ▸ a

theorem Test.and (a : Test d p) (b : Test d q) : Test d (fun x => p x ∧ q x) := by
  obtain ⟨_,ha,ea⟩ := a
  obtain ⟨_,hb,eb⟩ := b
  exact ⟨_,ha.and hb,by simp [ea,eb]⟩

theorem Test.not (a : Test d p) : Test d (fun x => ¬p x) := by
  obtain ⟨b,ha,ea⟩ := a
  exact ⟨_,ha.not,by intro x; dsimp only; rw [← ea]; simp⟩

theorem Test.or (a : Test d p) (b : Test d q) : Test d (fun x => p x ∨ q x) :=
  (a.not.and b.not).not.eq (by intro x; tauto)

theorem Test.iff (a : Test d p) (b : Test d q) : Test d (fun x => p x ↔ q x) :=
  ((a.and b).or (a.not.and b.not)).eq (by intro x; tauto)

theorem Test.all (hn : Circuit.N d n) (f : ∀ x, Fin (n x) → Prop)
    (a : Test (ctx d n) (fun z => f z.1 z.2)) :
    Test d (fun x => ∀ i, f x i) := by
  obtain ⟨_,h,e⟩ := a
  exact ⟨_,C.all hn _ h,by simp [e]⟩

theorem Test.some (hn : Circuit.N d n) (f : ∀ x, Fin (n x) → Prop)
    (a : Test (ctx d n) (fun z => f z.1 z.2)) :
    Test d (fun x => ∃ i, f x i) :=
  (Test.all hn (fun x i => ¬f x i) a.not).not.eq (by simp)

theorem sameN {m : D → ℕ} (a : Circuit.N d n) (b : Circuit.N d m) :
    Test d (fun x => n x = m x) := ⟨_,a.equal b,by simp⟩

variable {l : ∀ x, List (Triple (n x))}

structure Ready (d : D → Code) (n : D → ℕ) (l : ∀ x, List (Triple (n x))) : Prop where
  vars : Circuit.N d n
  count : Circuit.N d (fun x => (l x).length)
  body : C d (fun x => (l x).flatMap (triple (n x)).put)

theorem ready (a : C d (fun x => layout (n x) (l x))) : Ready d n l :=
  ⟨a.hd.eq (by simp [layout,split_unary]),a.rest.hd.eq (by simp [layout,split_unary]),
   a.rest.rest.eq (by simp [layout,split_unary])⟩

theorem Ready.lift (a : Ready d n l) (k : D → ℕ) :
    Ready (ctx d k) (fun z => n z.1) (fun z => l z.1) :=
  ⟨a.vars.lift _,a.count.lift _,a.body.lift _⟩

structure Fields (d : D → Code) (t : ∀ x, Triple (n x)) : Prop where
  first : Circuit.N d (fun x => (t x).1.val)
  second : Circuit.N d (fun x => (t x).2.1.val)
  third : Circuit.N d (fun x => (t x).2.2.val)

theorem Ready.fields (a : Ready d n l) (j : ∀ x, Fin (l x).length)
    (hj : Circuit.N d (fun x => (j x).val)) :
    Fields (n := n) d (fun x => (l x).get (j x)) := by
  have h := a.body.iter hj stepP step_le
  constructor
  · exact h.hd.eq (by intro x; dsimp only; rw [skip_list _ _ step_move _ (j x),triple_put,split_unary])
  · exact h.rest.hd.eq (by intro x; dsimp only; rw [skip_list _ _ step_move _ (j x),triple_put,split_unary,split_unary])
  · exact h.rest.rest.hd.eq (by intro x; dsimp only; rw [skip_list _ _ step_move _ (j x),triple_put,split_unary,split_unary,split_unary])

variable {t : ∀ x, Triple (n x)}

theorem Fields.mem (a : Fields (n := n) d t) (i : ∀ x, Fin (n x))
    (hi : Circuit.N d (fun x => (i x).val)) : Test d (fun x => i x ∈ names (t x)) :=
  ((sameN hi a.first).or ((sameN hi a.second).or (sameN hi a.third))).eq
    (by simp [names,Fin.ext_iff])

theorem Fields.distinct (a : Fields (n := n) d t) :
    Test d (fun x => (t x).1 ≠ (t x).2.1 ∧ (t x).1 ≠ (t x).2.2 ∧ (t x).2.1 ≠ (t x).2.2) :=
  ((sameN a.first a.second).not.and
    ((sameN a.first a.third).not.and (sameN a.second a.third).not)).eq
    (by simp [Ne,Fin.ext_iff])


theorem Ready.covers (a : Ready d n l) :
    Test d (fun x => ∀ i : Fin (n x), ∃ c ∈ l x, i ∈ names c) := by
  let m := fun z : Loop n => (l z.1).length
  have b := ((a.lift n).lift m).fields (fun z => z.2) (indexN (ctx d n) m)
  have c := b.mem (fun z => z.1.2) ((indexN d n).lift m)
  apply Test.all a.vars
  apply Test.eq (Test.some (a.lift n).count
    (fun z j => z.2 ∈ names ((l z.1).get j))
    c)
  intro z
  constructor
  · exact fun ⟨j,h⟩ => ⟨_,List.get_mem _ j,h⟩
  · rintro ⟨c,h,hc⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨j,hc⟩

theorem Ready.distinct (a : Ready d n l) :
    Test d (fun x => ∀ c ∈ l x, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2) := by
  have b := ((a.lift (fun x => (l x).length)).fields (fun z => z.2) (indexN d (fun x => (l x).length))).distinct
  apply (Test.all a.count (fun x j =>
    let c := (l x).get j
    c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2) b).eq
  intro x
  constructor
  · intro h c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact h j
  · exact fun h j => h _ (List.get_mem _ j)

theorem Ready.sameNames (a : Ready d n l) (i j : ∀ x, Fin (l x).length)
    (hi : Circuit.N d (fun x => (i x).val)) (hj : Circuit.N d (fun x => (j x).val)) :
    Test d (fun x => names ((l x).get (i x)) = names ((l x).get (j x))) := by
  have b := (a.lift n).fields (fun z => i z.1) (hi.lift n)
  have c := (a.lift n).fields (fun z => j z.1) (hj.lift n)
  exact (Test.all a.vars (fun x v =>
    v ∈ names ((l x).get (i x)) ↔ v ∈ names ((l x).get (j x)))
    ((b.mem (fun z => z.2) (indexN _ _)).iff
      (c.mem (fun z => z.2) (indexN _ _)))).eq (fun _ => Finset.ext_iff.symm)

theorem Ready.unique (a : Ready d n l) :
    Test d (fun x => ((l x).map names).Nodup) := by
  let m := fun x => (l x).length
  have b := (a.lift m).lift (fun z => m z.1)
  have i := (indexN d m).lift (fun z => m z.1)
  have j := indexN (ctx d m) (fun z => m z.1)
  have t := (b.sameNames (fun z => z.1.2) (fun z => z.2) i j).not.or (sameN i j)
  let f := fun x (i j : Fin (m x)) =>
    names ((l x).get i) ≠ names ((l x).get j) ∨ i.val = j.val
  apply (Test.all a.count (fun x i => ∀ j, f x i j)
    (Test.all (a.lift m).count (fun z j => f z.1 z.2 j) t)).eq
  intro x
  rw [List.nodup_iff_injective_get]
  simp only [Function.Injective,List.get_eq_getElem,List.getElem_map,Fin.ext_iff,
    f,m,← imp_iff_not_or]
  constructor
  · intro h i j e
    exact h (Fin.cast (List.length_map names) i) (Fin.cast (List.length_map names) j) e
  · intro h i j e
    exact @h (Fin.cast (List.length_map names).symm i) (Fin.cast (List.length_map names).symm j) e

theorem Ready.valid (a : Ready d n l) : Test d (fun x => PosOK (l x)) := by
  have h : Test d (fun x => l x ≠ []) :=
    (sameN a.count (Circuit.N.const _ 0)).not.eq (by simp)
  exact h.and (a.covers.and (a.distinct.and a.unique))

theorem bad_layout (k : ℕ) (cs : List (Triple k)) (h : ¬PosOK cs) :
    decodePos (layout k cs) = none := by
  have hr := (triple k).list.round cs []
  rw [List.append_nil] at hr
  change decodePos (unary k ++ (triple k).list.put cs) = none
  unfold decodePos Codec.decode
  simp only [formula,readNat_unary,Option.bind_some,hr,dite_eq_right h,Option.bind_none]

theorem normalize (a : C d (fun x => layout (n x) (l x))) :
    C d (fun x => encodePos (source (layout (n x) (l x)))) := by
  obtain ⟨b,hb,eb⟩ := (ready a).valid
  apply (hb.cond a (C.const _ (encodePos impossible))).eq
  intro x
  split
  · rename_i h
    let G : PositiveSAT.Pos := ⟨n x,l x,(eb x).mp h⟩
    change encodePos G = encodePos (source (encodePos G))
    simp [source]
  · rename_i h
    simp [source,bad_layout _ _ (mt (eb x).mpr h)]

theorem sourceP : P (fun x => encodePos (source x)) := by
  apply C.total
  apply (shapeP (C.id (fun x => x))).cases
  · let A := {x : Code // shape x = true}
    choose k cs he using fun z : A => (shape_iff z.val).mp z.property
    have a : C (fun z : A => z.val) (fun z => layout (k z) (cs z)) :=
      (C.id _).eq (fun z => (he z).symm)
    exact (normalize a).eq (fun z => by rw [he z])
  · apply (C.const _ (encodePos impossible)).eq
    intro z
    have hn : decodePos z.val = none := by
      cases e : decodePos z.val with
      | none => rfl
      | some G =>
        have hs := (shape_iff z.val).mpr ⟨G.vars,G.clauses,pos_canonical e⟩
        exact False.elim (Bool.noConfusion (z.property.symm.trans hs))
    simp [source,hn]

theorem source_program : ∃ t, StandardMachine.Program (fun x => encodePos (source x)) t :=
  sourceP.prog

theorem read_eq (s : Code) : TriangleCode.readNat s = splitTime s := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [TriangleCode.readNat,splitTime,ih]

theorem leftP (a : C d u) : C d (fun x => (TriangleCode.unpair (u x)).1) :=
  (a.rest.take a.hd).eq (by simp [TriangleCode.unpair,read_eq])

theorem rightP (a : C d u) : C d (fun x => (TriangleCode.unpair (u x)).2) :=
  (a.rest.drop a.hd).eq (by simp [TriangleCode.unpair,read_eq])

theorem sourceReady (a : C d u) :
    Ready d (fun x => (source (u x)).vars) (fun x => (source (u x)).clauses) :=
  ready (a.seq sourceP)

theorem sideP (a : Ready d n l) :
    Circuit.N d (fun x => TriangleTorus.L (l x).length) :=
  (a.count.add (Circuit.N.const _ 1)).mulConst 12

def assignment (z : Code) : Word (source (TriangleCode.unpair z).1).vars :=
  fun i => (TriangleCode.unpair z).2[i.val]?.getD false

theorem assignmentP (a : C d u) : C d (fun x => List.ofFn (assignment (u x))) := by
  let k := fun x => (source (TriangleCode.unpair (u x)).1).vars
  apply C.word (sourceReady (leftP a)).vars
  exact (((rightP a).lift k).drop (indexN d k)).bit.eq (by
    intro z
    simp [assignment,List.head?_drop])

def prepare (z : Code) : Code :=
  TriangleCode.pair (encodePos (source (TriangleCode.unpair z).1)) (List.ofFn (assignment z))

theorem prepareP : P prepare := by
  have a := C.id (fun x : Code => x)
  apply C.total
  apply (((leftP a).seq sourceP).pair (assignmentP a)).eq
  intro x
  rw [← Circuit.pair_eq]
  simp only [prepare,PositiveSAT.pair,TriangleCode.pair,unary_eq]

theorem prepare_program : ∃ t, StandardMachine.Program prepare t := prepareP.prog

theorem prepare_witness (x : Code) (s : PosSol x) :
    prepare (posWitness x s) = posWitness x s := by
  have e : encodePos (source x) = x := by
    unfold source
    cases h : decodePos x with
    | none => exact (invalidPos h).false s |>.elim
    | some G => exact pos_canonical h
  rw [witness_bits]
  simp [prepare,assignment,e]

end Parser

namespace Grid
open PositiveSAT.Circuit TemporalFiber.TriangleStageCost.Parser TriangleTorus
variable {D : Type} {d : D → Code} {G : D → PositiveSAT.Pos}

abbrev Input (d : D → Code) (G : D → PositiveSAT.Pos) :=
  Ready d (fun x => (G x).vars) (fun x => (G x).clauses)

structure Coord (d : D → Code) (G : D → PositiveSAT.Pos)
    (s : ∀ x, Cell (G x)) : Prop where
  varP : Circuit.N d (fun x => (s x).1.val)
  xP : Circuit.N d (fun x => (s x).2.1.val)
  yP : Circuit.N d (fun x => (s x).2.2.val)

variable {s : ∀ x, Cell (G x)}

theorem Coord.lift (a : Coord d G s) (k : D → ℕ) :
    Coord (ctx d k) (fun z => G z.1) (fun z => s z.1) :=
  ⟨a.varP.lift _,a.xP.lift _,a.yP.lift _⟩

theorem inc_val {m : ℕ} (z : Z m) :
    (z+1).val = if z.val+1 < L m then z.val+1 else 0 := by
  have h := ZMod.val_lt z
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < L m by unfold L; omega)]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [show z.val+1 = L m by omega,Nat.mod_self]

theorem incP {m : D → ℕ} {z : ∀ x, Z (m x)}
    (a : Circuit.N d (fun x => L (m x))) (b : Circuit.N d (fun x => (z x).val)) :
    Circuit.N d (fun x => (z x + 1).val) := by
  have t := b.add (Circuit.N.const _ 1)
  apply ((t.lt a).cond t (Circuit.N.const _ 0)).eq
  intro x
  simp only [inc_val,decide_eq_true_eq]
  split <;> rfl

theorem hole_val {m : ℕ} (j : Fin m) : (hole j).1.val = 12*(j.val+1) :=
  (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by unfold L; omega))

theorem holeTest (a : Input d G) (b : Coord d G s)
    (j : ∀ x, ClauseId (G x)) (hj : Circuit.N d (fun x => (j x).val)) :
    Test d (fun x => j x ∈ holes (G x) (s x).1 ∧ (s x).2 = hole (j x)) := by
  have mem := (a.fields j hj).mem (fun x => (s x).1) b.varP
  have hx := sameN b.xP ((hj.add (Circuit.N.const _ 1)).mulConst 12)
  have hy := sameN b.yP (Circuit.N.const _ 0)
  apply (mem.and (hx.and hy)).eq
  intro x
  have hm : j x ∈ holes (G x) (s x).1 ↔ (s x).1 ∈ names ((G x).clauses.get (j x)) :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [hm]
  rw [Prod.ext_iff,← (ZMod.val_injective _).eq_iff,← (ZMod.val_injective _).eq_iff
    (a := (s x).2.2),hole_val]
  simp [hole]

theorem posTest (a : Input d G) (b : Coord d G s) :
    Test d (fun x => TriangleTorus.Pos (holes (G x) (s x).1) (s x).2) := by
  let m := fun x => (G x).clauses.length
  have h := holeTest (G := fun z : Loop m => G z.1) (a.lift m) (b.lift m)
    (fun z => z.2) (indexN d m)
  exact (Test.some a.count (fun x j =>
    j ∈ holes (G x) (s x).1 ∧ (s x).2 = hole j) h).not.eq
    (by simp [TriangleTorus.Pos,Ne])

theorem cellTest (a : Input d G) (b : Coord d G s) (phase : Bool) :
    Test d (fun x => s x ∈ cells (G x) phase) := by
  have h := posTest a b
  cases phase with
  | true => exact h.eq (by simp [cells,alive])
  | false =>
    have hx : Coord d G (fun x => ((s x).1,(s x).2+e)) :=
      ⟨b.varP,incP (z := fun x => (s x).2.1) (sideP a) b.xP,
        b.yP.eq (by simp [e])⟩
    have hy : Coord d G (fun x => ((s x).1,(s x).2+f)) :=
      ⟨b.varP,b.xP.eq (by simp [f]),incP (z := fun x => (s x).2.2) (sideP a) b.yP⟩
    exact (h.and ((posTest a hx).and (posTest a hy))).eq (by simp [cells,alive,TriangleTorus.Neg])


theorem tab {k : D → ℕ} (h : Circuit.N d k) (g : ∀ x, Fin (k x) → Code)
    (a : C (ctx d k) (fun z => g z.1 z.2)) :
    C d (fun x => (List.finRange (k x)).flatMap (g x)) := by
  apply (C.tab h _ a).eq
  intro x
  have e : List.ofFn (g x) = (List.finRange (k x)).map (g x) := by
    apply List.ext_getElem <;> simp
  simpa only [cat,List.flatMap_def] using congrArg List.flatten e

theorem rawP (a : Input d G) (g : ∀ x, Cell (G x) → Code)
    (h : ∀ {B : Type} {w : B → Code} (p : B → D) (t : ∀ z, Cell (G (p z))),
      C w (fun z => d (p z)) → Input w (fun z => G (p z)) → Coord w (fun z => G (p z)) t →
      C w (fun z => g (p z) (t z))) :
    C d (fun x => (raw (G x)).flatMap (g x)) := by
  let n := fun x => (G x).vars
  let m := fun z : Loop n => L (G z.1).clauses.length
  let r := fun z : Loop m => m z.1
  have b := a.lift n
  have c := b.lift m
  have u := c.lift r
  have coords : Coord (ctx (ctx (ctx d n) m) r) (fun z => G z.1.1.1)
      (fun z => (z.1.1.2,(↑z.1.2.val,↑z.2.val))) := by
    refine ⟨((indexN d n).lift m).lift r,?_,?_⟩
    · apply ((indexN (ctx d n) m).lift r).eq
      intro z
      simp only [ZMod.val_natCast]
      exact congrArg BitPrograms.clock (Nat.mod_eq_of_lt z.1.2.isLt).symm
    · apply (indexN (ctx (ctx d n) m) r).eq
      intro z
      simp only [ZMod.val_natCast]
      exact congrArg BitPrograms.clock (Nat.mod_eq_of_lt z.2.isLt).symm
  have inner := h (fun z : Loop r => z.1.1.1)
    (fun z => (z.1.1.2,(↑z.1.2.val,↑z.2.val))) ((((C.id d).lift n).lift m).lift r) u coords
  have rows := tab (sideP c)
    (fun z j => g z.1.1 (z.1.2,(↑z.2.val,↑j.val))) inner
  have cols := tab (sideP b)
    (fun z i => (List.finRange (m z)).flatMap fun j =>
      g z.1 (z.2,(↑i.val,↑j.val))) rows
  apply (tab a.vars (fun x v => (List.finRange (L (G x).clauses.length)).flatMap fun i =>
    (List.finRange (L (G x).clauses.length)).flatMap fun j =>
      g x (v,(↑i.val,↑j.val))) cols).eq
  intro x
  simp only [raw,List.flatMap_assoc,List.flatMap_map]


theorem filteredP (a : Input d G) (phase : Bool) (g : ∀ x, Cell (G x) → Code)
    (h : ∀ {B : Type} {w : B → Code} (p : B → D) (t : ∀ z, Cell (G (p z))),
      C w (fun z => d (p z)) → Input w (fun z => G (p z)) → Coord w (fun z => G (p z)) t →
      C w (fun z => g (p z) (t z))) :
    C d (fun x => ((raw (G x)).filter (fun s => decide (s ∈ cells (G x) phase))).flatMap (g x)) := by
  have step := rawP a (fun x s => if s ∈ cells (G x) phase then g x s else []) (by
    intro B w p t orig u v
    obtain ⟨_,hb,eb⟩ := cellTest u v phase
    exact (hb.enable (h p t orig u v)).eq (by simp [eb]))
  apply step.eq
  intro x
  induction raw (G x) with
  | nil => rfl
  | cons s l ih => by_cases hs : s ∈ cells (G x) phase <;> simp [hs,ih]

def cellCode (H : PositiveSAT.Pos) (s : Cell H) :=
  unary s.1.val ++ unary s.2.1.val ++ unary s.2.2.val

def scan (phase : Bool) (x : Code) :=
  let H := source x
  ((raw H).filter (fun s => decide (s ∈ cells H phase))).flatMap (cellCode H)

theorem scanP (phase : Bool) : P (scan phase) := by
  apply C.total
  apply filteredP (G := source) (sourceReady (C.id (fun x => x))) phase (fun x => cellCode (source x))
  intro B w p t _orig u v
  exact (v.varP.unary.app v.xP.unary).app v.yP.unary

theorem scan_program (phase : Bool) : ∃ time, StandardMachine.Program (scan phase) time :=
  (scanP phase).prog

def given (z : Code) := source (TriangleCode.unpair z).1

def selected (phase : Bool) (z : Code) : Code :=
  ((raw (given z)).filter (fun s => decide (s ∈ cells (given z) phase))).flatMap fun s =>
    if assignment z s.1 = phase then cellCode (given z) s else []

theorem selectedP (phase : Bool) : P (selected phase) := by
  apply C.total
  apply filteredP (G := given) (sourceReady (leftP (C.id (fun z => z)))) phase
    (fun z s => if assignment z s.1 = phase then cellCode (given z) s else [])
  intro B w p t orig _ v
  have read := ((rightP orig).drop v.varP).bit
  have keep : Bit w (fun z => if phase then assignment (p z) (t z).1 else !assignment (p z) (t z).1) := by
    cases phase
    · exact read.not.eq (by simp [assignment,List.head?_drop])
    · exact read.eq (by simp [assignment,List.head?_drop])
  apply (keep.enable ((v.varP.unary.app v.xP.unary).app v.yP.unary)).eq
  intro z
  cases phase <;> simp [cellCode]

theorem selected_program (phase : Bool) :
    ∃ time, StandardMachine.Program (selected phase) time := (selectedP phase).prog


open BitPrograms

/-- A unary counter modulo three suffices for the colour of a grid point. -/
def residue (c : Hue) : Scanner Hue :=
  ⟨0,fun q _ => (q+1,none),fun q => some (decide (q = c))⟩

theorem residue_run (c q : Hue) (n : ℕ) :
    scanBits (residue c) q (clock n) = [decide (q + (n : Hue) = c)] := by
  induction n generalizing q with
  | zero => simp [clock,scanBits,residue]
  | succ n ih =>
    change scanBits (residue c) (q+1) (clock n) = _
    rw [ih,Nat.cast_succ,add_assoc,add_comm 1]

theorem paint_eq {m : ℕ} (p : V m) :
    paint p = ((p.1.val + (p.2.val + p.2.val) : ℕ) : Hue) := by
  let g := ZMod.castHom (show 3 ∣ L m from dvd_mul_of_dvd_left (by decide) _) Hue
  have cast (x : Z m) : g x = (x.val : Hue) := by
    rw [← map_natCast g x.val,ZMod.natCast_zmod_val]
  change g p.1 - g p.2 = _
  rw [cast,cast,Nat.cast_add,Nat.cast_add,sub_eq_add_neg]
  exact congrArg ((p.1.val : Hue) + ·) ((by decide : ∀ j : Hue, -j = j+j) _)

theorem colour (b : Coord d G s) (c : Hue) :
    Test d (fun x => paint (s x).2 = c) := by
  have h := (b.xP.add (b.yP.add b.yP)).seq (P.scan (residue c))
  refine ⟨fun x => decide (paint (s x).2 = c),h.eq ?_,by simp⟩
  intro x
  change scanBits (residue c) 0 (clock _) = _
  simp only [residue_run,zero_add,paint_eq]

theorem chooseN {p : D → Prop} [∀ x, Decidable (p x)] {u v : D → ℕ}
    (t : Test d p) (a : Circuit.N d u) (b : Circuit.N d v) :
    Circuit.N d (fun x => if p x then u x else v x) := by
  obtain ⟨_,h,e⟩ := t
  apply (h.cond a b).eq
  intro x
  simp only [e]
  split <;> rfl

theorem pointP (a : Input d G) (b : Coord d G s) (phase : Bool) (c : Hue) :
    Coord d G (fun x => ((s x).1,point phase (s x).2 c)) := by
  have z : Test d (fun x => c - paint (s x).2 = 0) :=
    (colour b c).eq (fun _ => (by decide : ∀ i j : Hue, i = j ↔ j - i = 0) _ _)
  have o : Test d (fun x => c - paint (s x).2 = 1) :=
    (colour b (c-1)).eq (fun _ => (by decide : ∀ i j : Hue, i = j-1 ↔ j-i = 1) _ _)
  have ix := incP (z := fun x => (s x).2.1) (sideP a) b.xP
  have iy := incP (z := fun x => (s x).2.2) (sideP a) b.yP
  have ph : Test d (fun _ => phase = true) := ⟨_,Bit.const _ phase,fun _ => Iff.rfl⟩
  refine ⟨b.varP,?_,?_⟩
  · apply (chooseN z (chooseN ph b.xP ix) (chooseN o ix b.xP)).eq
    intro x
    simp only [point,offV,atV]
    split_ifs <;> simp
  · apply (chooseN z (chooseN ph b.yP iy) (chooseN o b.yP iy)).eq
    intro x
    simp only [point,offV,atV]
    split_ifs <;> simp


theorem shiftTest {m : D → ℕ} {u v : ∀ x, Z (m x)}
    (hm : Circuit.N d (fun x => L (m x)))
    (hu : Circuit.N d (fun x => (u x).val)) (hv : Circuit.N d (fun x => (v x).val))
    (k : ℤ) (hk : k = -1 ∨ k = 0 ∨ k = 1) :
    Test d (fun x => u x = v x + (k : Z (m x))) := by
  rcases hk with rfl|rfl|rfl
  · apply (sameN (incP (z := u) hm hu) hv).eq
    intro x
    rw [(ZMod.val_injective _).eq_iff]
    simp [← sub_eq_add_neg,eq_sub_iff_add_eq]
  · apply (sameN hu hv).eq
    intro x
    rw [(ZMod.val_injective _).eq_iff]
    simp
  · apply (sameN hu (incP (z := v) hm hv)).eq
    intro x
    rw [(ZMod.val_injective _).eq_iff]
    simp

theorem rimTest (a : Input d G) (b : Coord d G s)
    (j : ∀ x, ClauseId (G x)) (hj : Circuit.N d (fun x => (j x).val)) (i : Fin 6) :
    Test d (fun x => (s x).2 = vertex (j x) i) := by
  have small : ∀ i : Fin 6, ((rim i).1 = -1 ∨ (rim i).1 = 0 ∨ (rim i).1 = 1) ∧
      ((rim i).2 = -1 ∨ (rim i).2 = 0 ∨ (rim i).2 = 1) := by decide
  have hx : Circuit.N d (fun x => (hole (j x)).1.val) :=
    ((hj.add (Circuit.N.const _ 1)).mulConst 12).eq (by simp [hole_val])
  have hy : Circuit.N d (fun x => (hole (j x)).2.val) :=
    (Circuit.N.const _ 0).eq (by simp [hole])
  have tx := shiftTest (u := fun x => (s x).2.1) (v := fun x => (hole (j x)).1)
    (sideP a) b.xP hx _ (small i).1
  have ty := shiftTest (u := fun x => (s x).2.2) (v := fun x => (hole (j x)).2)
    (sideP a) b.yP hy _ (small i).2
  exact (tx.and ty).eq (by intro x; rw [Prod.ext_iff]; rfl)

theorem fixedSome {k : ℕ} (p : D → Fin k → Prop) (h : ∀ i, Test d (fun x => p x i)) :
    Test d (fun x => ∃ i, p x i) := by
  induction k with
  | zero => exact ⟨_,Bit.const d false,by simp⟩
  | succ k ih =>
    exact ((h 0).or (ih (fun x i => p x i.succ) (fun i => h i.succ))).eq
      (fun _ => Fin.exists_fin_succ.symm)

theorem sharedTest (a : Input d G) (b : Coord d G s) :
    Test d (fun x => Shared (G x) (s x).1 (s x).2) := by
  let m := fun x => (G x).clauses.length
  have u := a.lift m
  have v := b.lift m
  have j := indexN d m
  have mem := (u.fields (fun z => z.2) j).mem (fun z => (s z.1).1) v.varP
  have rim := fixedSome (d := ctx d m) (fun z i => (s z.1).2 = vertex z.2 i)
    (fun i => rimTest u v (fun z => z.2) j i)
  apply (Test.some a.count (fun x c =>
    (s x).1 ∈ participants (G x) c ∧ ∃ i, (s x).2 = vertex c i) (mem.and rim)).eq
  intro x
  unfold Shared holes
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]


def tag {H : PositiveSAT.Pos} (v : Option (Var H)) : ℕ :=
  match v with
  | none => 0
  | some i => i.val + 1

theorem tag_inj (H : PositiveSAT.Pos) : Function.Injective (tag (H := H)) := by
  intro x y
  cases x <;> cases y <;> simp [tag,Fin.ext_iff]

structure NodeData (d : D → Code) (G : D → PositiveSAT.Pos)
    (u : ∀ x, Node (G x)) : Prop where
  xP : Circuit.N d (fun x => (u x).1.1.val)
  yP : Circuit.N d (fun x => (u x).1.2.val)
  tagP : Circuit.N d (fun x => tag (H := G x) (u x).2)

theorem labelP (a : Input d G) (b : Coord d G s) :
    NodeData d G (fun x => label (G x) (s x).1 (s x).2) := by
  refine ⟨b.xP,b.yP,?_⟩
  apply (chooseN (sharedTest a b) (Circuit.N.const _ 0) (b.varP.add (Circuit.N.const _ 1))).eq
  intro x
  dsimp only [label]
  split <;> rfl

theorem nodeP (a : Input d G) (b : Coord d G s) (phase : Bool) (c : Hue) :
    NodeData d G (fun x => node (G x) phase c (s x)) :=
  labelP a (pointP a b phase c)

variable {u v : ∀ x, Node (G x)}

theorem NodeData.equal (a : NodeData d G u) (b : NodeData d G v) :
    Test d (fun x => u x = v x) := by
  apply (((sameN a.xP b.xP).and (sameN a.yP b.yP)).and (sameN a.tagP b.tagP)).eq
  intro x
  simp only [(ZMod.val_injective _).eq_iff,(tag_inj (G x)).eq_iff]
  rw [Prod.ext_iff,Prod.ext_iff (x := (u x).1)]

theorem arcTest {t : ∀ x, Cell (G x)} (a : Input d G) (b : Coord d G s)
    (h : Coord d G t) (p q : Bool) (c : Hue) :
    Test d (fun x => arc (G x) p c (s x) = arc (G x) q c (t x)) :=
  (((nodeP a b p c).equal (nodeP a h q c)).and
    ((nodeP a b p (c+1)).equal (nodeP a h q (c+1)))).eq
    (by intro x; rw [Prod.ext_iff (x := arc (G x) p c (s x))]; rfl)

def nodeCode (H : PositiveSAT.Pos) (v : Node H) : Code :=
  unary v.1.1.val ++ unary v.1.2.val ++ unary (tag (H := H) v.2)

theorem NodeData.code (a : NodeData d G u) : C d (fun x => nodeCode (G x) (u x)) :=
  (a.xP.unary.app a.yP.unary).app a.tagP.unary

def arcCode (H : PositiveSAT.Pos) (e : Arc H) : Code :=
  nodeCode H e.1 ++ nodeCode H e.2

def arcScan (c : Hue) (z : Code) :=
  let H := source z
  ((raw H).filter (fun s => decide (s ∈ cells H true))).flatMap
    (fun s => arcCode H (arc H true c s))

theorem arcScanP (c : Hue) : P (arcScan c) := by
  apply C.total
  apply filteredP (G := source) (sourceReady (C.id (fun x => x))) true
    (fun x s => arcCode (source x) (arc (source x) true c s))
  intro B w p t _ a b
  exact (nodeP a b true c).code.app (nodeP a b true (c+1)).code

theorem arcScan_program (c : Hue) : ∃ time, StandardMachine.Program (arcScan c) time :=
  (arcScanP c).prog


theorem nodeCode_cancel (H : PositiveSAT.Pos) (a b : Node H) (r t : Code)
    (h : nodeCode H a ++ r = nodeCode H b ++ t) : a = b ∧ r = t := by
  simp only [nodeCode,List.append_assoc] at h
  have hx := congrArg splitTime h
  simp only [split_unary,Prod.mk.injEq] at hx
  have hy := congrArg splitTime hx.2
  simp only [split_unary,Prod.mk.injEq] at hy
  have ht := congrArg splitTime hy.2
  simp only [split_unary,Prod.mk.injEq] at ht
  exact ⟨Prod.ext (Prod.ext (ZMod.val_injective _ hx.1) (ZMod.val_injective _ hy.1))
    (tag_inj H ht.1),ht.2⟩

theorem arcCode_cancel (H : PositiveSAT.Pos) (a b : Arc H) (r t : Code)
    (h : arcCode H a ++ r = arcCode H b ++ t) : a = b ∧ r = t := by
  simp only [arcCode,List.append_assoc] at h
  obtain ⟨h₁,hr⟩ := nodeCode_cancel H _ _ _ _ h
  obtain ⟨h₂,he⟩ := nodeCode_cancel H _ _ _ _ hr
  exact ⟨Prod.ext h₁ h₂,he⟩

end Grid

namespace Records
open PositiveSAT.Circuit BitPrograms TemporalFiber.TriangleStageCost.Parser
variable {D B : Type} {d u v : D → Code} {w : B → Code}

theorem pull (a : C d u) (p : B → D) (b : C w (fun z => d (p z))) :
    C w (fun z => u (p z)) := by
  obtain ⟨_,h,e⟩ := a
  exact (b.seq h).eq (fun z => e (p z))

theorem codeEq (a : C d u) (b : C d v) : Test d (fun x => u x = v x) := by
  let k := fun x => (u x).length
  have i := indexN d k
  have h := ((a.lift k).drop i).bit
  have g := ((b.lift k).drop i).bit
  have t : Test (ctx d k) (fun z =>
      (u z.1)[z.2.val]?.getD false = (v z.1)[z.2.val]?.getD false) :=
    ⟨_,h.fn3 g g (fun r s _ => r == s),by simp [List.head?_drop]⟩
  apply ((sameN a.len b.len).and (Test.all a.len (fun x j =>
    (u x)[j.val]?.getD false = (v x)[j.val]?.getD false) t)).eq
  intro x
  constructor
  · rintro ⟨hl,he⟩
    apply List.ext_getElem hl
    intro j hj hk
    simpa [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using he ⟨j,hj⟩
  · intro h
    simp [h]

def fresh (l : List Code) (i : Fin l.length) := l.get i ∉ l.take i.val

theorem ordered_last (l : List Code) (x : Code) :
    ordered (l ++ [x]) = ordered l ++ (if x ∈ l then [] else [x]) := by
  by_cases h : x ∈ l
  · simp [ordered,h,List.dedup_cons_of_mem]
  · simp [ordered,h,List.dedup_cons_of_notMem]

theorem ordered_scan (l : List Code) (f : Code → Code) :
    (List.finRange l.length).flatMap (fun i => if fresh l i then f (l.get i) else []) =
      (ordered l).flatMap f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have aux (a : List Code) (n : ℕ) (h : n = a.length) :
        (List.finRange a.length).flatMap (fun i => if fresh a i then f (a.get i) else []) =
        (List.finRange n).flatMap (fun i => if fresh a (Fin.cast h i) then
          f (a.get (Fin.cast h i)) else []) := by subst n; rfl
    rw [aux _ (l.length+1) (by simp),List.finRange_succ_last,List.flatMap_append,
      List.flatMap_map,ordered_last,List.flatMap_append,← ih]
    congr 1
    · apply congrArg (fun g : Fin l.length → Code => (List.finRange l.length).flatMap g)
      funext i
      simp [fresh,List.getElem_append_left i.isLt,
        List.take_append_of_le_length i.isLt.le]
      split <;> simp_all only [not_true_eq_false,not_false_eq_true,ite_true,ite_false]
    · by_cases h : x ∈ l <;> simp [fresh,h]

def pack (x : Code) := BitPrograms.pair x []

theorem pack_append (x r : Code) : pack x ++ r = BitPrograms.pair x r := by
  simp [pack,BitPrograms.pair]

theorem skip_le (x : Code) : (skip x).length ≤ x.length := by
  have := split_bound x
  simp only [skip,List.length_drop]
  omega

variable {l : D → List Code}

structure Table (d : D → Code) (l : D → List Code) : Prop where
  count : Circuit.N d (fun x => (l x).length)
  body : C d (fun x => (l x).flatMap pack)

theorem Table.lift (a : Table d l) (k : D → ℕ) :
    Table (ctx d k) (fun z => l z.1) := ⟨a.count.lift _,a.body.lift _⟩

theorem Table.get (a : Table d l) (i : ∀ x, Fin (l x).length)
    (h : Circuit.N d (fun x => (i x).val)) : C d (fun x => (l x).get (i x)) := by
  have move (v r : Code) : skip (pack v ++ r) = r := by rw [pack_append,snd_pair]
  apply ((a.body.iter h P.snd skip_le).seq P.fst).eq
  intro x
  rw [skip_list _ _ move _ (i x),pack_append,StandardClasses.fst_pair]

theorem fresh_iff (xs : List Code) (i : Fin xs.length) :
    fresh xs i ↔ ¬ ∃ j : Fin xs.length, j.val < i.val ∧ xs.get j = xs.get i := by
  unfold fresh
  apply not_congr
  constructor
  · intro h
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
    have ht := j.isLt
    have ht : j.val < min i.val xs.length := by simpa only [List.length_take] using ht
    exact ⟨⟨j.val,(lt_min_iff.mp ht).2⟩,(lt_min_iff.mp ht).1,
      by simpa only [List.get_eq_getElem,List.getElem_take] using hj⟩
  · rintro ⟨j,hj,e⟩
    have ht : j.val < (xs.take i.val).length := by simp [hj]
    exact List.mem_iff_get.mpr ⟨⟨j.val,ht⟩,by simpa only [List.get_eq_getElem,List.getElem_take] using e⟩

theorem Table.first (a : Table d l) (i : ∀ x, Fin (l x).length)
    (h : Circuit.N d (fun x => (i x).val)) :
    Test d (fun x => fresh (l x) (i x)) := by
  let k := fun x => (l x).length
  have j := indexN d k
  have e := codeEq ((a.lift k).get (fun z => z.2) j) ((a.get i h).lift k)
  have t : Test (ctx d k) (fun z => z.2.val < (i z.1).val) :=
    ⟨_,j.lt (h.lift k),by simp⟩
  exact (Test.some a.count (fun x j => j.val < (i x).val ∧
    (l x).get j = (l x).get (i x)) (t.and e)).not.eq (fun _ => (fresh_iff _ _).symm)

theorem Table.uniqueScan (a : Table d l) (f : Code → Code) (hf : P f) :
    C d (fun x => (ordered (l x)).flatMap f) := by
  let k := fun x => (l x).length
  have b := a.lift k
  have j := indexN d k
  obtain ⟨_,ht,he⟩ := b.first (fun z => z.2) j
  have g := (b.get (fun z => z.2) j).seq hf
  apply (Grid.tab a.count (fun x i => if fresh (l x) i then f ((l x).get i) else [])
    ((ht.enable g).eq (by simp only [he]; intro; trivial))).eq
  exact fun x => ordered_scan _ _

theorem Table.unique (a : Table d l) : Table d (fun x => ordered (l x)) := by
  constructor
  · apply (a.uniqueScan _ (P.const [true])).eq
    intro x
    change List.flatMap (fun _ => [true]) (ordered (l x)) = clock (ordered (l x)).length
    induction ordered (l x) <;> simp_all [clock,List.replicate_succ]
  · exact a.uniqueScan pack (C.total ((C.id _).pair (C.const _ [])))

open Grid

theorem ordered_map {α β : Type} {f : α → β} (hf : Function.Injective f) (xs : List α) :
    ordered (xs.map f) = (ordered xs).map f := by
  unfold ordered
  rw [← List.map_reverse]
  conv => rhs; rw [List.map_reverse]
  apply congrArg List.reverse
  apply List.dedup_map_of_injective hf

theorem arc_inj (H : PositiveSAT.Pos) : Function.Injective (arcCode H) :=
  fun a b h => (arcCode_cancel H a b [] [] (congrArg (· ++ []) h)).1

theorem node_inj (H : PositiveSAT.Pos) : Function.Injective (nodeCode H) :=
  fun a b h => (nodeCode_cancel H a b [] [] (congrArg (· ++ []) h)).1

theorem ones {α : Type} (l : List α) :
    l.flatMap (fun _ => [true]) = clock l.length := by
  induction l <;> simp_all [clock,List.replicate_succ]

variable {G : D → PositiveSAT.Pos}

def rawEdges (H : PositiveSAT.Pos) (c : Hue) :=
  ((raw H).filter (fun s => decide (s ∈ cells H true))).map (arc H true c)

theorem rawTable (a : Input d G) (c : Hue) :
    Table d (fun x => (rawEdges (G x) c).map (arcCode (G x))) := by
  constructor
  · apply (filteredP a true (fun _ _ => [true]) (by
      intro B w p t _ _ _
      exact C.const _ _)).eq
    intro x
    simp only [rawEdges,List.length_map,ones]
  · apply (filteredP a true (fun x s => pack (arcCode (G x) (arc (G x) true c s))) (by
      intro B w p t _ b h
      exact ((nodeP b h true c).code.app (nodeP b h true (c+1)).code).pair (C.const _ []))).eq
    intro x
    simp only [rawEdges,List.flatMap_map]

theorem edgeTable (a : Input d G) (c : Hue) :
    Table d (fun x => (edges (G x) c).map (arcCode (G x))) := by
  simpa only [ordered_map (arc_inj _),rawEdges,edges] using (rawTable a c).unique

theorem edges_program (c : Hue) : ∃ time, StandardMachine.Program
    (fun x => (edges (source x) c).flatMap (arcCode (source x))) time := by
  apply P.prog
  apply C.total
  apply ((rawTable (G := source) (sourceReady (C.id (fun x => x))) c).uniqueScan _ P.identity).eq
  intro x
  rw [ordered_map (arc_inj _),List.flatMap_map]
  rfl


theorem range_get {α : Type} (xs : List α) (f : α → Code) :
    (List.finRange xs.length).flatMap (fun i => f (xs.get i)) = xs.flatMap f := by
  have h : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem <;> simp
  conv => rhs; rw [← h]
  rw [List.flatMap_map]

theorem Table.map (a : Table d l) (f : Code → Code) (hf : P f) :
    Table d (fun x => (l x).map f) := by
  refine ⟨a.count.eq (by simp),?_⟩
  let k := fun x => (l x).length
  have h := ((a.lift k).get (fun z => z.2) (indexN d k)).seq hf
  apply (Grid.tab a.count (fun x i => pack (f ((l x).get i))) (h.pair (C.const _ []))).eq
  intro x
  rw [List.flatMap_map]
  exact range_get _ (fun v => pack (f v))

def firstNode (s : Code) :=
  unary (splitTime s).1 ++ unary (splitTime (tail s)).1 ++ unary (splitTime (tail (tail s))).1

theorem firstNodeP : P firstNode := by
  have a := C.id (fun x : Code => x)
  exact C.total ((a.hd.unary.app a.rest.hd.unary).app a.rest.rest.hd.unary)

theorem first_eq (H : PositiveSAT.Pos) (e : Arc H) :
    firstNode (arcCode H e) = nodeCode H e.1 := by
  simp only [firstNode,arcCode,nodeCode,tail,List.append_assoc,split_unary]

theorem second_eq (H : PositiveSAT.Pos) (e : Arc H) :
    step (arcCode H e) = nodeCode H e.2 := by
  simp only [step,arcCode,nodeCode,tail,List.append_assoc,split_unary]

theorem vertexTable (a : Input d G) (c : Hue) :
    Table d (fun x => (vertices (G x) c).map (nodeCode (G x))) := by
  have eq (x : D) : ((edges (G x) c).map (arcCode (G x))).map firstNode =
      ((edges (G x) c).map Prod.fst).map (nodeCode (G x)) := by
    simp only [List.map_map,Function.comp_def,first_eq]
  simpa only [eq,ordered_map (node_inj _),vertices] using
    ((edgeTable a c).map _ firstNodeP).unique

theorem Table.transfer (a : Table d l) (p : B → D) (h : C w (fun x => d (p x))) :
    Table w (fun x => l (p x)) := ⟨pull a.count p h,pull a.body p h⟩

theorem Table.seek (a : Table d l) (b : C d u) (i : ∀ x, Fin (l x).length)
    (hit : ∀ x, (l x).get (i x) = u x) (nd : ∀ x, (l x).Nodup) :
    Circuit.N d (fun x => (i x).val) := by
  let k := fun x => (l x).length
  have j := indexN d k
  obtain ⟨_,ht,he⟩ := codeEq ((a.lift k).get (fun z => z.2) j) (b.lift k)
  apply (Grid.tab a.count (fun x t => if t = i x then clock t.val else [])
    ((ht.enable j).eq (by
      intro z
      have e : (l z.1).get z.2 = u z.1 ↔ z.2 = i z.1 := by
        rw [← hit z.1,(List.nodup_iff_injective_get.mp (nd z.1)).eq_iff]
      simp only [he,e]))).eq
  intro x
  have h {α : Type} [DecidableEq α] (q : α) (f : α → Code) (xs : List α)
      (hn : xs.Nodup) (hm : q ∈ xs) :
      xs.flatMap (fun v => if v = q then f v else []) = f q := by
    induction xs with
    | nil => simp at hm
    | cons v xs ih =>
      obtain ⟨hv,hn⟩ := List.nodup_cons.mp hn
      rcases List.mem_cons.mp hm with rfl|hm
      · simp [List.flatMap_eq_nil_iff,hv]
      · simp [show v ≠ q from fun e => hv (e.symm ▸ hm),ih hn hm]
  exact h (i x) (fun j => clock j.val) _ (List.nodup_finRange _) (List.mem_finRange _)

variable {A : D → Type} {xs : ∀ x, List (A x)} {enc : ∀ x, A x → Code}

theorem encodedCount (a : Table d (fun x => (xs x).map (enc x))) :
    Circuit.N d (fun x => (xs x).length) := a.count.eq (by simp)

theorem encodedGet (a : Table d (fun x => (xs x).map (enc x)))
    (i : ∀ x, Fin (xs x).length) (h : Circuit.N d (fun x => (i x).val)) :
    C d (fun x => enc x ((xs x).get (i x))) := by
  apply (a.get (fun x => Fin.cast (List.length_map _).symm (i x)) h).eq
  simp

theorem encodedSeek (a : Table d (fun x => (xs x).map (enc x)))
    (inj : ∀ x, Function.Injective (enc x)) (nd : ∀ x, (xs x).Nodup)
    (i : ∀ x, Fin (xs x).length) (b : C d (fun x => enc x ((xs x).get (i x)))) :
    Circuit.N d (fun x => (i x).val) :=
  a.seek b (fun x => Fin.cast (List.length_map _).symm (i x))
    (by simp) (fun x => (nd x).map (inj x))

theorem vertexRank (a : Input d G) (c : Hue) (i : ∀ x, Id (G x) c)
    (b : C d (fun x => nodeCode (G x) (read (G x) c (i x)))) :
    Circuit.N d (fun x => (i x).val) :=
  encodedSeek (xs := fun x => vertices (G x) c) (enc := fun x => nodeCode (G x))
    (vertexTable a c) (fun _ => node_inj _) (fun _ => ordered_nd _) i b

theorem endpointP (a : Input d G) (c : Hue) (i : ∀ x, I (G x))
    (h : Circuit.N d (fun x => (i x).val)) :
    Circuit.N d (fun x => (endpoints (G x) c (fetch (G x) c (i x))).1) ∧
    Circuit.N d (fun x => (endpoints (G x) c (fetch (G x) c (i x))).2) := by
  have e := encodedGet (xs := fun x => edges (G x) c) (enc := fun x => arcCode (G x))
    (edgeTable a c) (fun x => Fin.cast (edge_length _ _).symm (i x)) h
  change C d (fun x => arcCode (G x) (fetch (G x) c (i x))) at e
  simp only [endpoints_eq]
  constructor
  · apply vertexRank a c (fun x => (TriangleGlue.pair (G x) c (i x)).1)
    apply (e.seq firstNodeP).eq
    intro x
    rw [first_eq,← pair_spec]
  · apply vertexRank a (c+1) (fun x => (TriangleGlue.pair (G x) c (i x)).2)
    apply (e.seq stepP).eq
    intro x
    rw [second_eq,← pair_spec]

theorem unaryP {n : D → ℕ} (a : Circuit.N d n) :
    C d (fun x => TriangleCode.unary (n x)) := a.unary.eq (fun _ => unary_eq _)

theorem tableP (a : Input d G) (c : Hue) (flip : Bool) :
    C d (fun x => table (G x) c flip) := by
  let k := fun x => TriangleGlue.N (G x)
  have hk : Circuit.N d k := (edgeTable a c).count.eq (by simp [k,edge_length])
  obtain ⟨h₁,h₂⟩ := endpointP (G := fun z : Loop k => G z.1) (a.lift k) c
    (fun z => z.2) (indexN d k)
  apply (Grid.tab hk (fun x i =>
    let p := endpoints (G x) c (fetch (G x) c i)
    putRow (if flip then p.swap else p)) ?_).eq
  · intro x
    unfold table
    rw [scan_edges]
  · cases flip
    · exact (unaryP h₁).app (unaryP h₂)
    · exact (unaryP h₂).app (unaryP h₁)

theorem buildP : P build := by
  have a : Input (fun x => x) source := sourceReady (C.id _)
  have v (c : Hue) := unaryP (encodedCount (xs := fun x => vertices (source x) c)
    (enc := fun x => nodeCode (source x)) (vertexTable a c))
  have n := unaryP (encodedCount (xs := fun x => edges (source x) 0)
    (enc := fun x => arcCode (source x)) (edgeTable a 0))
  have headers := (((v 0).app (v 1)).app (v 2)).app n
  have all := ((headers.app (tableP a 2 true)).app (tableP a 1 false)).app (tableP a 0 false)
  exact C.total (all.eq buildScan_eq)

theorem build_program : ∃ time, StandardMachine.Program build time := buildP.prog

end Records

namespace Dispatch
open PositiveSAT.Circuit BitPrograms Grid Records TemporalFiber.TriangleStageCost.Parser
variable {D : Type} {d : D → Code} {G : D → PositiveSAT.Pos}
  {w : ∀ x, Word (G x).vars} {i : ∀ x, I (G x)}

theorem fetchP (a : Input d G) (c : Hue) (h : Circuit.N d (fun x => (i x).val)) :
    C d (fun x => arcCode (G x) (fetch (G x) c (i x))) :=
  encodedGet (xs := fun x => edges (G x) c) (enc := fun x => arcCode (G x))
    (edgeTable a c) (fun x => Fin.cast (edge_length _ _).symm (i x)) h

def entry (w : Word F.vars) (i : I F) (c : Hue) (b : Bool) (s : Cell F) : Code :=
  if w s.1 = b ∧ arc F b 2 s = fetch F 2 i then pack (arcCode F (arc F b c s)) else []

def partScan (w : Word F.vars) (i : I F) (c : Hue) (b : Bool) : Code :=
  ((raw F).filter (fun s => decide (s ∈ cells F b))).flatMap (entry F w i c b)

theorem partP (a : Input d G) (hw : C d (fun x => List.ofFn (w x)))
    (hi : Circuit.N d (fun x => (i x).val)) (c : Hue) (phase : Bool) :
    C d (fun x => partScan (G x) (w x) (i x) c phase) := by
  apply filteredP a phase (fun x => entry (G x) (w x) (i x) c phase)
  intro B y p t orig u v
  have data (j : Hue) := (nodeP u v phase j).code.app (nodeP u v phase (j+1)).code
  have eq := codeEq (data 2) (pull (fetchP (i := i) a 2 hi) p orig)
  have bit := ((pull hw p orig).drop v.varP).bit
  have ok : Test y (fun z => w (p z) (t z).1 = phase) := by
    cases phase
    · exact ⟨_,bit.not,by simp [List.head?_drop]⟩
    · exact ⟨_,bit,by simp [List.head?_drop]⟩
  have same : Test y (fun z => arc (G (p z)) phase 2 (t z) = fetch (G (p z)) 2 (i (p z))) :=
    eq.eq (fun z => (arc_inj (G (p z))).eq_iff (a := arc (G (p z)) phase 2 (t z)))
  obtain ⟨_,hb,eb⟩ := ok.and same
  apply (hb.enable ((data c).pair (C.const _ []))).eq
  intro z
  simp only [eb,entry,pack,arcCode,arc]
  split <;> rename_i h <;> simp [h]

def hit (w : Word F.vars) (i : I F) (c : Hue) (s : Tile F) :=
  if matchesRow F w i s then pack (arcCode F (line F s c)) else []

theorem hits (w : Word F.vars) (i : I F) (c : Hue) :
    (tiles F).flatMap (hit F w i c) = partScan F w i c false ++ partScan F w i c true := by
  have aux (b : Bool) (xs : List (Cell F)) :
      (xs.filterMap (fun s => if h : s ∈ cells F b then some (⟨(b,s),h⟩ : Tile F) else none)).flatMap
        (hit F w i c) =
      (xs.filter (fun s => decide (s ∈ cells F b))).flatMap (entry F w i c b) := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      by_cases h : s ∈ cells F b
      · let t : Tile F := ⟨(b,s),h⟩
        have e : arc F b 2 s = fetch F 2 i ↔ idx F t 2 = i := by
          change line F t 2 = _ ↔ _
          rw [← lookup_idx,(fetch_inj F 2).eq_iff]
        have ht : hit F w i c t = entry F w i c b s := by
          simp only [hit,matchesRow,decide_eq_true_eq,entry,e]
          rfl
        simp only [List.filterMap_cons,h,dite_true,List.filter_cons,decide_true,ite_true,
          List.flatMap_cons,ih]
        rw [ht]
      · simp [h,ih]
  simp only [tiles,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append,
    aux,partScan]

def chosenIndex (w : Word F.vars) (i : I F) (c : Hue) :=
  match (tiles F).find? (matchesRow F w i) with
  | some t => idx F t c
  | none => i

theorem first_hit (w : Word F.vars) (i : I F) (c : Hue) :
    StandardClasses.fstCode ((tiles F).flatMap (hit F w i c) ++ pack (arcCode F (fetch F c i))) =
      arcCode F (fetch F c (chosenIndex F w i c)) := by
  unfold chosenIndex
  induction tiles F with
  | nil => simp only [List.flatMap_nil,List.nil_append,List.find?_nil,pack,StandardClasses.fst_pair]
  | cons t ts ih =>
    by_cases h : matchesRow F w i t = true
    · rw [List.find?_cons_of_pos h,List.flatMap_cons,List.append_assoc]
      simp only [hit,h,ite_true,pack_append,StandardClasses.fst_pair,lookup_idx]
    · rw [List.find?_cons_of_neg h,List.flatMap_cons,show hit F w i c t = [] by simp [hit,h],
        List.nil_append]
      exact ih


theorem chosenP (a : Input d G) (hw : C d (fun x => List.ofFn (w x)))
    (hi : Circuit.N d (fun x => (i x).val)) (c : Hue) :
    Circuit.N d (fun x => (chosenIndex (G x) (w x) (i x) c).val) := by
  have p := partP (w := w) (i := i) a hw hi c
  have tail := (fetchP (i := i) a c hi).pair (C.const _ [])
  have h : C d (fun x => arcCode (G x)
      (fetch (G x) c (chosenIndex (G x) (w x) (i x) c))) := by
    apply ((((p false).app (p true)).app tail).seq P.fst).eq
    intro x
    simpa only [hits,pack] using first_hit (G x) (w x) (i x) c
  exact encodedSeek (xs := fun x => edges (G x) c) (enc := fun x => arcCode (G x))
    (edgeTable a c) (fun _ => arc_inj _) (fun _ => ordered_nd _)
    (fun x => Fin.cast (edge_length (G x) c).symm (chosenIndex (G x) (w x) (i x) c)) h

theorem chosen_row (w : Word F.vars) (i : I F) :
    (chosenIndex F w i 1,chosenIndex F w i 0) = row F w i := by
  unfold chosenIndex row
  cases (tiles F).find? (matchesRow F w i) <;> rfl

theorem rowsP (a : Input d G) (hw : C d (fun x => List.ofFn (w x))) :
    C d (fun x => TriangleCode.rows (row (G x) (w x))) := by
  let k := fun x => TriangleGlue.N (G x)
  have hk : Circuit.N d k := (edgeTable a 2).count.eq (by simp [k,edge_length])
  have r := chosenP (G := fun z : Loop k => G z.1) (w := fun z => w z.1)
    (i := fun z => z.2) (a.lift k) (hw.lift k) (indexN d k)
  apply (Grid.tab hk (fun x j => putRow
    ((chosenIndex (G x) (w x) j 1).val,(chosenIndex (G x) (w x) j 0).val))
    ((unaryP (r 1)).app (unaryP (r 0)))).eq
  intro x
  apply scan_rows
  intro j
  rw [← chosen_row]

theorem sendP : P send := by
  have z := C.id (fun x : Code => x)
  have left := leftP z
  have rows := rowsP (G := given) (w := assignment) (sourceReady left) (assignmentP z)
  apply C.total
  apply ((left.seq Records.buildP).pair rows).eq
  intro x
  rw [← Circuit.pair_eq]
  simp only [PositiveSAT.pair,unary_eq,send,emit,TriangleCode.pair,given]
  rfl

theorem send_program : ∃ time, StandardMachine.Program send time := sendP.prog

end Dispatch

open StrongMatching StandardClasses

theorem secondCost_nonempty :
    Nonempty (StageCost standard second posWitness TriangleCode.partWitness) := by
  obtain ⟨t,ht⟩ := Records.build_program
  obtain ⟨u,hu⟩ := Dispatch.send_program
  exact ⟨⟨t,ht,⟨send,u,sendLength,send_bound,hu⟩,send_correct⟩⟩

def secondCost : StageCost standard second posWitness TriangleCode.partWitness :=
  Classical.choice secondCost_nonempty

def routeCost {S : Code → Type} {first : Stage S PosSol} {src : WitnessCode S}
    {inst : MatchingBounds.Input → Code} {dst : OutputCode}
    (a : StageCost standard first src posWitness)
    (c : Cost standard TriangleCode.numeric TriangleCode.partWitness inst dst) :
    Cost standard (TriangleStage.route first).result src inst dst :=
  (TriangleStage.route first).cost a secondCost c

end TemporalFiber.TriangleStageCost
