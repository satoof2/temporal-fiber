module
public import TemporalFiber.StandardClasses
public import TemporalFiber.PositiveStage

@[expose] public section
namespace TemporalFiber.SelectorProgram
open ComplexityClasses PositiveSAT Selector
open Selector.Expr
open scoped Classical

def tree (x : Code) := fromCNF (source x).clauses
def selector (x : Code) := selectorCode (tree x)
def known (x : Code) : ThreeSol (selector x) := selectorKnown (tree x)
def observed (x : Code) := threeWitness (selector x) (known x)

def models (x : Code) : ThreeSol x ≃ (tree x).Models :=
  (sourceEquiv x).trans (Equiv.subtypeEquiv (Equiv.refl _) (fun w =>
    (fromCNF_eval w (source x).clauses).symm))

def extension (x : Code) : Option (ThreeSol x) ≃ ThreeSol (selector x) :=
  (Equiv.optionCongr (models x)).trans (selected (tree x))

@[simp] theorem known_eq (x : Code) : extension x none = known x := rfl

def alternativeEquiv (x : Code) :
    ThreeSol x ≃ {w : ThreeSol (selector x) // w ≠ known x} :=
  otherEquiv (extension x)

theorem alternative_iff (x : Code) :
    (∃ w : ThreeSol (selector x), w ≠ known x) ↔ Nonempty (ThreeSol x) := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨(alternativeEquiv x).symm ⟨w,h⟩⟩
  · rintro ⟨u⟩
    exact ⟨_,(alternativeEquiv x u).property⟩

theorem invalid {x : Code} (h : decodeThree x = none) (w : ThreeSol (selector x)) :
    w = known x := by
  by_contra he
  exact (invalidThree h).false ((alternativeEquiv x).symm ⟨w,he⟩)

def tag (x : Code) (w : ThreeSol (selector x)) : Bool :=
  ((selectorEquiv (tree x)).symm w).val (.inl none)

theorem tag_extension (x : Code) (u : Option (ThreeSol x)) :
    tag x (extension x u) = u.isSome := by
  change tag x (selectorEquiv (tree x)
    ((tree x).encode ((Equiv.optionCongr (models x)) u))) = _
  unfold tag
  rw [Equiv.symm_apply_apply]
  cases u <;> rfl

theorem tag_zero (x : Code) (w : ThreeSol (selector x)) :
    tag x w = false ↔ w = known x := by
  obtain ⟨u,rfl⟩ := (extension x).surjective w
  rw [tag_extension,← known_eq,(extension x).injective.eq_iff]
  cases u <;> simp

def tagOne (x : Code) : ThreeSol x ≃ {w : ThreeSol (selector x) // tag x w = true} :=
  (alternativeEquiv x).trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro w
    change w ≠ known x ↔ tag x w = true
    change ¬ w = known x ↔ tag x w = true
    rw [← tag_zero x w]
    cases tag x w <;> decide))

theorem dims (x : Code) : (source x).vars ≤ x.length ∧
    (source x).clauses.length ≤ x.length+1 := by
  unfold source
  cases h : decodeThree x with
  | none => simp [impossible]
  | some F => exact ⟨(three_bounds h).1,Nat.le.step (three_bounds h).2⟩

theorem node_bound (x : Code) : (tree x).nodes ≤ 8*x.length+9 := by
  have aux {n : ℕ} (cs : List (PositiveSAT.Clause n)) (h : ThreeOK cs) :
      (cs.map List.length).sum ≤ 3*cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := h c (by simp)
      have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  have := aux _ (source x).valid
  have := (dims x).2
  rw [tree,fromCNF_nodes]
  omega

theorem output_dims (x : Code) :
    (selectorFormula (tree x)).vars ≤ 11*x.length+19 ∧
    (selectorFormula (tree x)).clauses.length ≤ 40*x.length+68 := by
  have := node_bound x
  have := (dims x).1
  have h := select_size (tree x)
  constructor
  · change (source x).vars+1+(3+(tree x).select.nodes) ≤ _
    simp only [select,nodes,zeros_nodes,List.length_finRange,rename_nodes]
    omega
  · simp only [selectorFormula,List.length_map]; omega

def sizeBound : Poly :=
  let n := ((Poly.const 11).mul .size).add (.const 19)
  let m := ((Poly.const 40).mul .size).add (.const 68)
  ((n.add m).add (.const 2)).add (m.mul ((Poly.const 4).add ((Poly.const 3).mul (n.add (.const 1)))))

theorem selector_length (x : Code) : (selector x).length ≤ sizeBound.eval x.length := by
  obtain ⟨a,b⟩ := output_dims x
  apply (three_length (selectorFormula (tree x))).2.trans
  simp only [sizeBound,Poly.eval]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul b (by omega))

def assignment (x : Code) : Code :=
  List.ofFn (selectorAssignments (tree x) ((tree x).encode none)).val

theorem witness_eq (F : Three) (w : {v // threeSat F v}) :
    threeWitness (encodeThree F) ((threeEquiv F).symm w) =
      PositiveSAT.pair (encodeThree F) (List.ofFn w.val) := by
  have aux (o : Option Three) (h : o = some F) :
      bits (size := fun G : Three => G.vars) threeSat o
        ((show (PositiveSAT.Solutions (size := fun G : Three => G.vars) threeSat o ≃
          {v // threeSat F v}) from by rw [h]; exact Equiv.refl _).symm w) = List.ofFn w.val := by
    subst o; rfl
  exact congrArg (PositiveSAT.pair (encodeThree F)) (aux _ (decodeThree_encode F))

theorem observed_eq (x : Code) :
    observed x = BitPrograms.pair (selector x) (assignment x) := by
  exact (witness_eq _ (selectorAssignments (tree x) ((tree x).encode none))).trans (by
    simp [PositiveSAT.pair,BitPrograms.pair,unary,assignment,selector,selectorCode])


def traceBits {α : Type} (w : α → Bool) : Expr α → Code
  | .const b => [b]
  | .lit i f => [f (w i)]
  | .gate f l r => f (eval w l) (eval w r) :: (traceBits w l ++ traceBits w r)

theorem splitList {a b : ℕ} (f : Fin (a+b) → Bool) :
    List.ofFn f = List.ofFn (fun i : Fin a => f (finSumFinEquiv (.inl i))) ++
      List.ofFn (fun i : Fin b => f (finSumFinEquiv (.inr i))) := by
  rw [List.ofFn_add]
  rfl

theorem trace_eq {α : Type} (w : α → Bool) (e : Expr α) :
    List.ofFn (fun i => values w e ((auxIndex e).symm i)) = traceBits w e := by
  induction e with
  | const b => rfl
  | lit i f => rfl
  | gate f l r hl hr =>
    rw [traceBits,← hl,← hr]
    let u := fun i : Fin (l.nodes+r.nodes+1) =>
      values w (.gate f l r) ((auxIndex (.gate f l r)).symm i)
    change List.ofFn u = _
    rw [List.ofFn_succ,splitList]
    have a (i : Fin (l.nodes+r.nodes)) :
        u i.succ = Sum.elim (values w l) (values w r)
          ((Equiv.sumCongr (auxIndex l) (auxIndex r)).symm (finSumFinEquiv.symm i)) := by
      change values w (.gate f l r) ((Equiv.optionCongr
        ((Equiv.sumCongr (auxIndex l) (auxIndex r)).trans finSumFinEquiv)).symm
          (finSuccEquiv _ i.succ)) = _
      rw [finSuccEquiv_succ]
      rfl
    simp only [a,Equiv.symm_apply_apply]
    rfl

theorem zeros_trace {α : Type} (l : List α) :
    traceBits (fun _ => false) (zeros l) = List.replicate (2*l.length+1) true := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : eval (fun _ => false) (zeros l) = true := (zeros_eval _ _).mpr (by simp)
    rw [zeros,traceBits,h,ih,List.length_cons,show 2*(l.length+1)+1 = 2*l.length+1+2 by omega]
    rfl

def header (n : ℕ) := List.replicate (n+4) false ++ List.replicate (2*n+4) true ++ [false,false]
def residual (x : Code) := traceBits (fun _ => false) (rename some (tree x))

theorem assignment_eq (x : Code) :
    assignment x = header (source x).vars ++ residual x := by
  let e := tree x
  let n := (source x).vars
  have he : assignment x = List.ofFn (fun i =>
      (e.select.extend (fun _ => false)) ((selectorIndex e).symm i)) := rfl
  let v := e.select.extend (fun _ => false)
  have a (i : Fin (n+1) ⊕ Fin (3+e.select.nodes)) :
      v ((selectorIndex e).symm (finSumFinEquiv i)) =
      v ((Equiv.sumCongr (finSuccEquiv n).symm
        ((Equiv.sumCongr (Equiv.refl _) (auxIndex e.select)).trans finSumFinEquiv)).symm i) := by
    unfold selectorIndex
    rw [Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  have first (i : Fin (n+1)) : v ((selectorIndex e).symm
      (finSumFinEquiv (.inl i))) = false := by rw [a]; rfl
  have rest (i : Fin 3 ⊕ Fin e.select.nodes) : v ((selectorIndex e).symm
      (finSumFinEquiv (.inr (finSumFinEquiv i)))) =
      Sum.elim (fun _ => false) (values (fun _ => false) e.select)
        ((Equiv.sumCongr (Equiv.refl _) (auxIndex e.select)).symm i) := by
    rw [a]
    change Sum.elim (fun _ => false) (values (fun _ => false) e.select)
        ((Equiv.sumCongr (Equiv.refl _) (auxIndex e.select)).symm
          (finSumFinEquiv.symm (finSumFinEquiv i))) = _
    rw [Equiv.symm_apply_apply]
  have hh : assignment x = List.replicate (n+1) false ++
      (List.replicate 3 false ++ traceBits (fun _ => false) e.select) := by
    rw [he,splitList,splitList (a := 3) (b := e.select.nodes),← trace_eq]
    unfold v at first rest
    simp only [first,rest,List.ofFn_const]
    rfl
  rw [hh]
  have hz : eval (fun _ => false) (zeros (List.finRange n)) = true :=
    (zeros_eval _ _).mpr (by simp)
  change _ = header n ++ residual x
  simp only [select,traceBits,eval,zeros_trace,List.length_finRange] at *
  simp only [n] at hz ⊢
  simp only [hz,Bool.not_false,Bool.true_and,Bool.true_or,List.cons_append,
    List.nil_append]
  rw [header,show 2*(source x).vars+4 = 2*(source x).vars+1+1+1+1 by omega]
  simp only [← List.append_assoc,List.replicate_append_replicate]
  simp only [List.append_assoc,List.replicate_succ]
  rfl

def witnessBound : Poly :=
  (((Poly.const 2).mul sizeBound).add (.const 1)).add
    (((Poly.const 11).mul .size).add (.const 19))

theorem observed_length (x : Code) : (observed x).length ≤ witnessBound.eval x.length := by
  rw [observed_eq,BitPrograms.pair_length,assignment,List.length_ofFn]
  simp only [witnessBound,Poly.eval]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (selector_length x)) _)
    (output_dims x).1

open StandardClasses BitPrograms

theorem header_program : poly (fun s => header s.length) := by
  have h : poly (fun s => List.replicate (s.length+4) false) := by
    apply poly_congr (poly_comp (poly_eval (.add .size (.const 4))) (poly_bits (fun _ => false)))
    intro s; simp [clock,Poly.eval]
  have g : poly (fun s => List.replicate (2*s.length+4) true) :=
    poly_eval (.add (.mul (.const 2) .size) (.const 4))
  exact poly_append (poly_append h g) (poly_const [false,false])


/-- Unary variable numbers followed by the polarity of each literal.
TF-65 clauses record the excluded values, hence the complement. -/
def emitClause {α : Type} (number : α → ℕ) (d : Selector.Clause α) : Code :=
  unary 3 ++ ((unary (number d.a) ++ [!d.x]) ++
    ((unary (number d.b) ++ [!d.y]) ++ ((unary (number d.c) ++ [!d.z]) ++ [])))

def emitList {α : Type} (number : α → ℕ) (ds : List (Selector.Clause α)) :=
  ds.flatMap (emitClause number)

theorem emit_eq {n : ℕ} (e : Expr (Fin n)) (d : Selector.Clause e.select.Var) :
    emitClause (fun i => (selectorIndex e i).val) d =
      (clause (selectorFormula e).vars).put (literals e d) := rfl

theorem selector_layout (x : Code) :
    selector x = unary (selectorFormula (tree x)).vars ++
      (unary (tree x).select.cnf.length ++
        emitList (fun i => (selectorIndex (tree x) i).val) (tree x).select.cnf) := by
  simp only [selector,selectorCode,encodeThree,formula,Codec.list,selectorFormula,
    List.length_map,List.flatMap_map,emitList]
  rfl

theorem unary_program {k : Code → ℕ} (h : poly (fun x => clock (k x))) :
    poly (fun x => unary (k x)) := poly_append h (poly_const [false])

theorem emit_program {α : Type} (number : Code → α → ℕ)
    (h : ∀ i, poly (fun x => clock (number x i))) (ds : List (Selector.Clause α)) :
    poly (fun x => emitList (number x) ds) := by
  induction ds with
  | nil => exact poly_const []
  | cons d ds ih =>
    have lit (i : α) (b : Bool) : poly (fun x => unary (number x i) ++ [!b]) :=
      poly_append (unary_program (h i)) (poly_const [!b])
    have hd : poly (fun x => emitClause (number x) d) :=
      poly_append (poly_const (unary 3)) (poly_append (lit d.a d.x)
        (poly_append (lit d.b d.y) (poly_append (lit d.c d.z) (poly_const []))))
    exact poly_append hd ih

def pads (x : Code) (i : Fin 3) := x.length+1+i.val
def seven (x : Code) := emitList (pads x) (force id)

theorem seven_program : poly seven :=
  emit_program pads (fun i => poly_eval ((Poly.size.add (.const 1)).add (.const i.val))) _

theorem seven_eq {n : ℕ} (e : Expr (Fin n)) :
    seven (clock n) = emitList (fun i => (selectorIndex e i).val)
      (force (fun i => .inr (.inl i))) := by
  have hp (i : Fin 3) : (selectorIndex e (.inr (.inl i))).val = pads (clock n) i := by
    simp [selectorIndex,pads,clock]
  simp only [seven,force,emitList,List.flatMap_cons,List.flatMap_nil,emitClause,id_eq,hp]

def ports (x : Code) (i : Fin 3) :=
  if i = 0 then (fstCode x).length else if i = 1 then (fstCode (skip x)).length
  else (skip (skip x)).length

theorem ports_poly (i : Fin 3) : poly (fun x => clock (ports x i)) := by
  have hs : poly skip := ⟨_,skip_poly⟩
  unfold ports
  by_cases h : i = 0
  · simp only [h,↓reduceIte]; exact poly_comp poly_fst poly_clock
  simp only [h,↓reduceIte]
  by_cases g : i = 1
  · simp only [g,↓reduceIte]; exact poly_comp (poly_comp hs poly_fst) poly_clock
  simp only [g,↓reduceIte]; exact poly_comp (poly_comp hs hs) poly_clock

def gateCode (op : Bool → Bool → Bool) (x : Code) :=
  emitList (ports x) (truth op 0 1 2)

theorem gate_program (op : Bool → Bool → Bool) : poly (gateCode op) :=
  emit_program ports ports_poly _

theorem gate_eq (op : Bool → Bool → Bool) (a b c : ℕ) :
    gateCode op (BitPrograms.pair (clock a) (BitPrograms.pair (clock b) (clock c))) =
      emitList id (truth op a b c) := by
  simp [gateCode,truth,emitList,emitClause,ports,snd_pair,clock]

theorem observed_program_of_parts (hs : poly selector) (hv : poly (fun x => clock (source x).vars))
    (hr : poly residual) : poly observed := by
  apply poly_congr (poly_pair hs (poly_append (poly_comp hv header_program) hr))
  intro x
  rw [observed_eq,assignment_eq,Function.comp_apply]
  simp [clock]


namespace Access
open StandardMachine
variable {n : ℕ}

/-- Read the width, then skip that many unary indices and polarity bits.
On malformed widths the counter saturates at three. -/
inductive State where
  | width (k : Fin 4)
  | number (k : Fin 4)
  | polarity (k : Fin 4)
  deriving Fintype

def tick : State → Bool → State × Symbol
  | .width k, true => (.width ⟨min 3 (k.val+1),by omega⟩,none)
  | .width k, false => (.number k,none)
  | .number k, b =>
    if k = 0 then (.number 0,some b)
    else (if b then .number k else .polarity k,none)
  | .polarity k, _ => (.number ⟨k.val-1,by omega⟩,none)

def reader (q : State) : Scanner State := ⟨q,tick,fun _ => none⟩
def scan (q : State) := scanBits (reader (.width 0)) q

theorem scan_cons (q : State) (b : Bool) (w : Code) :
    scan q (b::w) = (tick q b).2.toList ++ scan (tick q b).1 w := rfl

theorem size (q : State) (x : Code) : (scan q x).length ≤ x.length := by
  induction x generalizing q with
  | nil => exact le_rfl
  | cons b x ih =>
    rw [scan_cons,List.length_append,List.length_cons]
    have h := ih (tick q b).1
    cases (tick q b).2 <;> simp only [Option.toList_none,Option.toList_some,
      List.length_nil,List.length_singleton] <;> omega

theorem iter_poly (q : State) {k : Code → ℕ} {g : Code → Code}
    (hk : poly (fun x => clock (k x))) (hg : poly g) :
    poly (fun x => (scan q)^[k x] (g x)) := by
  have h : poly (boundedFold (scan q)) := by
    have eq (r : State) (x : Code) : scanBits (reader q) r x = scan r x := by
      induction x generalizing r with
      | nil => rfl
      | cons b x ih => rw [scanBits,scan_cons,ih]; rfl
    have hc := scan_clean (reader q)
    rw [show scanBits (reader q) (reader q).init = scan q from funext (eq q)] at hc
    refine ⟨_,boundedFold_poly (L := .size) hc ?_⟩
    intro s i _
    change _ ≤ s.length
    have he (x : Code) (j : ℕ) : ((scan q)^[j] x).length ≤ x.length := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => rw [Function.iterate_succ_apply']; exact (size q _).trans ih
    exact (he _ _).trans ((Nat.le_add_left _ _).trans (split_bound s))
  exact poly_congr (poly_comp (poly_timed hk hg) h) (fun _ => fold_timed _ _ _)

@[simp] theorem passthrough (w : Code) : scan (.number 0) w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons b) ih

theorem field_skip (k : Fin 4) (hk : k ≠ 0) (i : ℕ) (b : Bool) (w : Code) :
    scan (.number k) (unary i ++ b :: w) = scan (.number ⟨k.val-1,by omega⟩) w := by
  induction i with
  | zero =>
    change scan (.number k) (false :: b :: w) = _
    simp [scan_cons,tick,hk]
  | succ i ih =>
    change scan (.number k) (true :: (unary i ++ b :: w)) = _
    simpa [scan_cons,tick,hk] using ih

def lit (n : ℕ) := (index n).prod bit

theorem skip_literals (l : PositiveSAT.Clause n) (k : Fin 4) (h : k.val = l.length)
    (w : Code) : scan (.number k) (l.flatMap (lit n).put ++ w) = w := by
  induction l generalizing k with
  | nil =>
    have he : k = 0 := Fin.ext h
    rw [he]; exact passthrough w
  | cons a l ih =>
    rw [List.flatMap_cons,List.append_assoc]
    change scan (.number k) ((unary a.1.val ++ [a.2]) ++ _) = _
    rw [List.append_assoc,List.singleton_append,field_skip k (by simp at h; omega)]
    exact ih _ (by simp at h ⊢; omega)

theorem width_skip (k : ℕ) (hk : k ≤ 3) (w : Code) :
    scan (.width 0) (unary k ++ w) = scan (.number ⟨k,by omega⟩) w := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rfl

theorem clause_skip (l : PositiveSAT.Clause n) (h : l.length ≤ 3) (w : Code) :
    scan (.width 0) ((clause n).put l ++ w) = w := by
  change scan (.width 0) ((unary l.length ++ l.flatMap (lit n).put) ++ w) = w
  rw [List.append_assoc,width_skip _ h,skip_literals _ _ rfl]

theorem skip_many {α : Type} (put : α → Code) (step : Code → Code)
    (xs : List α) (h : ∀ a ∈ xs, ∀ w, step (put a ++ w) = w) (j : ℕ) (w : Code)
    (hj : j ≤ xs.length) :
    step^[j] (xs.flatMap put ++ w) = (xs.drop j).flatMap put ++ w := by
  induction j generalizing xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons a xs =>
      rw [Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,
        h a (by simp),List.drop_succ_cons]
      exact ih xs (fun t ht => h t (List.mem_cons_of_mem _ ht)) (by simpa using hj)

def body (x : Code) := (splitTime (splitTime x).2).2
def row (x : Code) (i : ℕ) := (scan (.width 0))^[i] (body x)
def entry (x : Code) (i j : ℕ) :=
  (scan (.number 1))^[j] (splitTime (row x i)).2

theorem row_poly {i : Code → ℕ} (hi : poly (fun x => clock (i x))) :
    poly (fun x => row x (i x)) := by
  have h : poly (fun x => (splitTime x).2) := poly_congr ⟨_,scan_poly payload⟩ payload_eq
  exact iter_poly _ hi (poly_comp h h)

theorem entry_poly {i j : Code → ℕ} (hi : poly (fun x => clock (i x)))
    (hj : poly (fun x => clock (j x))) : poly (fun x => entry x (i x) (j x)) := by
  have h : poly (fun x => (splitTime x).2) := poly_congr ⟨_,scan_poly payload⟩ payload_eq
  exact iter_poly _ hj (poly_comp (row_poly hi) h)

@[simp] theorem split_unary (k : ℕ) (x : Code) : splitTime (unary k ++ x) = (k,x) := by
  rw [unary,List.append_assoc,List.singleton_append]
  exact split_timed k x

theorem row_eq (F : Three) (i : ℕ) (h : i ≤ F.clauses.length) :
    row (encodeThree F) i = (F.clauses.drop i).flatMap (clause F.vars).put := by
  have e : body (encodeThree F) = F.clauses.flatMap (clause F.vars).put := by
    change body (unary F.vars ++ (unary F.clauses.length ++ _)) = _
    simp [body]
  rw [row,e]
  simpa using skip_many (clause F.vars).put (scan (.width 0)) F.clauses
    (fun l hl => clause_skip l (F.valid l hl)) i [] h

theorem entry_eq (F : Three) (i : Fin F.clauses.length) (j : ℕ)
    (h : j ≤ F.clauses[i.val].length) :
    entry (encodeThree F) i.val j =
      (F.clauses[i.val].drop j).flatMap (lit F.vars).put ++
        (F.clauses.drop (i.val+1)).flatMap (clause F.vars).put := by
  rw [entry,row_eq _ _ i.isLt.le,List.drop_eq_getElem_cons i.isLt,List.flatMap_cons]
  change (scan (.number 1))^[j] (splitTime ((unary _ ++ _) ++ _)).2 = _
  rw [List.append_assoc,split_unary]
  apply skip_many _ _ _ _ _ _ h
  intro a _ w
  simpa [lit] using skip_literals [a] 1 rfl w

end Access

namespace Validate
open StandardMachine
open Access (split_unary lit)

def peelScan : Scanner Bool :=
  ⟨false,fun prev b => (b,if b && !prev then none else some b),fun _ => none⟩
def peel := scanBits peelScan false

theorem peel_length (s : Code) : (peel s).length ≤ s.length := by
  have aux (q : Bool) : (scanBits peelScan q s).length ≤ s.length := by
    induction s generalizing q with
    | nil => exact le_rfl
    | cons b s ih =>
      rw [scanBits,List.length_append,List.length_cons]
      have h := ih (peelScan.tick q b).1
      cases (peelScan.tick q b).2 <;> simp only [Option.toList_none,Option.toList_some,
        List.length_nil,List.length_singleton] <;> omega
  exact aux false

theorem peel_poly : poly (boundedFold peel) := by
  refine ⟨_,boundedFold_poly (L := .size) (scan_clean peelScan) ?_⟩
  intro s i _
  change (peel^[i] (splitTime s).2).length ≤ s.length
  have aux (w : Code) (j : ℕ) : (peel^[j] w).length ≤ w.length := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact (peel_length _).trans ih
  exact (aux _ _).trans ((Nat.le_add_left _ _).trans (split_bound s))

theorem peel_field (k : ℕ) (s : Code) :
    peel (unary k ++ s) = unary (k-1) ++ peel s := by
  have e (j : ℕ) : scanBits peelScan true (unary j ++ s) = unary j ++ peel s := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (List.cons true) ih
  cases k with
  | zero => rfl
  | succ k => exact e k

def limit (n : ℕ) (s : Code) := true ∉ peel^[n] s
theorem limit_field (n k : ℕ) (s : Code) :
    limit n (unary k ++ s) ↔ k ≤ n ∧ limit n s := by
  have aux (i j : ℕ) : peel^[i] (unary j ++ s) = unary (j-i) ++ peel^[i] s := by
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,peel_field,← Nat.sub_add_eq,Function.iterate_succ_apply']
  unfold limit
  rw [aux]
  simp [unary,Nat.sub_eq_zero_iff_le]

inductive Phase where
  | width (k : Fin 4)
  | num (k : Fin 3)
  | sign (k : Fin 3)
  deriving Fintype

inductive Mode where
  | errors | count | indices

def out (mode : Mode) (err cnt idx : Symbol) :=
  match mode with
  | .errors => err
  | .count => cnt
  | .indices => idx

def next (k : ℕ) : Phase :=
  if h : 0 < k ∧ k ≤ 3 then .num ⟨k-1,by omega⟩ else .width 0

def check (mode : Mode) : Scanner Phase where
  init := .width 0
  tick q b := match q,b with
    | .width k,true => (.width ⟨min 3 (k.val+1),by omega⟩,
        out mode (if k.val = 3 then some true else none) none none)
    | .width k,false => (next k.val,out mode none (some true) none)
    | .num k,true => (.num k,out mode none none (some true))
    | .num k,false => (.sign k,out mode none none (some true))
    | .sign k,_ => (next k.val,out mode none none (some false))
  finish q := match q with
    | .width k => if k.val = 0 then none else out mode (some true) none none
    | _ => out mode (some true) none none

def runScan (m : Mode) := scanBits (check m)
def OK (n m : ℕ) (q : Phase) (s : Code) :=
  runScan .errors q s = [] ∧ (runScan .count q s).length = m ∧ limit n (runScan .indices q s)

theorem split (s : Code) : (∃ k, s = clock k) ∨ ∃ k w, s = unary k ++ w := by
  induction s with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b s ih =>
    cases b
    · exact Or.inr ⟨0,s,rfl⟩
    rcases ih with ⟨k,rfl⟩|⟨k,w,rfl⟩
    · exact Or.inl ⟨k+1,rfl⟩
    exact Or.inr ⟨k+1,w,rfl⟩

theorem num_field (k : Fin 3) (i : ℕ) (b : Bool) (w : Code) (n m : ℕ) :
    OK n m (.num k) (unary i ++ b :: w) ↔ i < n ∧ OK n m (next k.val) w := by
  have a (j : ℕ) : runScan .errors (.num k) (unary j ++ b :: w) =
      runScan .errors (next k.val) w := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  have d (j : ℕ) : runScan .count (.num k) (unary j ++ b :: w) =
      runScan .count (next k.val) w := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  have e (j : ℕ) : runScan .indices (.num k) (unary j ++ b :: w) =
      unary (j+1) ++ runScan .indices (next k.val) w := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (List.cons true) ih
  rw [OK,a,d,e,limit_field,OK]
  exact ⟨fun ⟨p,q,r,t⟩ => ⟨r,p,q,t⟩,fun ⟨r,p,q,t⟩ => ⟨p,q,r,t⟩⟩

theorem complete_field {n m : ℕ} {k : Fin 3} {s : Code} (h : OK n m (.num k) s) :
    ∃ i b w, s = unary i ++ b :: w := by
  have miss (j : ℕ) : runScan .errors (.num k) (clock j) = [true] := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  have sign (j : ℕ) : runScan .errors (.num k) (unary j ++ []) = [true] := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  rcases split s with ⟨i,rfl⟩|⟨i,_|⟨b,w⟩,rfl⟩
  · exact (List.cons_ne_nil _ _ ((miss i).symm.trans h.1)).elim
  · exact (List.cons_ne_nil _ _ ((sign i).symm.trans h.1)).elim
  · exact ⟨i,b,w,rfl⟩


theorem next_succ (k : ℕ) (h : k+1 ≤ 3) :
    next (k+1) = .num ⟨k,by omega⟩ := by simp [next,h]

theorem literals_iff (n m k : ℕ) (hk : k ≤ 3) (s : Code) :
    OK n m (next k) s ↔ ∃ (l : PositiveSAT.Clause n) (w : Code), l.length = k ∧
      s = l.flatMap (Access.lit n).put ++ w ∧ OK n m (.width 0) w := by
  induction k generalizing s with
  | zero =>
    constructor
    · exact fun h => ⟨[],s,rfl,rfl,h⟩
    · rintro ⟨l,w,hl,rfl,h⟩
      rw [List.length_eq_zero_iff.mp hl]
      exact h
  | succ k ih =>
    rw [next_succ _ hk]
    constructor
    · intro h
      obtain ⟨i,b,z,rfl⟩ := complete_field h
      obtain ⟨hi,hz⟩ := (num_field _ _ _ _ _ _).mp h
      obtain ⟨l,w,hl,rfl,hw⟩ := (ih (by omega) z).mp hz
      refine ⟨(⟨i,hi⟩,b)::l,w,by simp [hl],?_,hw⟩
      simp [Access.lit,index,Codec.prod,bit]
    · rintro ⟨_|⟨⟨i,b⟩,l⟩,w,hl,rfl,hw⟩
      · simp at hl
      have hz := (ih (by omega) (l.flatMap (Access.lit n).put ++ w)).mpr
        ⟨l,w,by simpa using hl,rfl,hw⟩
      rw [List.flatMap_cons,List.append_assoc]
      change OK _ _ _ ((unary i.val ++ [b]) ++ _)
      rw [List.append_assoc,List.singleton_append,num_field]
      exact ⟨i.isLt,hz⟩

theorem width (n m k : ℕ) (w : Code) :
    OK n m (.width 0) (unary k ++ w) ↔
      k ≤ 3 ∧ (runScan .count (next k) w).length+1 = m ∧
      runScan .errors (next k) w = [] ∧ limit n (runScan .indices (next k) w) := by
  by_cases hk : k ≤ 3
  · have aux (j : ℕ) (hj : j ≤ 3) : OK n m (.width 0) (unary j ++ w) ↔
        (runScan .count (next j) w).length+1 = m ∧
        runScan .errors (next j) w = [] ∧ limit n (runScan .indices (next j) w) := by
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;>
          exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩
    exact (aux k hk).trans (and_iff_right hk).symm
  · obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
    have h : runScan .errors (.width 0) (unary (j+4) ++ w) ≠ [] := by
      exact List.cons_ne_nil true (runScan .errors (.width 3) (unary j ++ w))
    exact iff_of_false (fun he => h he.1) (fun he => hk he.1)

theorem truncated (n m k : ℕ) (h : OK n m (.width 0) (clock k)) : k = 0 ∧ m = 0 := by
  by_cases hk : k ≤ 3
  · have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact ⟨rfl,h.2.1.symm⟩
    all_goals exact (List.cons_ne_nil true [] h.1).elim
  obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
  exact (List.cons_ne_nil true (runScan .errors (.width 3) (clock j)) h.1).elim

theorem body_iff (n m : ℕ) (s : Code) :
    OK n m (.width 0) s ↔ ∃ cs : List (PositiveSAT.Clause n),
      cs.length = m ∧ ThreeOK cs ∧ s = cs.flatMap (clause n).put := by
  induction m generalizing s with
  | zero =>
    constructor
    · intro h
      rcases split s with ⟨j,rfl⟩|⟨k,w,rfl⟩
      · obtain ⟨rfl,_⟩ := truncated _ _ _ h
        exact ⟨[],rfl,by simp [ThreeOK],rfl⟩
      · exact (Nat.succ_ne_zero _ ((width _ _ _ _).mp h).2.1).elim
    · rintro ⟨cs,hl,_,rfl⟩
      rw [List.length_eq_zero_iff.mp hl]
      refine ⟨rfl,rfl,?_⟩
      have e : peel^[n] [] = [] := Function.iterate_fixed (show peel [] = [] from rfl) _
      exact fun h => List.not_mem_nil (e ▸ (show true ∈ peel^[n] [] from h))
  | succ m ih =>
    constructor
    · intro h
      rcases split s with ⟨j,rfl⟩|⟨k,w,rfl⟩
      · exact (Nat.succ_ne_zero _ (truncated _ _ _ h).2).elim
      obtain ⟨hk,hc,he,hl⟩ := (width _ _ _ _).mp h
      obtain ⟨l,z,hlen,rfl,hz⟩ := (literals_iff n m k hk w).mp ⟨he,Nat.succ.inj hc,hl⟩
      obtain ⟨cs,hcs,hok,rfl⟩ := (ih z).mp hz
      refine ⟨l::cs,by simp [hcs],?_,?_⟩
      · intro c h
        rcases List.mem_cons.mp h with rfl|hc'
        · omega
        exact hok _ hc'
      · rw [List.flatMap_cons]
        change _ = (unary l.length ++ l.flatMap (Access.lit n).put) ++ _
        rw [hlen,List.append_assoc]
    · rintro ⟨_|⟨l,cs⟩,hlen,hok,rfl⟩
      · simp at hlen
      have hl := hok l (by simp)
      have hcs := (ih _).mpr ⟨cs,by simpa using hlen,
        fun c hc => hok c (List.mem_cons_of_mem _ hc),rfl⟩
      rw [List.flatMap_cons]
      change OK _ _ _ ((unary l.length ++ l.flatMap (Access.lit n).put) ++ _)
      rw [List.append_assoc,width]
      have h := (literals_iff n m _ hl _).mpr ⟨l,_,rfl,rfl,hcs⟩
      exact ⟨hl,congrArg Nat.succ h.2.1,h.1,h.2.2⟩


def ones : Scanner Unit :=
  ⟨(),fun _ b => ((),if b then some true else none),fun _ => none⟩

theorem ones_empty (s : Code) : scanBits ones () s = [] ↔ true ∉ s := by
  induction s with
  | nil => simp [scanBits,ones]
  | cons b s ih => cases b <;> simp [scanBits,ones] at ih ⊢; assumption

def len (s : Code) := (splitTime s).1
def rest (s : Code) := (splitTime s).2
def incomplete (x : Code) := clock (len x+1-x.length)
def mismatch (m : ℕ) (s : Code) := clock (m-s.length) ++ clock (s.length-m)
def faults (x : Code) :=
  let z := Access.body x
  incomplete x ++ incomplete (rest x) ++ runScan .errors (.width 0) z ++
    mismatch (len (rest x)) (runScan .count (.width 0) z) ++
    scanBits ones () (peel^[len x] (runScan .indices (.width 0) z))

theorem mismatch_iff (m : ℕ) (s : Code) : mismatch m s = [] ↔ s.length = m := by
  simp [mismatch,clock]; omega

theorem incomplete_iff (x : Code) : incomplete x = [] ↔ len x < x.length := by
  simp [incomplete,clock]; omega

theorem faults_iff (x : Code) : faults x = [] ↔
    len x < x.length ∧ len (rest x) < (rest x).length ∧
      OK (len x) (len (rest x)) (.width 0) (Access.body x) := by
  simp only [faults,List.append_eq_nil_iff,incomplete_iff,mismatch_iff,ones_empty,OK,limit]
  tauto

theorem reconstruct (s : Code) (h : len s < s.length) : s = unary (len s) ++ rest s := by
  rcases split s with ⟨j,rfl⟩|⟨j,w,rfl⟩
  · have he : splitTime (clock j) = (j,[]) := by
      clear h
      induction j with
      | zero => rfl
      | succ j ih =>
        change splitTime (true :: clock j) = _
        rw [splitTime,ih]
    unfold len at h
    rw [he] at h
    simp [clock] at h
  · simp [len,rest]

theorem ok_encode (F : Three) : faults (encodeThree F) = [] := by
  rw [faults_iff]
  change let x := unary F.vars ++ (unary F.clauses.length ++ F.clauses.flatMap (clause F.vars).put)
         len x < x.length ∧ len (rest x) < (rest x).length ∧
           OK (len x) (len (rest x)) (.width 0) (Access.body x)
  simp only [len,rest,Access.body,split_unary,List.length_append,unary_length]
  exact ⟨by omega,by omega,(body_iff _ _ _).mpr ⟨F.clauses,rfl,F.valid,rfl⟩⟩

theorem valid_iff (x : Code) : faults x = [] ↔ ∃ F, decodeThree x = some F := by
  constructor
  · intro h
    obtain ⟨a,b,d⟩ := (faults_iff x).mp h
    obtain ⟨cs,hc,hv,he⟩ := (body_iff _ _ _).mp d
    let F : Three := ⟨len x,cs,hv⟩
    have eq : encodeThree F = x := by
      change unary (len x) ++ (unary cs.length ++ cs.flatMap (clause (len x)).put) = x
      rw [hc,← he]
      change unary (len x) ++ (unary (len (rest x)) ++ rest (rest x)) = x
      rw [← reconstruct (rest x) b,← reconstruct x a]
    exact ⟨F,eq ▸ decodeThree_encode F⟩
  · rintro ⟨F,h⟩
    rw [← three_canonical h]
    exact ok_encode F

theorem len_poly : poly (fun x => clock (len x)) := poly_congr ⟨_,scan_poly lead⟩ lead_eq
theorem rest_poly : poly rest := poly_congr ⟨_,scan_poly payload⟩ payload_eq

theorem incomplete_poly : poly incomplete := by
  have h : poly (fun x => clock (len x+1)) := by
    apply poly_congr (poly_append len_poly (poly_const [true]))
    intro x; simp [clock,List.replicate_succ']
  exact poly_sub h poly_clock

theorem faults_poly : poly faults := by
  have hb : poly Access.body := poly_comp rest_poly rest_poly
  have hr (mode : Mode) : poly (fun s => runScan mode (.width 0) (Access.body s)) :=
    poly_comp hb ⟨_,scan_poly (check mode)⟩
  have h1 : poly (fun s => clock (len (rest s))) := poly_comp rest_poly len_poly
  have h2 : poly (fun s => clock (runScan .count (.width 0) (Access.body s)).length) :=
    poly_comp (hr .count) poly_clock
  have hm := poly_append (poly_sub h1 h2) (poly_sub h2 h1)
  have hi : poly (fun x => peel^[len x] (runScan .indices (.width 0) (Access.body x))) :=
    poly_congr (poly_comp (poly_timed len_poly (hr .indices)) peel_poly)
      (fun _ => fold_timed _ _ _)
  exact poly_append (poly_append (poly_append (poly_append incomplete_poly
    (poly_comp rest_poly incomplete_poly)) (hr .errors)) hm)
    (poly_comp hi ⟨_,scan_poly ones⟩)


/-- A true bit in the unary prefix records a nonempty fault list. -/
def gate (keep : Bool) : Scanner (Bool × Bool) where
  init := (false,false)
  tick s b := if s.1 then (s,if s.2 = keep then some b else none)
    else (if b then (false,true) else (true,s.2),none)
  finish _ := none

theorem gate_ok (keep : Bool) (n : ℕ) (w : Code) :
    scanBits (gate keep) (false,false) (timed n w) =
      if decide (0 < n) = keep then w else [] := by
  have tail (a : Bool) : scanBits (gate keep) (true,a) w = if a = keep then w else [] := by
    induction w with
    | nil => simp [scanBits,gate]
    | cons b w ih =>
      by_cases h : a = keep <;> simp [scanBits,gate,h] at ih ⊢ <;> exact ih
  have bad (k : ℕ) : scanBits (gate keep) (false,true) (timed k w) =
      if true = keep then w else [] := by
    induction k with
    | zero => exact tail true
    | succ k ih => exact ih
  cases n with
  | zero => exact tail false
  | succ n => exact bad n

theorem choose_poly {f g : Code → Code} (hf : poly f) (hg : poly g) :
    poly (fun s => if faults s = [] then f s else g s) := by
  have piece (b : Bool) (u : Code → Code) (hu : poly u) :
      poly (fun s => if decide (0 < (faults s).length) = b then u s else []) := by
    have h : poly (fun x => clock (faults x).length) := poly_comp faults_poly poly_clock
    exact poly_congr (poly_comp (poly_timed h hu) ⟨_,scan_poly (gate b)⟩)
      (fun x => gate_ok b _ _)
  apply poly_congr (poly_append (piece false f hf) (piece true g hg))
  intro x
  cases faults x <;> simp

def normalize (x : Code) := if faults x = [] then x else encodeThree impossible

theorem normalize_poly : poly normalize := choose_poly poly_id (poly_const _)

theorem normalize_eq (x : Code) : normalize x = encodeThree (source x) := by
  unfold normalize source
  split
  · rename_i e
    obtain ⟨F,h⟩ := (valid_iff x).mp e
    rw [h]; exact (three_canonical h).symm
  · rename_i e
    cases h : decodeThree x with
    | none => rfl
    | some F => exact (e ((valid_iff x).mpr ⟨F,h⟩)).elim

theorem source_program : poly (fun x => encodeThree (source x)) :=
  poly_congr normalize_poly normalize_eq

theorem vars_program : poly (fun x => clock (source x).vars) := by
  apply poly_congr (poly_comp source_program len_poly)
  intro x
  change clock (len (unary (source x).vars ++ _)) = _
  simp [len]

theorem count_program : poly (fun x => clock (source x).clauses.length) := by
  apply poly_congr (poly_comp (poly_comp source_program rest_poly) len_poly)
  intro x
  change clock (len (rest (unary (source x).vars ++
    (unary (source x).clauses.length ++ _)))) = _
  simp [len,rest]


theorem row_program {i : Code → ℕ} (hi : poly (fun x => clock (i x))) :
    poly (fun x => Access.row (encodeThree (source x)) (i x)) :=
  Access.iter_poly _ hi (poly_comp (poly_comp source_program rest_poly) rest_poly)

theorem entry_program {i j : Code → ℕ} (hi : poly (fun x => clock (i x)))
    (hj : poly (fun x => clock (j x))) :
    poly (fun x => Access.entry (encodeThree (source x)) (i x) (j x)) :=
  Access.iter_poly _ hj (poly_comp (row_program hi) rest_poly)

def inspect (x : Code) (i j : ℕ) :=
  let s := Access.entry (encodeThree (source x)) i j
  unary (len s) ++ (rest s).take 1

theorem inspect_program {i j : Code → ℕ} (hi : poly (fun x => clock (i x)))
    (hj : poly (fun x => clock (j x))) : poly (fun x => inspect x (i x) (j x)) := by
  have h := entry_program hi hj
  exact poly_append (unary_program (k := fun x =>
    len (Access.entry (encodeThree (source x)) (i x) (j x))) (poly_comp h len_poly))
    (poly_take (k := fun _ => 1) (poly_const (clock 1)) (poly_comp h rest_poly))

theorem inspect_eq (x : Code) (i : Fin (source x).clauses.length)
    (j : Fin (source x).clauses[i.val].length) :
    inspect x i.val j.val = (Access.lit (source x).vars).put (source x).clauses[i.val][j.val] := by
  unfold inspect
  rw [Access.entry_eq (source x) i _ j.isLt.le,List.drop_eq_getElem_cons j.isLt,
    List.flatMap_cons,List.append_assoc]
  simp [Access.lit,Codec.prod,index,bit,len,rest]

end Validate

theorem observed_of_output (hs : poly selector) (hr : poly residual) : poly observed :=
  observed_program_of_parts hs Validate.vars_program hr


namespace Layout
open Validate
variable {n : ℕ}

def total (cs : List (PositiveSAT.Clause n)) := (cs.map List.length).sum

def marks : Scanner Unit :=
  ⟨(),fun _ b => ((),if b then none else some true),fun _ => none⟩

theorem marks_unary (j : ℕ) (s : Code) :
    scanBits marks () (unary j ++ s) = true :: scanBits marks () s := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem scan_lits (l : PositiveSAT.Clause n) (hl : l.length ≤ 3) (s : Code) :
    scanBits marks () (runScan .indices (next l.length) (l.flatMap (Access.lit n).put ++ s)) =
    clock l.length ++ scanBits marks () (runScan .indices (.width 0) s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e (k : Fin 3) (b : Bool) (w : Code) (j : ℕ) :
        runScan .indices (.num k) (unary j ++ b :: w) =
        unary (j+1) ++ runScan .indices (next k.val) w := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (List.cons true) ih
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,next_succ _ hl]
    change scanBits _ _ (runScan _ _ ((unary a.1.val ++ [a.2]) ++ _)) = _
    rw [List.append_assoc,List.singleton_append,e,marks_unary]
    exact congrArg (List.cons true) (ih (by simp at hl; omega))

theorem scan_total (cs : List (PositiveSAT.Clause n)) (h : ThreeOK cs) :
    scanBits marks () (runScan .indices (.width 0) (cs.flatMap (clause n).put)) =
    clock (total cs) := by
  induction cs with
  | nil => rfl
  | cons l cs ih =>
    have hw (k : ℕ) (hk : k ≤ 3) (s : Code) :
        runScan .indices (.width 0) (unary k ++ s) = runScan .indices (next k) s := by
      have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases ht with rfl|rfl|rfl|rfl <;> rfl
    have hl := h l (by simp)
    rw [List.flatMap_cons]
    change scanBits _ _ (runScan _ _ ((unary l.length ++ l.flatMap (Access.lit n).put) ++ _)) = _
    rw [List.append_assoc,hw _ hl,scan_lits _ hl,ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    simp [total,clock]

def suffix (x : Code) (i : ℕ) :=
  scanBits marks () (runScan .indices (.width 0) (Access.row (encodeThree (source x)) i))

theorem suffix_eq (x : Code) (i : ℕ) (hi : i ≤ (source x).clauses.length) :
    suffix x i = clock (total ((source x).clauses.drop i)) := by
  unfold suffix
  rw [Access.row_eq _ _ hi]
  exact scan_total _ (fun l h => (source x).valid l (List.mem_of_mem_drop h))

theorem suffix_program {i : Code → ℕ} (hi : poly (fun x => clock (i x))) :
    poly (fun x => suffix x (i x)) :=
  poly_comp (poly_comp (row_program hi) ⟨_,scan_poly (check .indices)⟩) ⟨_,scan_poly marks⟩

abbrev Num (i : Code → ℕ) := poly (fun x => clock (i x))
theorem add {i j : Code → ℕ} (hi : Num i) (hj : Num j) : Num (fun x => i x + j x) := by
  apply poly_congr (poly_append hi hj)
  intro x; simp [clock]

theorem times (k : ℕ) {i : Code → ℕ} (hi : Num i) : Num (fun x => k * i x) := by
  apply poly_congr (poly_comp hi (poly_eval (.mul (.const k) .size)))
  intro x; simp [clock,Poly.eval]

theorem total_program : Num (fun x => total (source x).clauses) := by
  apply poly_congr (suffix_program (i := fun _ => 0) (poly_const []))
  intro x; rw [suffix_eq x 0 (Nat.zero_le _),List.drop_zero]

theorem offset_program {i : Code → ℕ} (hi : Num i) :
    Num (fun x => total ((source x).clauses.take (i x))) := by
  have clamp : Num (fun x => min (i x) (source x).clauses.length) := by
    apply poly_congr (poly_take hi count_program)
    intro x; simp [clock]
  have hs : Num (fun x => total ((source x).clauses.drop (min (i x) (source x).clauses.length))) :=
    poly_congr (suffix_program clamp) (fun x => suffix_eq _ _ (min_le_right _ _))
  apply poly_congr (poly_sub total_program hs)
  intro x
  have e : total (source x).clauses =
      total ((source x).clauses.take (i x)) + total ((source x).clauses.drop (i x)) := by
    unfold total
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  have d : (source x).clauses.drop (min (i x) (source x).clauses.length) =
      (source x).clauses.drop (i x) := by
    rcases le_total (i x) (source x).clauses.length with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,List.drop_length,List.drop_eq_nil_of_le h]
  rw [d,e,Nat.add_sub_cancel]

def cost {α : Type} : Expr α → ℕ
  | .lit .. => 2
  | .const .. => 1
  | .gate _ l r => cost l + cost r + 4

theorem emit_cost {α β : Type} (v : α → β) (p : Fin 3 → β) (e : Expr α) (g : e.Aux → β) :
    (emit v p e g).length = cost e := by
  induction e with
  | lit | const => rfl
  | gate f l r hl hr => simp [Expr.emit,cost,hl,hr,truth,Nat.add_assoc]

theorem cnf_cost {α : Type} (e : Expr α) : e.cnf.length = cost e + 8 := by
  simp [cnf,force,emit_cost]

theorem cost_rename {α β : Type} (f : α → β) (e : Expr α) : cost (rename f e) = cost e := by
  induction e <;> simp_all [rename,cost]

theorem cost_zeros {α : Type} (l : List α) : cost (zeros l) = 6*l.length+1 := by
  induction l <;> simp_all [Expr.zeros,cost]; omega

theorem cost_cnf (cs : List (PositiveSAT.Clause n)) :
    cost (fromCNF cs) = 6*total cs + 5*cs.length + 1 := by
  have aux (l : PositiveSAT.Clause n) : cost (disj l) = 6*l.length+1 := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a; simp [disj,cost,ih]; omega
  induction cs with
  | nil => rfl
  | cons l cs ih =>
    rw [fromCNF,cost,aux,ih]
    simp [total]; omega

theorem dims_exact (x : Code) :
    (selectorFormula (tree x)).vars =
      3*(source x).vars+2*total (source x).clauses+2*(source x).clauses.length+11 ∧
    (tree x).select.cnf.length =
      6*(source x).vars+6*total (source x).clauses+5*(source x).clauses.length+26 := by
  constructor
  · change (source x).vars+1+(3+(tree x).select.nodes) = _
    simp only [select,nodes,zeros_nodes,List.length_finRange,rename_nodes,tree,fromCNF_nodes,total]
    omega
  · rw [cnf_cost]
    simp only [select,cost,cost_zeros,List.length_finRange,cost_rename,tree,cost_cnf]
    omega

def metaBits (x : Code) :=
  unary (selectorFormula (tree x)).vars ++ unary (tree x).select.cnf.length

theorem meta_program : poly metaBits := by
  have a := add (add (add (times 3 vars_program) (times 2 total_program))
    (times 2 count_program)) (show Num (fun _ => 11) from poly_const (clock 11))
  have b := add (add (add (times 6 vars_program) (times 6 total_program))
    (times 5 count_program)) (show Num (fun _ => 26) from poly_const (clock 26))
  apply poly_congr (poly_append (unary_program a) (unary_program b))
  intro x
  rw [metaBits,(dims_exact x).1,(dims_exact x).2]


/-- Preorder address of the conjunction for clause i. The outer selector
and the zero test consume 2n+6 auxiliary addresses before the source tree. -/
def base (x : Code) (i : ℕ) :=
  3*(source x).vars + 10 + 2*(min i (source x).clauses.length) +
    2*total ((source x).clauses.take i)

theorem base_program {i : Code → ℕ} (hi : Num i) : Num (fun x => base x (i x)) := by
  have hm : Num (fun x => min (i x) (source x).clauses.length) := by
    apply poly_congr (poly_take hi count_program)
    intro x; simp [clock]
  exact add (add (add (times 3 vars_program) (show Num (fun _ => 10) from poly_const (clock 10)))
    (times 2 hm)) (times 2 (offset_program hi))

theorem base_step (x : Code) (i : Fin (source x).clauses.length) :
    base x (i.val+1) = base x i.val + 2*(source x).clauses[i.val].length + 2 := by
  simp only [base,min_eq_left i.isLt.le,min_eq_left (Nat.succ_le_of_lt i.isLt),
    List.take_succ_eq_append_getElem i.isLt,total,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

def conjBlock (x : Code) (i : ℕ) :=
  emitList id (truth (· && ·) (base x i + 1) (base x (i+1)) (base x i))

theorem conj_program {i : Code → ℕ} (hi : Num i) : poly (fun x => conjBlock x (i x)) := by
  have one : Num (fun _ => 1) := poly_const (clock 1)
  have a := base_program hi
  have b := base_program (add hi one)
  apply poly_congr (poly_comp (poly_pair (add a one) (poly_pair b a)) (gate_program (· && ·)))
  intro x
  exact gate_eq _ _ _ _

end Layout

namespace Serialize
open Layout
variable {α β : Type} {n : ℕ}

def binary (f : Bool → Bool → Bool) (a b c : ℕ) := emitList id (truth f a b c)
def literal (i r p : ℕ) (f : Bool → Bool) :=
  emitList id [⟨i,r,p,false,!(f false),false⟩,⟨i,r,p,true,!(f true),false⟩]
def fixed (r p : ℕ) (b : Bool) := emitList id [⟨r,p,p+1,!b,false,false⟩]

/-- Nodes have preorder addresses. Clauses are written after their children. -/
def compile (v : α → ℕ) (p : ℕ) : Expr α → ℕ → Code
  | .lit i f, k => literal (v i) k p f
  | .const b, k => fixed k p b
  | .gate f l r, k => compile v p l (k+1) ++ compile v p r (k+1+l.nodes) ++
      binary f (k+1) (k+1+l.nodes) k

theorem root_zero (e : Expr α) : (auxIndex e e.root).val = 0 := by
  cases e <;> rfl

theorem left_addr (l r : Expr α) (f : Bool → Bool → Bool) (i : l.Aux) :
    (auxIndex (.gate f l r) (some (.inl i))).val = (auxIndex l i).val + 1 := by
  rfl

theorem right_addr (l r : Expr α) (f : Bool → Bool → Bool) (i : r.Aux) :
    (auxIndex (.gate f l r) (some (.inr i))).val = l.nodes + (auxIndex r i).val + 1 := by
  rfl

theorem emit_append (a : β → ℕ) (u v : List (Selector.Clause β)) :
    emitList a (u ++ v) = emitList a u ++ emitList a v := List.flatMap_append

theorem compile_eq (a : β → ℕ) (v : α → β) (p : Fin 3 → β) (z : ℕ)
    (hz : ∀ i, a (p i) = z+i.val) (e : Expr α) (g : e.Aux → β) (k : ℕ)
    (hg : ∀ i, a (g i) = k+(auxIndex e i).val) :
    emitList a (Expr.emit v p e g) = compile (a ∘ v) z e k := by
  induction e generalizing k with
  | lit i f =>
    have h : a (g ()) = k := hg ()
    simp only [Expr.emit,compile,literal,emitList,List.flatMap_cons,List.flatMap_nil,
      emitClause,h,hz,Function.comp_apply,id_eq,Fin.val_zero,Nat.add_zero]
  | const b =>
    have h : a (g ()) = k := hg ()
    simp [Expr.emit,compile,fixed,emitList,emitClause,h,hz]
  | gate f l r hl hr =>
    have x (i : l.Aux) : a (g (some (.inl i))) = k+1+(auxIndex l i).val := by
      refine (hg (some (.inl i))).trans ?_
      exact (congrArg (k + ·) (left_addr l r f i)).trans (by omega)
    have y (i : r.Aux) : a (g (some (.inr i))) = k+1+l.nodes+(auxIndex r i).val := by
      refine (hg (some (.inr i))).trans ?_
      exact (congrArg (k + ·) (right_addr l r f i)).trans (by omega)
    have h : a (g none) = k := hg none
    rw [Expr.emit,emit_append,emit_append,hl _ _ x,hr _ _ y,compile]
    simp only [binary,truth,emitList,List.flatMap_cons,List.flatMap_nil,emitClause,x,y,h,
      root_zero,Nat.add_zero,id_eq]

def address (i : Option (Fin n)) : ℕ := i.elim 0 (fun j => j.val+1)

theorem cnf_eq (e : Expr (Fin n)) :
    emitList (fun i => (selectorIndex e i).val) e.select.cnf =
      seven (clock n) ++ compile address (n+1) e.select (n+4) ++ fixed (n+4) (n+1) true := by
  let a := fun i => (selectorIndex e i).val
  have hp (i : Fin 3) : a (.inr (.inl i)) = n+1+i.val := by simp [a,selectorIndex]
  have hg (i : e.select.Aux) : a (.inr (.inr i)) = n+4+(auxIndex e.select i).val := by
    simp [a,selectorIndex]; omega
  have hv : (a ∘ Sum.inl) = address (n := n) := by
    funext i
    cases i <;> simp [a,selectorIndex,address]
  change emitList a _ = _
  rw [Expr.cnf,emit_append,emit_append,← seven_eq e,
    compile_eq a Sum.inl _ _ hp _ _ _ hg,hv]
  simp [fixed,emitList,emitClause,hp,hg,root_zero]

theorem compile_rename (a : β → ℕ) (p : ℕ) (f : α → β) (e : Expr α) (k : ℕ) :
    compile a p (rename f e) k = compile (a ∘ f) p e k := by
  induction e generalizing k <;> simp_all [rename,compile]

def front (x : Code) :=
  let n := (source x).vars
  let p := n+1
  let r := n+4
  let z := compile address p (Expr.zeros (List.finRange n)) (r+3)
  let right := 3*n+8
  metaBits x ++ seven (clock n) ++ literal 0 (r+2) p Bool.not ++ z ++
    binary (· && ·) (r+2) (r+3) (r+1) ++ literal 0 (right+1) p id

def rear (n : ℕ) :=
  let r := n+4
  let right := 3*n+8
  binary (· && ·) (right+1) (right+2) right ++
    binary (· || ·) (r+1) right r ++ fixed r (n+1) true

theorem selector_parts (x : Code) :
    selector x = front x ++
      compile (fun i : Fin (source x).vars => i.val+1) ((source x).vars+1)
        (tree x) (base x 0) ++ rear (source x).vars := by
  rw [selector_layout,cnf_eq]
  let n := (source x).vars
  have hr : n+4+1+(1+(2*n+1)+1) = 3*n+8 := by omega
  simp only [front,rear,metaBits,select,compile,nodes,zeros_nodes,List.length_finRange,
    compile_rename,base,List.take_zero,total,List.map_nil,List.sum_nil,
    Nat.mul_zero,Nat.add_zero,List.append_assoc]
  unfold n at hr
  rw [hr]
  rfl


/-- The left child is emitted on entry, the parent gate on return. -/
def chain (k : ℕ) (start finish : ℕ → Code) (middle : Code) :=
  (List.range k).flatMap start ++ middle ++ (List.range k).reverse.flatMap finish

theorem chain_step (k : ℕ) (a b : ℕ → Code) (m : Code) :
    chain (k+1) a b m = a 0 ++ chain k (fun j => a (j+1)) (fun j => b (j+1)) m ++ b 0 := by
  have e : List.range (k+1) = 0 :: (List.range k).map (fun j => j+1) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    cases i <;> simp
  simp [chain,e,List.flatMap_map,← List.map_reverse,List.append_assoc]

def rowBlock (x : Code) (i : ℕ) :=
  compile (fun j : Fin (source x).vars => j.val+1) ((source x).vars+1)
    (disj (((source x).clauses[i]?).getD [])) (base x i+1)

def mainBlock (x : Code) :=
  chain (source x).clauses.length (rowBlock x) (conjBlock x)
    (fixed (base x (source x).clauses.length) ((source x).vars+1) true)

theorem disj_nodes (l : PositiveSAT.Clause n) : (disj l).nodes = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a; simp [disj,nodes,ih]; omega

theorem main_eq (x : Code) :
    compile (fun i : Fin (source x).vars => i.val+1) ((source x).vars+1)
      (tree x) (base x 0) = mainBlock x := by
  let cs := (source x).clauses
  let p := (source x).vars+1
  let v := fun i : Fin (source x).vars => i.val+1
  have aux (l : List (PositiveSAT.Clause (source x).vars)) (i : ℕ)
      (hl : cs.drop i = l) (hi : i+l.length = cs.length) :
      compile v p (fromCNF l) (base x i) =
      chain l.length (fun j => rowBlock x (i+j)) (fun j => conjBlock x (i+j))
        (fixed (base x cs.length) p true) := by
    induction l generalizing i with
    | nil => simp [chain,fromCNF,compile,← hi]
    | cons c l ih =>
      have h : i < cs.length := by simp at hi; omega
      have he : cs[i] = c ∧ cs.drop (i+1) = l := by
        rw [List.drop_eq_getElem_cons h] at hl
        exact List.cons.inj hl
      have ha : base x i + 1 + (disj c).nodes = base x (i+1) := by
        have hb : base x (i+1) = base x i + 2*cs[i].length + 2 := base_step x ⟨i,h⟩
        rw [disj_nodes,hb,he.1]; omega
      have hr : rowBlock x i = compile v p (disj c) (base x i+1) := by
        unfold rowBlock
        have hc : (source x).clauses[i]? = some c := (List.getElem?_eq_getElem h).trans
          (congrArg some he.1)
        rw [hc]; rfl
      rw [fromCNF,compile,ha,ih (i+1) he.2 (by simp at hi; omega),List.length_cons,chain_step]
      simp only [Nat.add_zero,hr,show ∀ j, i+1+j = i+(j+1) by intro j; omega]
      rfl
  simpa [tree,mainBlock,cs,v,p] using aux cs 0 (by simp) (by simp)

theorem assembled (x : Code) :
    selector x = front x ++ mainBlock x ++ rear (source x).vars := by
  rw [selector_parts,main_eq]


def negLeaf (n i : ℕ) := literal (i+1) (n+8+2*i) (n+1) Bool.not
def zeroGate (n i : ℕ) := binary (· && ·) (n+8+2*i) (n+9+2*i) (n+7+2*i)
def zeroBlock (n : ℕ) :=
  chain n (negLeaf n) (zeroGate n) (fixed (n+7+2*n) (n+1) true)

theorem zero_eq (n : ℕ) :
    compile address (n+1) (Expr.zeros (List.finRange n)) (n+4+3) = zeroBlock n := by
  have aux (l : List (Fin n)) (i : ℕ)
      (hl : (List.finRange n).drop i = l) (hi : i+l.length = n) :
      compile address (n+1) (Expr.zeros l) (n+7+2*i) =
      chain l.length (fun j => negLeaf n (i+j)) (fun j => zeroGate n (i+j))
        (fixed (n+7+2*n) (n+1) true) := by
    induction l generalizing i with
    | nil =>
      have : i = n := by simpa using hi
      subst i; simp [chain,Expr.zeros,compile]
    | cons c l ih =>
      have h : i < (List.finRange n).length := by simp at hi ⊢; omega
      rw [List.drop_eq_getElem_cons h] at hl
      obtain ⟨hc,ht⟩ := List.cons.inj hl
      have hv : address (some c) = i+1 := by rw [← hc]; simp [address]
      rw [Expr.zeros,compile,compile,hv,nodes,List.length_cons,chain_step]
      rw [show n+7+2*i+1+1 = n+7+2*(i+1) by omega,ih (i+1) ht (by simp at hi; omega)]
      simp only [Nat.add_zero,negLeaf,zeroGate,
        show ∀ j, i+1+j = i+(j+1) by intro j; omega,
        show n+7+2*i+1 = n+8+2*i by omega,show n+7+2*(i+1) = n+9+2*i by omega]
  simpa [zeroBlock] using aux (List.finRange n) 0 (by simp) (by simp)

def disjBlock (l : PositiveSAT.Clause n) (r : ℕ) :=
  chain l.length
    (fun j => match l[j]? with
      | some (a,b) => literal (a.val+1) (r+2*j+1) (n+1) (· == b)
      | none => [])
    (fun j => binary (· || ·) (r+2*j+1) (r+2*j+2) (r+2*j))
    (fixed (r+2*l.length) (n+1) false)

theorem disj_eq (l : PositiveSAT.Clause n) (r : ℕ) :
    compile (fun i : Fin n => i.val+1) (n+1) (disj l) r = disjBlock l r := by
  induction l generalizing r with
  | nil => simp [disj,compile,disjBlock,chain]
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    rw [disj,compile,compile,nodes,ih]
    unfold disjBlock
    rw [List.length_cons,chain_step]
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ, Nat.mul_zero,Nat.add_zero,
      show ∀ j, r+1+1+2*j = r+2*(j+1) by intro j; omega]

end Serialize

namespace Loop
open Validate (rest len)
open Serialize

/- Adapted locally from TemporalFiber.NumericProgram (TF-134), Stack through RN.mul.
   Use Validate.rest and qualify BitPrograms.pair to avoid coupling the two tickets. -/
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
    Reusable (fun s => BitPrograms.pair (f s) (g s)) := time hf.length (hf.append hg)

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

def state (x : Code) (k : ℕ) (z : Code) := BitPrograms.pair x (timed k z)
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


end RN

theorem flat {e : Code → ℕ → Code} {a : Code → ℕ} (ha : RN a)
    (he : Reusable (fun s => e (rest s) (len s))) :
    Reusable (fun s => (List.range (a s)).flatMap (e s)) := by
  apply (Collect.reusable (e := e) (a := a) he ha).congr
  intro s
  generalize a s = n
  induction n with
  | zero => rfl
  | succ n ih => simp [Collect.collect,ih,List.range_succ]


variable {a b c : Code → ℕ} {f : Code → Code}

theorem RN.lift (ha : RN a) : RN (fun s => a (rest s)) :=
  Reusable.tailCode.comp ha

theorem indexR : RN len := Reusable.headCount

theorem chainR {u v : Code → ℕ → Code} (ha : RN a)
    (hu : Reusable (fun s => u (rest s) (len s)))
    (hv : Reusable (fun s => v (rest s) (a (rest s) - 1 - len s)))
    (hf : Reusable f) :
    Reusable (fun s => chain (a s) (u s) (v s) (f s)) := by
  have hr (n : ℕ) : (List.range n).reverse =
      (List.range n).map (fun i => n-1-i) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [List.getElem_reverse]
  apply (((flat (e := u) ha hu).append hf).append
    (flat (e := fun s i => v s (a s-1-i)) ha hv)).congr
  intro s
  simp only [chain,hr,List.flatMap_map]

theorem clauseR (ha : RN a) (hb : RN b) (hc : RN c) (x y z : Bool) :
    Reusable (fun s => emitClause id ⟨a s,b s,c s,x,y,z⟩) := by
  have lit {k : Code → ℕ} (h : RN k) (p : Bool) :
      Reusable (fun s => unary (k s) ++ [!p]) :=
    (Reusable.append h (.const [false])).append (.const [!p])
  exact (Reusable.const (unary 3)).append ((lit ha x).append
    ((lit hb y).append ((lit hc z).append (.const []))))

theorem binaryR (g : Bool → Bool → Bool) (ha : RN a) (hb : RN b) (hc : RN c) :
    Reusable (fun s => binary g (a s) (b s) (c s)) :=
  (clauseR ha hb hc false false (!(g false false))).append
    ((clauseR ha hb hc false true (!(g false true))).append
    ((clauseR ha hb hc true false (!(g true false))).append
    ((clauseR ha hb hc true true (!(g true true))).append (.const []))))

theorem literalR (g : Bool → Bool) (ha : RN a) (hb : RN b) (hc : RN c) :
    Reusable (fun s => literal (a s) (b s) (c s) g) :=
  (clauseR ha hb hc false (!(g false)) false).append
    ((clauseR ha hb hc true (!(g true)) false).append (.const []))

theorem fixedR (x : Bool) (ha : RN a) (hb : RN b) :
    Reusable (fun s => fixed (a s) (b s) x) :=
  (clauseR ha hb (hb.add (.const 1)) (!x) false false).append (.const [])

theorem zeroR (ha : RN a) : Reusable (fun s => zeroBlock (a s)) := by
  apply chainR (u := fun s => negLeaf (a s)) (v := fun s => zeroGate (a s))
    (f := fun s => fixed (a s+7+2*a s) (a s+1) true) ha
  · exact literalR _ (indexR.add (.const 1))
      ((ha.lift.add (.const 8)).add ((RN.const 2).mul indexR)) (ha.lift.add (.const 1))
  · have hi := (RN.const 2).mul ((ha.lift.sub (.const 1)).sub indexR)
    exact binaryR (· && ·) ((ha.lift.add (.const 8)).add hi)
      ((ha.lift.add (.const 9)).add hi) ((ha.lift.add (.const 7)).add hi)
  · exact fixedR true ((ha.add (.const 7)).add ((RN.const 2).mul ha)) (ha.add (.const 1))


open Layout Validate

theorem rearR (ha : RN a) : Reusable (fun s => rear (a s)) := by
  have r := ha.add (.const 4)
  have t := ((RN.const 3).mul ha).add (.const 8)
  exact ((binaryR (· && ·) (t.add (.const 1)) (t.add (.const 2)) t).append
    (binaryR (· || ·) (r.add (.const 1)) t r)).append (fixedR true r (ha.add (.const 1)))

theorem front_program : poly front := by
  have n := indexR
  have r := n.add (.const 4)
  have p := n.add (.const 1)
  have t := ((RN.const 3).mul n).add (.const 8)
  have h := (((literalR Bool.not (.const 0) (r.add (.const 2)) p).append (zeroR n)).append
    (binaryR (· && ·) (r.add (.const 2)) (r.add (.const 3)) (r.add (.const 1)))).append
    (literalR id (.const 0) (t.add (.const 1)) p)
  apply poly_congr (poly_append (poly_append meta_program (poly_comp vars_program seven_program))
    (poly_comp source_program h.toPoly))
  intro x
  have e : len (encodeThree (source x)) = (source x).vars := by
    change len (unary _ ++ _) = _
    simp [len]
  simp only [front,Function.comp_apply,e,zero_eq,List.append_assoc]

theorem iterR (q : Access.State) (ha : RN a) (hf : Reusable f) :
    Reusable (fun s => (Access.scan q)^[a s] (f s)) := by
  have eq (r : Access.State) (x : Code) :
      scanBits (Access.reader q) r x = Access.scan r x := by
    induction x generalizing r with
    | nil => rfl
    | cons b x ih => rw [scanBits,Access.scan_cons,ih]; rfl
  have h : Reusable (Access.scan q) := (Reusable.scan (Access.reader q)).congr (eq q)
  have ht := h.fold (L := .size) (by
    intro s i _
    change _ ≤ s.length
    have he (x : Code) (j : ℕ) : ((Access.scan q)^[j] x).length ≤ x.length := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => rw [Function.iterate_succ_apply']; exact (Access.size q _).trans ih
    exact (he _ _).trans ((Nat.le_add_left _ _).trans (split_bound s)))
  exact ((Reusable.time ha hf).comp ht).congr (fun _ => fold_timed _ _ _)

theorem rowR (hf : Reusable f) (ha : RN a) :
    Reusable (fun s => Access.row (f s) (a s)) :=
  iterR (.width 0) ha ((hf.comp .tailCode).comp .tailCode)

theorem entryR (hf : Reusable f) (ha : RN a) (hb : RN b) :
    Reusable (fun s => Access.entry (f s) (a s) (b s)) :=
  iterR (.number 1) hb ((rowR hf ha).comp .tailCode)

theorem chooseR {g h : Code → Code} (hf : Reusable f) (hg : Reusable g) (hh : Reusable h) :
    Reusable (fun s => if f s = [] then g s else h s) := by
  have piece (d : Bool) (u : Code → Code) (hu : Reusable u) :
      Reusable (fun s => if decide (0 < (f s).length) = d then u s else []) :=
    ((Reusable.time hf.length hu).comp (.scan (Validate.gate d))).congr
      (fun _ => gate_ok d _ _)
  apply ((piece false g hg).append (piece true h hh)).congr
  intro x
  cases f x <;> simp

def count (s : Code) := len (rest s)
def width (s : Code) (i : ℕ) := len (Access.row s i)
def sign (s : Code) (i j : ℕ) := clock (len (rest (Access.entry s i j)))
def remaining (s : Code) (i : ℕ) :=
  (scanBits marks () (runScan .indices (.width 0) (Access.row s i))).length
def addr (s : Code) (i : ℕ) :=
  3*len s+10+2*i+2*(remaining s 0 - remaining s i)

theorem sizeR (hf : Reusable f) : RN (fun s => len (f s)) := hf.comp .headCount
theorem countR (hf : Reusable f) : RN (fun s => count (f s)) := sizeR (hf.comp .tailCode)
theorem widthR (hf : Reusable f) (ha : RN a) : RN (fun s => width (f s) (a s)) :=
  sizeR (rowR hf ha)
theorem signR (hf : Reusable f) (ha : RN a) (hb : RN b) :
    Reusable (fun s => sign (f s) (a s) (b s)) :=
  ((entryR hf ha hb).comp .tailCode).comp .headCount

theorem addrR (hf : Reusable f) (ha : RN a) : RN (fun s => addr (f s) (a s)) := by
  have rem {k : Code → ℕ} (hk : RN k) : RN (fun s => remaining (f s) (k s)) :=
    (((rowR hf hk).comp (.scan (check .indices))).comp (.scan marks)).length
  exact ((((RN.const 3).mul (sizeR hf)).add (.const 10)).add ((RN.const 2).mul ha)).add
    ((RN.const 2).mul ((rem (.const 0)).sub (rem ha)))


def leaf (s : Code) (i j : ℕ) :=
  let emit := fun b : Bool => literal (len (Access.entry s i j)+1)
    (addr s i+1+2*j+1) (len s+1) (· == b)
  if sign s i j = [] then emit false else emit true

def rowOut (s : Code) (i : ℕ) :=
  let r := addr s i+1
  chain (width s i) (leaf s i)
    (fun j => binary (· || ·) (r+2*j+1) (r+2*j+2) (r+2*j))
    (fixed (r+2*width s i) (len s+1) false)

def bodyOut (s : Code) :=
  chain (count s) (rowOut s)
    (fun i => binary (· && ·) (addr s i+1) (addr s (i+1)) (addr s i))
    (fixed (addr s (count s)) (len s+1) true)

theorem leafR (hf : Reusable f) (ha : RN a) (hb : RN b) :
    Reusable (fun s => leaf (f s) (a s) (b s)) := by
  have h (p : Bool) := literalR (· == p) ((sizeR (entryR hf ha hb)).add (.const 1))
    ((((addrR hf ha).add (.const 1)).add ((RN.const 2).mul hb)).add (.const 1))
    ((sizeR hf).add (.const 1))
  exact chooseR (signR hf ha hb) (h false) (h true)

theorem rowOutR (hf : Reusable f) (ha : RN a) :
    Reusable (fun s => rowOut (f s) (a s)) := by
  have w := widthR hf ha
  have r := (addrR hf ha).add (.const 1)
  have t := r.lift.add ((RN.const 2).mul ((w.lift.sub (.const 1)).sub indexR))
  unfold rowOut
  dsimp only
  apply chainR w
  · exact leafR (Reusable.tailCode.comp hf) ha.lift indexR
  · exact binaryR (· || ·) (t.add (.const 1)) (t.add (.const 2)) t
  · exact fixedR false (r.add ((RN.const 2).mul w)) ((sizeR hf).add (.const 1))

theorem bodyR : Reusable bodyOut := by
  have m := countR .self
  have i := (m.lift.sub (.const 1)).sub indexR
  have r := addrR .tailCode i
  unfold bodyOut
  apply chainR m
  · exact rowOutR .tailCode indexR
  · exact binaryR (· && ·) (r.add (.const 1)) (addrR .tailCode (i.add (.const 1))) r
  · exact fixedR true (addrR .self m) (indexR.add (.const 1))

@[simp] theorem len_eq (F : Three) : len (encodeThree F) = F.vars := by
  change len (unary F.vars ++ _) = _
  simp [len]

@[simp] theorem count_eq (F : Three) : count (encodeThree F) = F.clauses.length := by
  change count (unary F.vars ++ (unary F.clauses.length ++ _)) = _
  simp [count,len,rest]

theorem width_eq (F : Three) {i : ℕ} (hi : i < F.clauses.length) :
    width (encodeThree F) i = F.clauses[i].length := by
  rw [width,Access.row_eq _ _ hi.le,List.drop_eq_getElem_cons hi,List.flatMap_cons]
  change len ((unary F.clauses[i].length ++ _) ++ _) = _
  simp [len]

theorem fields (F : Three) {i j : ℕ} (hi : i < F.clauses.length)
    (hj : j < F.clauses[i].length) :
    len (Access.entry (encodeThree F) i j) = F.clauses[i][j].1.val ∧
    (sign (encodeThree F) i j = [] ↔ F.clauses[i][j].2 = false) := by
  unfold sign
  rw [Access.entry_eq F ⟨i,hi⟩ j hj.le,List.drop_eq_getElem_cons hj,List.flatMap_cons]
  generalize F.clauses[i][j] = p
  obtain ⟨k,b⟩ := p
  change len (((unary k.val ++ [b]) ++ _) ++ _) = k.val ∧
    (clock (len (rest (((unary k.val ++ [b]) ++ _) ++ _))) = [] ↔ b = false)
  cases b <;> simp [len,rest,splitTime,clock]

theorem addr_eq (x : Code) {i : ℕ} (hi : i ≤ (source x).clauses.length) :
    addr (encodeThree (source x)) i = base x i := by
  have h (k : ℕ) (hk : k ≤ (source x).clauses.length) :
      remaining (encodeThree (source x)) k = total ((source x).clauses.drop k) := by
    change (suffix x k).length = _
    rw [suffix_eq x k hk]; simp [clock]
  have e : total (source x).clauses =
      total ((source x).clauses.take i) + total ((source x).clauses.drop i) := by
    unfold total
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  rw [addr,len_eq,h i hi,h 0 (Nat.zero_le _),List.drop_zero,base,min_eq_left hi,e,
    Nat.add_sub_cancel]

theorem chain_eq {n : ℕ} {u v u' v' : ℕ → Code} {m m' : Code}
    (hu : ∀ i < n, u i = u' i) (hv : ∀ i < n, v i = v' i) (hm : m = m') :
    chain n u v m = chain n u' v' m' := by
  unfold chain

  have h₁ : (List.range n).flatMap u = (List.range n).flatMap u' :=
    List.flatMap_congr (fun i hi => hu i (List.mem_range.mp hi))
  have h₂ : (List.range n).reverse.flatMap v = (List.range n).reverse.flatMap v' :=
    List.flatMap_congr (fun i hi => hv i (by simpa using hi))
  rw [h₁,h₂,hm]

theorem rowOut_eq (x : Code) {i : ℕ} (hi : i < (source x).clauses.length) :
    rowOut (encodeThree (source x)) i = rowBlock x i := by
  simp only [rowBlock,List.getElem?_eq_getElem hi,Option.getD_some,disj_eq,disjBlock,
    rowOut,addr_eq x hi.le,width_eq _ hi,len_eq]
  apply chain_eq
  · intro j hj
    obtain ⟨e,h⟩ := fields _ hi hj
    simp only [leaf,e,h,List.getElem?_eq_getElem hj,addr_eq x hi.le,len_eq]
    generalize (source x).clauses[i][j] = p
    obtain ⟨k,b⟩ := p
    cases b <;> rfl
  · intros; rfl
  · rfl

theorem body_eq (x : Code) : bodyOut (encodeThree (source x)) = mainBlock x := by
  simp only [bodyOut,mainBlock,count_eq,len_eq]
  apply chain_eq
  · exact fun _ h => rowOut_eq x h
  · intro i hi
    rw [addr_eq x hi.le,addr_eq x (Nat.succ_le_of_lt hi)]
    rfl
  · rw [addr_eq x le_rfl]


/-- Concatenate the outputs on the half-open interval [i,n). -/
def window (n i : ℕ) (g : ℕ → Code) :=
  (List.range (n-i)).flatMap (fun k => g (i+k))

theorem window_step {n i : ℕ} (h : i < n) (g : ℕ → Code) :
    window n i g = g i ++ window n (i+1) g := by
  have e : List.range (n-i) = 0 :: (List.range (n-(i+1))).map (fun j => j+1) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj hk
      cases j <;> simp
  unfold window
  rw [e,List.flatMap_cons,List.flatMap_map]
  rw [Nat.add_zero]
  apply congrArg (List.append (g i))
  apply List.flatMap_congr
  intro j _
  exact congrArg g (show i+(j+1) = i+1+j by omega)

theorem windowR {n i : Code → ℕ} {g : Code → ℕ → Code} (hn : RN n) (hi : RN i)
    (hg : Reusable (fun s => g (rest s) (i (rest s)+len s))) :
    Reusable (fun s => window (n s) (i s) (g s)) :=
  flat (e := fun s k => g s (i s+k)) (hn.sub hi) hg

def negMark (s : Code) (i j : ℕ) := if sign s i j = [] then [true] else []
def hits (s : Code) (i j : ℕ) := window (width s i) j (negMark s i)
def failsAt (s : Code) (i : ℕ) := if hits s i 0 = [] then [true] else []
def misses (s : Code) (i : ℕ) := window (count s) i (failsAt s)

def litBits (s : Code) (i j : ℕ) :=
  (if hits s i j = [] then [false] else [true]) ++
  (if sign s i j = [] then [true] else [false])
def rowBits (s : Code) (i : ℕ) :=
  (if misses s i = [] then [true] else [false]) ++
  window (width s i) 0 (litBits s i) ++ [false]
def values (s : Code) := window (count s) 0 (rowBits s) ++ [true]

theorem hitsR (hf : Reusable f) (ha : RN a) (hb : RN b) :
    Reusable (fun s => hits (f s) (a s) (b s)) := by
  unfold hits
  apply windowR (widthR hf ha) hb
  exact chooseR (signR (Reusable.tailCode.comp hf) ha.lift (hb.lift.add indexR))
    (.const [true]) (.const [])

theorem missesR (hf : Reusable f) (ha : RN a) :
    Reusable (fun s => misses (f s) (a s)) := by
  unfold misses
  apply windowR (countR hf) ha
  exact chooseR (hitsR (Reusable.tailCode.comp hf) (ha.lift.add indexR) (.const 0))
    (.const [true]) (.const [])

theorem litBitsR (hf : Reusable f) (ha : RN a) (hb : RN b) :
    Reusable (fun s => litBits (f s) (a s) (b s)) :=
  (chooseR (hitsR hf ha hb) (.const [false]) (.const [true])).append
    (chooseR (signR hf ha hb) (.const [true]) (.const [false]))

theorem rowBitsR (hf : Reusable f) (ha : RN a) :
    Reusable (fun s => rowBits (f s) (a s)) := by
  have h := windowR (g := fun s => litBits (f s) (a s)) (widthR hf ha) (.const 0)
    (litBitsR (Reusable.tailCode.comp hf) ha.lift ((RN.const 0).add indexR))
  exact ((chooseR (missesR hf ha) (.const [true]) (.const [false])).append h).append
    (.const [false])

theorem valuesR : Reusable values :=
  (windowR (g := rowBits) (countR .self) (.const 0)
    (rowBitsR .tailCode ((RN.const 0).add indexR))).append (.const [true])


def val0 {n : ℕ} (e : Expr (Fin n)) := eval (fun _ => false) (rename some e)
def bits0 {n : ℕ} (e : Expr (Fin n)) := traceBits (fun _ => false) (rename some e)

theorem disj_values (F : Three) {i : ℕ} (hi : i < F.clauses.length)
    (l : PositiveSAT.Clause F.vars) (j : ℕ)
    (hd : F.clauses[i].drop j = l) (hl : j+l.length = F.clauses[i].length) :
    (if hits (encodeThree F) i j = [] then false else true) = val0 (disj l) ∧
    window (width (encodeThree F) i) j (litBits (encodeThree F) i) ++ [false] =
      bits0 (disj l) := by
  induction l generalizing j with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hl
    simp [hits,window,width_eq F hi,hl,val0,bits0,disj,rename,eval,traceBits]
  | cons p l ih =>
    have hj : j < F.clauses[i].length := by simp at hl; omega
    rw [List.drop_eq_getElem_cons hj,List.cons.injEq] at hd
    obtain ⟨e,hd⟩ := hd
    obtain ⟨v,t⟩ := ih (j+1) hd (by simp at hl; omega)
    have hs := (fields F hi hj).2
    rw [e] at hs
    have hw : j < width (encodeThree F) i := by rw [width_eq _ hi]; exact hj
    have hh : hits (encodeThree F) i j =
        negMark (encodeThree F) i j ++ hits (encodeThree F) i (j+1) :=
      window_step hw _
    obtain ⟨k,b⟩ := p
    rw [window_step hw,List.append_assoc,t]
    change _ = ((false == b) || val0 (disj l)) ∧
      _ = (((false == b) || val0 (disj l)) :: ([false == b] ++ bits0 (disj l)))
    rw [← v]
    cases b <;> cases h : hits (encodeThree F) i (j+1) <;>
      simp [litBits,hh,negMark,hs,h]

theorem clause_values (F : Three) {i : ℕ} (hi : i < F.clauses.length) :
    (if hits (encodeThree F) i 0 = [] then false else true) =
      val0 (disj F.clauses[i]) ∧
    window (width (encodeThree F) i) 0 (litBits (encodeThree F) i) ++ [false] =
      bits0 (disj F.clauses[i]) :=
  disj_values F hi _ 0 (by simp) (by simp)

theorem cnf_values (F : Three) (cs : List (PositiveSAT.Clause F.vars)) (i : ℕ)
    (hd : F.clauses.drop i = cs) (hl : i+cs.length = F.clauses.length) :
    (if misses (encodeThree F) i = [] then true else false) = val0 (fromCNF cs) ∧
    window (count (encodeThree F)) i (rowBits (encodeThree F)) ++ [true] =
      bits0 (fromCNF cs) := by
  induction cs generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hl
    simp [misses,window,hl,val0,bits0,fromCNF,rename,eval,traceBits]
  | cons l cs ih =>
    have hi : i < F.clauses.length := by simp at hl; omega
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at hd
    obtain ⟨e,hd⟩ := hd
    subst l
    obtain ⟨v,t⟩ := ih (i+1) hd (by simp at hl; omega)
    obtain ⟨u,w⟩ := clause_values F hi
    have hc : i < count (encodeThree F) := by simpa using hi
    have hm : misses (encodeThree F) i =
        failsAt (encodeThree F) i ++ misses (encodeThree F) (i+1) :=
      window_step hc _
    rw [window_step hc,List.append_assoc,t,rowBits,List.append_assoc _ _ [false],w]
    change _ = (val0 (disj F.clauses[i]) && val0 (fromCNF cs)) ∧
      _ = ((val0 (disj F.clauses[i]) && val0 (fromCNF cs)) ::
        (bits0 (disj F.clauses[i]) ++ bits0 (fromCNF cs)))
    rw [← v,← u]
    cases h : hits (encodeThree F) i 0 <;> cases k : misses (encodeThree F) (i+1) <;>
      simp [hm,failsAt,h,k]

theorem values_eq (x : Code) : values (encodeThree (source x)) = residual x :=
  (cnf_values (source x) (source x).clauses 0 (by simp) (by simp)).2

end Loop

theorem selector_program : poly selector := by
  have main : poly Serialize.mainBlock :=
    poly_congr (poly_comp Validate.source_program Loop.bodyR.toPoly) Loop.body_eq
  have rear : poly (fun x => Serialize.rear (source x).vars) := by
    apply poly_congr (poly_comp Validate.source_program (Loop.rearR Loop.indexR).toPoly)
    intro x; simp
  exact poly_congr (poly_append (poly_append Loop.front_program main) rear)
    (fun x => (Serialize.assembled x).symm)

theorem residual_program : poly residual :=
  poly_congr (poly_comp Validate.source_program Loop.valuesR.toPoly) Loop.values_eq

theorem known_program : poly observed :=
  observed_of_output selector_program residual_program

end TemporalFiber.SelectorProgram
