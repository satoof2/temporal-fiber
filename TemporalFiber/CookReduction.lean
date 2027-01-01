module
public import TemporalFiber.CookSimulation
public import TemporalFiber.CookTableau
public import TemporalFiber.PositiveSAT
public import TemporalFiber.Hardness

@[expose] public section
namespace TemporalFiber.CookReduction
open ComplexityClasses CookThree PositiveSAT BitPrograms
open StandardClasses StandardMachine Computability Hardness
variable {n : ℕ}

def lits (c : ThreeSATClause n) : Clause n := [c.1,c.2.1,c.2.2]

def translate (F : ThreeSATInstance) : Three :=
  ⟨F.numVars,F.clauses.map lits,by
    intro c h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact le_rfl⟩

def impossible : Three := ⟨0,[[]],by simp [ThreeOK]⟩

theorem sat_iff (F : ThreeSATInstance) (v : Word F.numVars) :
    threeSat (translate F) v ↔ ∀ c ∈ F.clauses, c.Satisfies v := by
  have e (c : ThreeSATClause F.numVars) :
      (∃ l ∈ lits c, v l.1 = l.2) ↔ c.Satisfies v := by
    simp only [lits,List.mem_cons,List.not_mem_nil,or_false,ThreeSATClause.Satisfies]
    constructor
    · rintro ⟨l,rfl|rfl|rfl,h⟩ <;> tauto
    · rintro (h|h|h)
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr (Or.inl rfl),h⟩
      · exact ⟨_,Or.inr (Or.inr rfl),h⟩
  constructor
  · exact fun h c hc => (e c).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · intro h c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact (e a).mpr (h _ ha)

def assignments (F : ThreeSATInstance) :
    CookThree.Solutions F ≃ ThreeSol (encodeThree (translate F)) :=
  (Equiv.subtypeEquivRight (fun v => (sat_iff F v).symm)).trans (threeEquiv (translate F)).symm

theorem unsat : IsEmpty (ThreeSol (encodeThree impossible)) := by
  refine ⟨fun y => ?_⟩
  have h := ((threeEquiv impossible) y).property
  obtain ⟨l,hl,_⟩ := h [] (List.mem_cons_self ..)
  exact List.not_mem_nil hl

def hasNat (s : Code) := decide ((splitTime s).1 < s.length)
theorem hasNat_iff (s : Code) :
    hasNat s = true ↔ s = unary (splitTime s).1 ++ (splitTime s).2 := by
  induction s with
  | nil => simp [hasNat,splitTime,unary]
  | cons b s ih =>
    cases b
    · simp [hasNat,splitTime,unary]
    · simpa [hasNat,splitTime,unary,List.replicate_succ] using ih

theorem split_unary (k : ℕ) (s : Code) : splitTime (unary k ++ s) = (k,s) := by
  simpa [timed,clock,unary] using split_timed k s

def rest (s : Code) := (splitTime s).2
def rawLit (l : Lit n) := encodeUnaryNat l.1.val ++ encodeUnaryNat (cond l.2 1 0)
def afterLit (s : Code) := rest (rest s)
def after (s : Code) := afterLit (afterLit (afterLit s))
def litOK (n : ℕ) (s : Code) :=
  hasNat s && decide ((splitTime s).1 < n) && hasNat (rest s) &&
    decide ((splitTime (rest s)).1 < 2)
def clauseOK (n : ℕ) (s : Code) :=
  litOK n s && litOK n (afterLit s) && litOK n (afterLit (afterLit s))

def emitLit (s : Code) := unary (splitTime s).1 ++ [decide ((splitTime (rest s)).1 = 1)]
def emitClause (s : Code) := unary 3 ++ (emitLit s ++
  (emitLit (afterLit s) ++ emitLit (afterLit (afterLit s))))

theorem lit_spec (n : ℕ) (s : Code) :
    litOK n s = true ↔ ∃ l : Lit n, ∃ r, s = rawLit l ++ r := by
  simp only [litOK,Bool.and_eq_true,decide_eq_true_eq,hasNat_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    refine ⟨(⟨_,b⟩,decide ((splitTime (rest s)).1 = 1)),rest (rest s),?_⟩
    have e : cond (decide ((splitTime (rest s)).1 = 1)) 1 0 = (splitTime (rest s)).1 := by
      generalize (splitTime (rest s)).1 = k at *
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> rfl
    rw [rawLit,List.append_assoc]
    simp only [e]
    exact a.trans (congrArg (unary (splitTime s).1 ++ ·) c)
  · rintro ⟨⟨i,b⟩,r,rfl⟩
    cases b <;> simp [rawLit,List.append_assoc,show encodeUnaryNat = unary from rfl,rest,
      split_unary,i.isLt]

theorem lit_move (l : Lit n) (r : Code) :
    afterLit (rawLit l ++ r) = r ∧ emitLit (rawLit l ++ r) = unary l.1.val ++ [l.2] := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [afterLit,emitLit,rest,rawLit,show encodeUnaryNat = unary from rfl,
    List.append_assoc,split_unary]

theorem triple (c : ThreeSATClause n) :
    clauseCode c = rawLit c.1 ++ (rawLit c.2.1 ++ rawLit c.2.2) := by
  simp [clauseCode,rawLit,List.append_assoc]

theorem clause_spec (n : ℕ) (s : Code) :
    clauseOK n s = true ↔ ∃ c : ThreeSATClause n, ∃ r, s = clauseCode c ++ r := by
  simp only [clauseOK,Bool.and_eq_true,lit_spec]
  constructor
  · rintro ⟨⟨⟨a,t,rfl⟩,hb⟩,hc⟩
    rw [(lit_move a t).1] at hb hc
    obtain ⟨b,u,rfl⟩ := hb
    rw [(lit_move b u).1] at hc
    obtain ⟨c,v,rfl⟩ := hc
    exact ⟨(a,b,c),v,by simp [triple,List.append_assoc]⟩
  · rintro ⟨⟨a,b,c⟩,r,rfl⟩
    rw [triple,List.append_assoc,List.append_assoc]
    simp only [(lit_move _ _).1]
    exact ⟨⟨⟨a,_,rfl⟩,⟨b,_,rfl⟩⟩,⟨c,_,rfl⟩⟩

theorem move (c : ThreeSATClause n) (r : Code) :
    after (clauseCode c ++ r) = r ∧
    emitClause (clauseCode c ++ r) = (clause n).put (lits c) := by
  rw [triple,List.append_assoc,List.append_assoc]
  simp only [after,emitClause,(lit_move _ _).1,(lit_move _ _).2]
  simp [clause,Codec.list,Codec.prod,index,bit,lits,List.append_assoc]

def countAux (k : ℕ) (s : Code) :=
  ((List.range k).filter fun j => decide (0 < (after^[j] s).length)).length
def countClauses (s : Code) := countAux s.length s

theorem count_aux (cs : List (ThreeSATClause n)) (k : ℕ) (h : cs.length ≤ k) :
    countAux k (cs.flatMap clauseCode) = cs.length := by
  induction cs generalizing k with
  | nil =>
    have e (j : ℕ) : after^[j] [] = [] := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply]; exact ih
    simp [countAux,e]
  | cons c cs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have nz : 0 < (clauseCode c ++ cs.flatMap clauseCode).length := by
        simp [clauseCode,encodeUnaryNat]
      rw [countAux,List.range_succ_eq_map,List.flatMap_cons,List.filter_cons_of_pos
        (by simpa using nz),List.filter_map]
      simp only [Function.comp_def,Function.iterate_succ_apply,(move _ _).1,List.length_cons,List.length_map]
      exact congrArg Nat.succ (ih k (Nat.le_of_succ_le_succ h))

def valid (s : Code) :=
  let a := rest s
  let m := countClauses a
  hasNat s && (List.range m).all (fun i => clauseOK (splitTime s).1 (after^[i] a)) &&
    decide ((after^[m] a).length = 0)

def body (m : ℕ) (a : Code) :=
  (List.range m).flatMap fun i => emitClause (after^[i] a)

def convertCode (s : Code) :=
  let a := rest s
  let m := countClauses a
  if valid s then unary (splitTime s).1 ++ (unary m ++ body m a)
  else encodeThree impossible

theorem scan (n k : ℕ) (a : Code) :
    ((List.range k).all (fun i => clauseOK n (after^[i] a)) = true ∧ after^[k] a = []) ↔
      ∃ cs : List (ThreeSATClause n), cs.length = k ∧ a = cs.flatMap clauseCode := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map,List.all_cons,Bool.and_eq_true,List.all_map]
    simp only [Function.comp_def,Function.iterate_zero_apply,Function.iterate_succ_apply,
      and_assoc,ih,clause_spec]
    constructor
    · rintro ⟨⟨c,r,rfl⟩,cs,e,t⟩
      rw [(move _ _).1] at t
      exact ⟨c::cs,by simp [e],by simp [t]⟩
    · rintro ⟨_|⟨c,cs⟩,e,rfl⟩
      · simp at e
      rw [List.flatMap_cons,(move _ _).1]
      exact ⟨⟨c,_,rfl⟩,cs,Nat.succ.inj e,rfl⟩

theorem count_ok (cs : List (ThreeSATClause n)) :
    countClauses (cs.flatMap clauseCode) = cs.length :=
  count_aux cs _ (by have := clause_length cs; omega)

theorem valid_iff (s : Code) : valid s = true ↔ ∃ F, encodeThreeSAT F = s := by
  simp only [valid,Bool.and_eq_true,List.length_eq_zero_iff,decide_eq_true_eq,and_assoc,scan,hasNat_iff]
  constructor
  · rintro ⟨h,l,_,hl⟩
    exact ⟨⟨_,l⟩,by rw [CookThree.encodeThreeSAT_def,← hl]; exact h.symm⟩
  · rintro ⟨F,rfl⟩
    rw [CookThree.encodeThreeSAT_def]
    unfold rest
    rw [show splitTime (encodeUnaryNat F.numVars ++ F.clauses.flatMap clauseCode) =
      (F.numVars,F.clauses.flatMap clauseCode) from split_unary _ _]
    exact ⟨rfl,F.clauses,(count_ok _).symm,rfl⟩

theorem body_ok (cs : List (ThreeSATClause n)) :
    body cs.length (cs.flatMap clauseCode) = (cs.map lits).flatMap (clause n).put := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [body,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.map_cons,List.flatMap_cons]
    simp only [Function.iterate_zero_apply,Function.iterate_succ_apply,
      (move _ _).1,(move _ _).2]
    exact congrArg (_ ++ ·) ih

theorem converted (F : ThreeSATInstance) :
    convertCode (encodeThreeSAT F) = encodeThree (translate F) := by
  have h := (valid_iff _).mpr ⟨F,rfl⟩
  simp only [convertCode,h,ite_true]
  rw [CookThree.encodeThreeSAT_def]
  simp only [show encodeUnaryNat = unary from rfl,rest,split_unary,count_ok,body_ok]
  change _ = unary F.numVars ++ (unary (F.clauses.map lits).length ++ _)
  rw [List.length_map]
  rfl

theorem all_counts (s : Code) : Nat.card (RawSol s) = Nat.card (ThreeSol (convertCode s)) := by
  by_cases h : ∃ F, encodeThreeSAT F = s
  · obtain ⟨F,rfl⟩ := h
    rw [converted,rawSol_card]
    exact Nat.card_congr (assignments F)
  have e : convertCode s = encodeThree impossible := by simp [convertCode,valid_iff,h]
  rw [e]
  let _ := invalid_empty s (not_exists.mp h)
  let _ := unsat
  simp

namespace Cost
abbrev bits := (id : Code → Code)
variable {A Γ : Type} {e : A → List Γ} [Fintype Γ]
abbrev Num (e : A → List Γ) (f : A → ℕ) := ComputableInPolyTime e unaryUnit f
abbrev Bin (e : A → List Γ) (f : A → Code) := ComputableInPolyTime e bits f
abbrev Flag (e : A → List Γ) (f : A → Bool) := ComputableInPolyTime e encodeBool f
abbrev ext (e : A → List Γ) := encodeProdList e unaryUnit
variable {f g : A → Code} {i j : A → ℕ}

theorem cn (n : ℕ) : Num e (fun _ => n) := computableInPolyTime_const e _ _
theorem cc (w : Code) : Bin e (fun _ => w) := computableInPolyTime_const e _ _
theorem idx : Num (ext e) Prod.snd := computableInPolyTime_snd e unaryUnit
theorem up {B Δ : Type} {b : B → List Δ} {h : A → B} (p : ComputableInPolyTime e b h) :
    ComputableInPolyTime (ext e) b (fun z => h z.1) := (computableInPolyTime_fst e unaryUnit).comp p

omit [Fintype Γ] in
theorem len (p : Bin e f) : Num e (fun x => (f x).length) := p.comp (computableInPolyTime_length bits)
omit [Fintype Γ] in
theorem plus (p : Num e i) (q : Num e j) : Num e (fun x => i x + j x) :=
  (p.prodMk q).comp computableInPolyTime_add_unary
omit [Fintype Γ] in
theorem less (p : Num e i) (q : Num e j) : Flag e (fun x => decide (i x < j x)) :=
  (p.prodMk q).comp computableInPolyTime_lt_unary
omit [Fintype Γ] in
theorem equal (p : Num e i) (q : Num e j) : Flag e (fun x => decide (i x = j x)) :=
  (p.prodMk q).comp computableInPolyTime_eq_unary
omit [Fintype Γ] in
theorem app (p : Bin e f) (q : Bin e g) : Bin e (fun x => f x ++ g x) :=
  (p.prodMk q).comp computableInPolyTime_list_append
omit [Fintype Γ] in
theorem get (p : Bin e f) (q : Num e i) : Flag e (fun x => (f x).getD (i x) false) :=
  (p.prodMk q).comp computableInPolyTime_list_getD

theorem unaryP (p : Num e i) : Bin e (fun x => unary (i x)) :=
  app ((p.prodMk (computableInPolyTime_const e encodeBool true)).comp
    computableInPolyTime_list_replicate) (cc [false])

def starts (s : Code) (k : ℕ) := (List.range (k+1)).all fun i => s.getD i false
theorem starts_cons (b : Bool) (s : Code) (k : ℕ) :
    starts (b::s) (k+1) = (b && starts s k) := by
  unfold starts
  rw [List.range_succ_eq_map,List.all_cons,List.all_map]
  simp [List.getD,Function.comp_def]

theorem lead_count (s : Code) :
    ((List.range s.length).filter (starts s)).length = (splitTime s).1 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    have e : starts (b::s) 0 = b := by simp [starts,List.getD]
    cases b <;> simp [Function.comp_def,e,starts_cons,ih,splitTime]

theorem lead (p : Bin e f) : Num e (fun x => (splitTime (f x)).1) :=
  ((len p).count_lt ((plus idx (cn 1)).forall_lt (get (up (up p)) idx))).of_eq
    (fun x => lead_count (f x))

theorem drop (p : Bin e f) (q : Num e i) : Bin e (fun x => (f x).drop (i x)) := by
  have h := ((len p).prodMk q).comp computableInPolyTime_sub_unary
  refine (h.build_bool_list (get (up p) (plus (up q) idx))).of_eq fun x => ?_
  apply List.ext_getElem
  · simp
  intro j _ hj
  rw [List.length_drop] at hj
  have a : i x + j < (f x).length := by omega
  simp [List.getD,a]

theorem tailP (p : Bin e f) : Bin e (fun x => rest (f x)) := by
  apply (drop p (plus (lead p) (cn 1))).of_eq
  intro x
  unfold rest
  induction f x with
  | nil => rfl
  | cons b s ih => cases b <;> simp [splitTime,ih]

theorem afterP (p : Bin e f) : Bin e (fun x => after (f x)) :=
  tailP (tailP (tailP (tailP (tailP (tailP p)))))

theorem after_le (s : Code) : (after s).length ≤ s.length := by
  have b (x : Code) : (rest x).length ≤ x.length :=
    (Nat.le_add_left _ _).trans (split_bound x)
  exact (b _).trans ((b _).trans ((b _).trans ((b _).trans ((b _).trans (b s)))))

theorem iter (p : Bin e f) (q : Num e i) :
    Bin e (fun x => after^[i x] (f x)) := by
  let step := fun z : (A × ℕ) × Code => after z.2
  have st : Bin (encodeProdList (ext e) bits) step :=
    afterP (computableInPolyTime_snd (ext e) bits)
  have eq (x) (k) : iterUnary step f x k = after^[k] (f x) := by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih => rw [iterUnary_succ,ih,Function.iterate_succ_apply']
  obtain ⟨l,hl⟩ := p.exists_output_length_poly
  have b (x) (k) : (iterUnary step f x k).length ≤ l.eval (e x).length := by
    induction k with
    | zero => rw [iterUnary_zero]; exact hl x
    | succ k ih => rw [iterUnary_succ]; exact (after_le _).trans ih
  exact (q.iterate_unary p st l (fun x k _ => b x k)).of_eq fun x => eq x _

theorem countP (p : Bin e f) : Num e (fun x => countClauses (f x)) :=
  (len p).count_lt (less (cn 0) (len (iter (up p) idx)))

theorem hasP (p : Bin e f) : Flag e (fun x => hasNat (f x)) := less (lead p) (len p)
theorem litP (q : Num e i) (p : Bin e f) : Flag e (fun x => litOK (i x) (f x)) :=
  (((hasP p).and (less (lead p) q)).and (hasP (tailP p))).and (less (lead (tailP p)) (cn 2))

theorem clauseP (q : Num e i) (p : Bin e f) : Flag e (fun x => clauseOK (i x) (f x)) :=
  ((litP q p).and (litP q (tailP (tailP p)))).and
    (litP q (tailP (tailP (tailP (tailP p)))))

theorem emitP (p : Bin e f) : Bin e (fun x => emitLit (f x)) :=
  app (unaryP (lead p)) ((equal (lead (tailP p)) (cn 1)).comp computableInPolyTime_list_encodeBool_to_list)

theorem emitClauseP (p : Bin e f) : Bin e (fun x => emitClause (f x)) :=
  app (cc (unary 3)) (app (emitP p) (app (emitP (tailP (tailP p)))
    (emitP (tailP (tailP (tailP (tailP p)))))))

theorem poly : Bin bits convertCode := by
  have p := computableInPolyTime_id bits
  have t := tailP p
  have m := countP t
  have rows := iter (up t) idx
  have v : Flag bits valid := ((hasP p).and
    (m.forall_lt (clauseP (up (lead p)) rows))).and (equal (len (iter t m)) (cn 0))
  exact v.ite (app (unaryP (lead p)) (app (unaryP m)
    (m.build_flatMap_bool (emitClauseP rows)))) (cc (encodeThree impossible))

end Cost

theorem convert_program : ∃ t l : Poly, standard.map convertCode t ∧
    ∀ s, (convertCode s).length ≤ l.eval s.length :=
  CookSimulation.standard_map Cost.poly

theorem cookLevin : Hardness.CookLevin standard ThreeSol := by
  intro F hF
  obtain ⟨red,hred,card⟩ := polyTimeParsimonious_of_inSharpP_threeSAT
    (CookSimulation.standard_inSharpP hF)
  have raw : ComputableInPolyTime id id (fun x => encodeThreeSAT (red x)) :=
    hred.comp ((computableInPolyTime_id Cost.bits).reencode (fun _ => rfl) :
      ComputableInPolyTime encodeThreeSAT Cost.bits encodeThreeSAT)
  obtain ⟨t,l,ht,hl⟩ := CookSimulation.standard_map raw
  obtain ⟨u,k,hu,hk⟩ := convert_program
  refine ⟨⟨fun x => convertCode (encodeThreeSAT (red x)),k.comp l,seqCost t u l,
    fun x => ?_,standard.seq ht hu hl,fun x => ?_⟩⟩
  · exact (hk _).trans (Poly.mono k (hl x))
  · rw [converted]
    exact (card x).trans (Nat.card_congr (assignments (red x)))

open PanelVerifier StrongMatching

theorem theorem_six_of_build {read : PanelVerifier.Parser} {g : Spec ThreeSol}
    (b : Build standard read g) (parse unit : Poly)
    (impl : standard.verify (verify read) (time parse unit)) :
    NPComplete standard (support (count read)) ∧ ParsimoniousComplete standard (count read) :=
  theorem_six b cookLevin parse unit impl

end TemporalFiber.CookReduction
