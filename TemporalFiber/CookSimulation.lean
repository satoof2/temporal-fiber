module
public import TemporalFiber.StandardClasses
public import TemporalFiber.CookMachine

@[expose] public section
namespace TemporalFiber.CookSimulation
open ComplexityClasses StandardMachine BitPrograms Computability Turing
noncomputable section
namespace FromStacks
open scoped Classical

variable (M : FinTM2)
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
abbrev St := TM2.Stmt M.Γ M.Λ M.σ
abbrev Stacks := ∀ k, List (M.Γ k)
def nodes := Finset.univ.biUnion fun l => TM2.stmts₁ (M.m l)
abbrev Node := ↥(nodes M)
theorem root (l) : M.m l ∈ nodes M :=
  Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,TM2.stmts₁_self⟩

theorem sub {q r : St M} (hq : q ∈ nodes M) (hr : r ∈ TM2.stmts₁ q) : r ∈ nodes M := by
  obtain ⟨l,h,e⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨l,h,TM2.stmts₁_trans e hr⟩

def node (q : St M) : Node M :=
  if h : q ∈ nodes M then ⟨q,h⟩ else ⟨_,root M M.main⟩
theorem val_node {q : St M} (h : q ∈ nodes M) : (node M q).val = q := by simp [node,h]

abbrev Track := Option (Node M × M.σ × M.σ)
abbrev Work := Option (M.K × Track M)
abbrev View := Option (Work M) → Symbol

def obs (k : M.K) (s : St M) (v : M.σ) (a : M.Γ k) : M.σ :=
  match s with
  | .peek j f _ | .pop j f _ => if h : k = j then f v (some (h ▸ a)) else v
  | _ => v

variable (out : M.Γ M.k₁ ≃ Bool)
def bit (k : M.K) (i : Track M) (a : M.Γ k) : Bool :=
  match i with
  | none => if h : k = M.k₁ then out (h ▸ a) else false
  | some (s,v,w) => decide (obs M k s.val v a = w)

def store (a b : Code) (s : Stacks M) : Store (Work M)
  | none => a
  | some none => b
  | some (some (k,i)) => (s k).map (bit M out k i)

def bits (k : M.K) (x : Option (M.Γ k)) (i : Track M) := x.map (bit M out k i)
def decode (k : M.K) (z : View M) : Option (M.Γ k) :=
  Function.invFun (bits M out k) (fun i => z (some (some (k,i))))

theorem decode_spec (k : M.K) (a b : Code) (s : Stacks M) :
    bits M out k (decode M out k (tops (store M out a b s))) =
    bits M out k (s k).head? := by
  have e : (fun i => tops (store M out a b s) (some (some (k,i)))) =
      bits M out k (s k).head? := by funext i; simp [tops,store,bits]
  unfold decode
  rw [e]; exact Function.apply_invFun_apply

theorem observe (k : M.K) (q : St M) (hq : q ∈ nodes M) (v : M.σ)
    (f : M.σ → Option (M.Γ k) → M.σ)
    (hf : ∀ a, obs M k q v a = f v (some a)) (s : Stacks M) :
    f v (decode M out k (tops (store M out [] [] s))) = f v (s k).head? := by
  have e := decode_spec M out k [] [] s
  generalize decode M out k _ = x at *
  generalize (s k).head? = y at *
  cases x <;> cases y
  · rfl
  · exact (by simpa [bits] using congrFun e none : False).elim
  · exact (by simpa [bits] using congrFun e none : False).elim
  case some.some x y =>
    have t := congrFun e (some (⟨q,hq⟩,v,f v (some y)))
    simpa [bits,bit,hf] using t

def op (k : M.K) (f : Track M → Action) : Ops (Work M)
  | some (some (j,i)) => if j = k then f i else none
  | _ => none

theorem change_op (k : M.K) (s : Stacks M) (a b : Code) (x : List (M.Γ k))
    (f : Track M → Action) (h : ∀ i, applyOp ((s k).map (bit M out k i)) (f i) =
      x.map (bit M out k i)) :
    change (store M out a b s) (op M k f) =
      store M out a b (Function.update s k x) := by
  funext j
  rcases j with _|(_|⟨j,i⟩)
  · rfl
  · rfl
  by_cases e : j = k
  · subst j; simpa [change,store,op] using h i
  · simp [change,store,op,e,applyOp]

inductive Phase (M : FinTM2) where
  | reverse | feed | run (q : Node M) (v : M.σ) | drain | emit | done
  deriving Fintype

def idleOps : Ops (Work M) := fun _ => none
def inst (s : St M) (v : M.σ) (z : View M) : Phase M × Ops (Work M) :=
  match s with
  | .push k f q => (.run (node M q) v,op M k fun i => put (bit M out k i (f v)))
  | .peek k f q => (.run (node M q) (f v (decode M out k z)),idleOps M)
  | .pop k f q => (.run (node M q) (f v (decode M out k z)),op M k fun _ => pop)
  | .load f q => (.run (node M q) (f v),idleOps M)
  | .branch f q r => (.run (node M (cond (f v) q r)) v,idleOps M)
  | .goto f => (.run (node M (M.m (f v))) v,idleOps M)
  | .halt => (.drain,idleOps M)

variable (inp : M.Γ M.k₀ ≃ Bool)
def ctrl (inp : M.Γ M.k₀ ≃ Bool) : Controller (Phase M) (Work M) where
  init := .reverse
  next q z := match q with
  | .reverse => some (match z none with
    | none => (.feed,idleOps M)
    | some b => (.reverse,fun | none => pop | some none => put b | _ => none))
  | .feed => some (match z (some none) with
    | none => (.run (node M (M.m M.main)) M.initialState,idleOps M)
    | some b => (.feed,fun | some none => pop
                           | j => op M M.k₀ (fun i => put (bit M out M.k₀ i (inp.symm b))) j))
  | .run s v => some (inst M out s.val v z)
  | .drain => some (match z (some (some (M.k₁,none))) with
    | none => (.emit,idleOps M)
    | some b => (.drain,fun | some none => put b
                            | j => op M M.k₁ (fun _ => pop) j))
  | .emit => some (match z (some none) with
    | none => (.done,idleOps M)
    | some b => (.emit,fun | none => put b | some none => pop | _ => none))
  | .done => none

def depth : St M → ℕ
  | .push _ _ q | .pop _ _ q | .peek _ _ q | .load _ q => depth q + 1
  | .branch _ q r => max (depth q) (depth r) + 1
  | _ => 1

abbrev Config := TM2.Cfg M.Γ M.Λ M.σ
def state (c : Config M) : Phase M :=
  match c.l with
  | none => .drain
  | some l => .run (node M (M.m l)) c.var

theorem idle_change (s : Store (Work M)) : change s (idleOps M) = s := rfl

theorem run_inst (q : St M) (hq : q ∈ nodes M) (v : M.σ) (s : Stacks M) :
    ∃ n ≤ depth M q, Exec (ctrl M out inp) (.run (node M q) v) (store M out [] [] s) n
      (state M (TM2.stepAux q v s)) (store M out [] [] (TM2.stepAux q v s).stk) := by
  induction q generalizing v s with
  | goto f | halt =>
    refine ⟨1,le_rfl,.step (a := idleOps M) (q' := state M (TM2.stepAux _ v s)) ?_ (.refl _ _)⟩
    simp [ctrl,val_node M hq,state,inst]
  | push k f q ih =>
    have h := sub M hq (r := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,b,t⟩ := ih h v (Function.update s k (f v :: s k))
    let a := fun i => put (bit M out k i (f v))
    refine ⟨n+1,Nat.succ_le_succ b,.step (a := op M k a) (q' := .run (node M q) v) ?_ ?_⟩
    · simp [ctrl,val_node M hq,inst,a]
    · rw [change_op M out k s [] [] (f v :: s k) a (fun _ => rfl)]
      exact t
  | load f q ih =>
    have h := sub M hq (r := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,b,t⟩ := ih h (f v) s
    exact ⟨n+1,Nat.succ_le_succ b,.step (a := idleOps M)
      (by simp [ctrl,val_node M hq,inst]) t⟩
  | peek k f q ih =>
    have h := sub M hq (r := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,b,t⟩ := ih h (f v (s k).head?) s
    exact ⟨n+1,Nat.succ_le_succ b,.step (a := idleOps M)
      (by simp [ctrl,val_node M hq,inst,observe M out k _ hq v f (by simp [obs]) s]) t⟩
  | pop k f q ih =>
    have h := sub M hq (r := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,b,t⟩ := ih h (f v (s k).head?) (Function.update s k (s k).tail)
    refine ⟨n+1,Nat.succ_le_succ b,.step (a := op M k fun _ => pop)
      (q' := .run (node M q) (f v (s k).head?)) ?_ ?_⟩
    · simp [ctrl,val_node M hq,inst,observe M out k _ hq v f (by simp [obs]) s]
    · rw [change_op M out k s [] [] (s k).tail (fun _ => pop) (by
        intro i; cases s k <;> rfl)]
      exact t
  | branch f q r iq ir =>
    cases e : f v
    · have h := sub M hq (r := r) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
      obtain ⟨n,b,t⟩ := ir h v s
      simp only [TM2.stepAux,e,Bool.cond_false]
      exact ⟨n+1,Nat.succ_le_succ (b.trans (le_max_right _ _)),.step (a := idleOps M)
        (by simp [ctrl,val_node M hq,inst,e]) t⟩
    · have h := sub M hq (r := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
      obtain ⟨n,b,t⟩ := iq h v s
      simp only [TM2.stepAux,e,Bool.cond_true]
      exact ⟨n+1,Nat.succ_le_succ (b.trans (le_max_left _ _)),.step (a := idleOps M)
        (by simp [ctrl,val_node M hq,inst,e]) t⟩

def bound := Finset.univ.sup fun l => depth M (M.m l)

theorem simulate (n : ℕ) (c d : Config M)
    (h : (flip bind M.step)^[n] (some c) = some d) :
    ∃ k ≤ n * bound M, Exec (ctrl M out inp) (state M c) (store M out [] [] c.stk) k
      (state M d) (store M out [] [] d.stk) := by
  induction n generalizing c with
  | zero =>
    change some c = some d at h
    cases Option.some.inj h
    exact ⟨0,Nat.zero_le _,.refl _ _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_|l,v,s⟩
    · have z (j : ℕ) : (flip bind M.step)^[j] none = none := by
        induction j with
        | zero => rfl
        | succ j hj => rw [Function.iterate_succ_apply]; exact hj
      have e : (none : Option M.Cfg) = some d := (z n).symm.trans h
      contradiction
    obtain ⟨i,hi,t⟩ := run_inst M out inp _ (root M l) v s
    obtain ⟨j,hj,u⟩ := ih (TM2.stepAux (M.m l) v s) h
    have b : depth M (M.m l) ≤ bound M := Finset.le_sup (f := fun l => depth M (M.m l)) (Finset.mem_univ l)
    exact ⟨i+j,by rw [Nat.succ_mul]; omega,t.append u⟩

def single (k : M.K) (x : List (M.Γ k)) : Stacks M :=
  Function.update (fun _ => []) k x

theorem reverse (x y : Code) :
    Exec (ctrl M out inp) .reverse (store M out x y (fun _ => [])) (x.length+1)
      .feed (store M out [] (x.reverse ++ y) (fun _ => [])) := by
  induction x generalizing y with
  | nil => exact .step (a := idleOps M) rfl (.refl _ _)
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .step (q' := .reverse) (a := fun | none => pop | some none => put b | _ => none) rfl ?_
    convert ih (b::y) using 1
    funext i; rcases i with _|(_|⟨_,_⟩) <;> rfl

theorem feed (x y : Code) :
    Exec (ctrl M out inp) .feed (store M out [] x (single M M.k₀ (y.map inp.symm))) (x.length+1)
      (.run (node M (M.m M.main)) M.initialState)
      (store M out [] [] (single M M.k₀ ((x.reverse ++ y).map inp.symm))) := by
  induction x generalizing y with
  | nil => exact .step (a := idleOps M) rfl (.refl _ _)
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .step (q' := .feed) (a := fun | some none => pop | j => op M M.k₀ (fun i => put (bit M out M.k₀ i (inp.symm b))) j) rfl ?_
    convert ih (b::y) using 1
    funext i
    rcases i with _|(_|⟨k,i⟩)
    · rfl
    · rfl
    by_cases e : k = M.k₀
    · subst k; simp [change,store,single,op,put,applyOp]
    · simp [change,store,single,op,e,applyOp]

theorem drain (x y : Code) :
    Exec (ctrl M out inp) .drain (store M out [] y (single M M.k₁ (x.map out.symm))) (x.length+1)
      .emit (store M out [] (x.reverse ++ y) (single M M.k₁ [])) := by
  induction x generalizing y with
  | nil =>
    refine .step (a := idleOps M) (q' := .emit) ?_ (.refl _ _)
    simp [ctrl,tops,store,single]
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .step (q' := .drain) (a := fun | some none => put b | j => op M M.k₁ (fun _ => pop) j) ?_ ?_
    · simp [ctrl,tops,store,single,bit]; rfl
    convert ih (b::y) using 1
    funext i
    rcases i with _|(_|⟨k,i⟩)
    · rfl
    · rfl
    by_cases e : k = M.k₁
    · subst k; simp [change,store,single,op,pop,applyOp]
    · simp [change,store,single,op,e,applyOp]

theorem emit (x y : Code) (s : Stacks M) :
    Exec (ctrl M out inp) .emit (store M out y x s) (x.length+1)
      .done (store M out (x.reverse ++ y) [] s) := by
  induction x generalizing y with
  | nil => exact .step (a := idleOps M) rfl (.refl _ _)
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .step (q' := .emit) (a := fun | none => put b | some none => pop | _ => none) rfl ?_
    convert ih (b::y) using 1
    funext i; rcases i with _|(_|⟨_,_⟩) <;> rfl

theorem accepts (x y : Code) {n : ℕ}
    (h : TM2OutputsInTime M (x.map inp.symm) (some (y.map out.symm)) n) :
    ∃ k, Accepts (ctrl M out inp) x y k ∧ k ≤ 2*x.length + n * bound M + 2*y.length + 4 := by
  let c : Config M := ⟨some M.main,M.initialState,single M M.k₀ (x.map inp.symm)⟩
  let d : Config M := ⟨none,M.initialState,single M M.k₁ (y.map out.symm)⟩
  have init : initList M (x.map inp.symm) = c := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    by_cases e : k = M.k₀
    · subst k; simp [single]
    · simp [single,e]
  have halt : haltList M (y.map out.symm) = d := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    by_cases e : k = M.k₁
    · subst k; simp [single]
    · simp [single,e]
  obtain ⟨i,hi,r⟩ := simulate M out inp h.steps c d (by rw [← init,← halt]; exact h.evals_in_steps)
  have a := reverse M out inp x []
  have b := feed M out inp x.reverse []
  have u := drain M out inp y []
  have v := emit M out inp y.reverse [] (single M M.k₁ [])
  have empty : single M M.k₀ [] = fun _ => [] := by
    funext k
    by_cases e : k = M.k₀
    · subst k; simp [single]
    · simp [single,e]
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.map_nil,empty] at a b u v
  have l : store M out x [] (fun _ => []) = load (Work M) x := by
    funext j; rcases j with _|(_|⟨_,_⟩) <;> rfl
  rw [l] at a
  refine ⟨_,⟨_,_,((((a.append b).append r).append u).append v),rfl,rfl⟩,?_⟩
  have := Nat.mul_le_mul_right (bound M) h.steps_le_m
  omega

end FromStacks

theorem standard_map {f : Code → Code} (h : ComputableInPolyTime id id f) :
    ∃ t l : Poly, StandardClasses.standard.map f t ∧ ∀ x, (f x).length ≤ l.eval x.length := by
  obtain ⟨_,l,_,hl⟩ := CookMachine.map_of_polyTime h
  obtain ⟨a⟩ := computableInPolyTime_iff.mp h
  obtain ⟨t,ht⟩ := CookMachine.fromPolynomial a.time
  let p := ((Poly.const 2).mul .size).add (t.mul (.const (FromStacks.bound a.tm)))
  let q := (p.add ((Poly.const 2).mul l)).add (.const 4)
  have imp : Implements (FromStacks.ctrl a.tm a.outputAlphabet a.inputAlphabet) f q := by
    intro x
    obtain ⟨k,hk,b⟩ := FromStacks.accepts a.tm a.outputAlphabet a.inputAlphabet x (f x) (a.outputsFun x)
    refine ⟨k,hk,?_⟩
    simp only [q,p,Poly.eval,ht]
    simp only [id_eq] at b
    have := hl x
    omega
  let _ := a.tm.kFin
  let _ := a.tm.σFin
  exact ⟨_,l,program imp,hl⟩

namespace Parallel
open scoped Classical
variable {K L : Type} [DecidableEq K] (Γ : K → Type)
abbrev Data := ∀ i, List (Γ i)
abbrev View := ∀ i, Option (Γ i)
abbrev Edits := ∀ i, Option (Option (Γ i))
abbrev Stmt (L : Type) := TM2.Stmt Γ L (View Γ)
def heads (s : Data Γ) : View Γ := fun i => (s i).head?
def edit {α : Type} (l : List α) : Option (Option α) → List α
  | none => l
  | some none => l.tail
  | some (some x) => x :: l

def applyEdits (s : Data Γ) (a : Edits Γ) : Data Γ := fun i => edit (s i) (a i)
def finish (l : Option L) : Stmt Γ L := .load (fun _ _ => none)
  (match l with | none => .halt | some j => .goto (fun _ => j))

def writes (a : Edits Γ) (l : Option L) : List K → Stmt Γ L
  | [] => finish Γ l
  | k::ks => match a k with
      | none => writes a l ks
      | some none => .pop k (fun v _ => v) (writes a l ks)
      | some (some x) => .push k (fun _ => x) (writes a l ks)

theorem writes_ok (a : Edits Γ) (l : Option L) (ks : List K) (hn : ks.Nodup)
    (v : View Γ) (s : Data Γ) :
    TM2.stepAux (writes Γ a l ks) v s =
      ⟨l,fun _ => none,fun i => if i ∈ ks then edit (s i) (a i) else s i⟩ := by
  induction ks generalizing s with
  | nil => cases l <;> simp [writes,finish]
  | cons k ks ih =>
    obtain ⟨nk,nd⟩ := List.nodup_cons.mp hn
    have e : TM2.stepAux (writes Γ a l (k::ks)) v s =
        TM2.stepAux (writes Γ a l ks) v (Function.update s k (edit (s k) (a k))) := by
      rcases h : a k with _|(_|x) <;> simp [writes,h,edit]
    rw [e,ih nd]
    congr 1
    funext i
    by_cases hi : i = k
    · subst i; simp [nk]
    · simp [hi]

def reads (q : Stmt Γ L) : List K → Stmt Γ L
  | [] => q
  | k::ks => .peek k (fun v x => Function.update v k x) (reads q ks)

theorem reads_ok (q : Stmt Γ L) (ks : List K) (v : View Γ) (s : Data Γ) :
    TM2.stepAux (reads Γ q ks) v s =
      TM2.stepAux q (fun i => if i ∈ ks then (s i).head? else v i) s := by
  induction ks generalizing v with
  | nil => simp [reads]
  | cons k ks ih =>
    rw [reads,TM2.stepAux,ih]
    congr 1
    funext i
    by_cases hi : i = k
    · subst i; simp
    · simp [hi]

def dispatch (f : View Γ → Stmt Γ L) : List (View Γ) → Stmt Γ L
  | [] => .halt
  | x::xs => .branch (fun v => decide (v = x)) (f x) (dispatch f xs)

theorem dispatch_ok (f : View Γ → Stmt Γ L) (v : View Γ) (s : Data Γ)
    (xs : List (View Γ)) (h : v ∈ xs) :
    TM2.stepAux (dispatch Γ f xs) v s = TM2.stepAux (f v) v s := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : v = x
    · subst x; simp [dispatch]
    · simp [dispatch,e,ih ((List.mem_cons.mp h).resolve_left e)]

variable [Fintype K] [Fintype (View Γ)]
abbrev Next (L : Type) := L → View Γ → Option L × Edits Γ

def code (f : Next Γ L) (l : L) : Stmt Γ L :=
  reads Γ (dispatch Γ (fun v => writes Γ (f l v).2 (f l v).1 Finset.univ.toList)
    Finset.univ.toList) Finset.univ.toList

def cfg (l : Option L) (s : Data Γ) : TM2.Cfg Γ L (View Γ) := ⟨l,fun _ => none,s⟩

theorem step (f : Next Γ L) (l : L) (s : Data Γ) :
    TM2.step (code Γ f) (cfg Γ (some l) s) =
    some (cfg Γ (f l (heads Γ s)).1 (applyEdits Γ s (f l (heads Γ s)).2)) := by
  simp only [cfg,TM2.step,code,reads_ok,Finset.mem_toList,Finset.mem_univ,ite_true]
  rw [dispatch_ok _ _ _ _ _ (by simp),writes_ok _ _ _ _ (Finset.nodup_toList _)]
  simp; exact ⟨rfl,rfl⟩

end Parallel

namespace ToStacks
open Parallel StandardClasses.Fork
open scoped Classical
variable {Q W : Type}
abbrev Key (W : Type) := Option (Ports W × Bool)
def Γ (W : Type) : Key W → Type
  | none => Bool
  | some _ => Symbol
instance alphabet (k : Key W) : Fintype (Γ W k) := by cases k <;> simp [Γ] <;> infer_instance

abbrev D (W : Type) := Data (Γ W)
abbrev V (W : Type) := View (Γ W)
abbrev E (W : Type) := Edits (Γ W)
abbrev H (W : Type) := Ports W → Symbol
inductive Label (Q W : Type) where
  | boot | run (q : Q) (h : H W) | check (b : Bool) | flush (b : Bool)
  deriving Fintype

def data (x : Code) (s : Memory W) : D W
  | none => x
  | some (i,false) => (port s i).l
  | some (i,true) => (port s i).r

def rd (s : Memory W) : H W := port (read s)

def pushOp (x : Symbol) (h : Option Symbol) : Option (Option Symbol) :=
  if x = none ∧ h = none then none else some (some x)

def sides (c : Cmd) (l r : Option Symbol) : Bool → Option (Option Symbol) :=
  match c with
  | some (b,.left) => fun i => if i then pushOp b r else some none
  | some (b,.right) => fun i => if i then some none else pushOp b l
  | _ => fun _ => none

def nextHead (c : Cmd) (h : Symbol) (l r : Option Symbol) :=
  match c with
  | some (_,.left) => l.join
  | some (_,.right) => r.join
  | some (b,.stay) => b
  | none => h

def applyBank (c : Bank W Cmd) (z : V W) : E W
  | none => none
  | some (i,j) => sides (port c i) (z (some (i,false))) (z (some (i,true))) j
def advance (c : Bank W Cmd) (h : H W) (z : V W) : H W :=
  fun i => nextHead (port c i) (h i) (z (some (i,false))) (z (some (i,true)))

theorem read_port (s : Memory W) (i : Ports W) : rd s i = (port s i).head := by
  rcases i with _|(_|i) <;> rfl

theorem act_port (s : Memory W) (c : Bank W Cmd) (i : Ports W) :
    port (act s c) i = (port s i).act (port c i) := by rcases i with _|(_|i) <;> rfl

theorem advance_ok (s : Memory W) (c : Bank W Cmd) :
    advance c (rd s) (heads (Γ W) (data [] s)) = rd (act s c) := by
  funext i
  simp only [advance,read_port,act_port,heads,data]
  rcases port c i with _|⟨b,_|_|_⟩ <;> rfl

theorem push_ok (x : Symbol) (l : List Symbol) : edit l (pushOp x l.head?) = StandardMachine.push x l := by
  cases x <;> cases l <;> rfl

theorem bank_ok (s : Memory W) (c : Bank W Cmd) :
    applyEdits (Γ W) (data [] s) (applyBank c (heads (Γ W) (data [] s))) = data [] (act s c) := by
  funext k
  rcases k with _|⟨i,j⟩
  · rfl
  cases j <;> simp only [applyEdits,data,applyBank,heads,act_port] <;>
    rcases port c i with _|⟨b,_|_|_⟩ <;> first | rfl | exact push_ok _ _

def dst (W : Type) : Key W := some (some none,false)
def popDst : E W
  | some (some none,false) => some none
  | _ => none

def io (x : Action) : E W
  | none => x
  | some _ => none

def bootOp (b : Bool) : E W
  | none => some none
  | some (none,true) => some (some (some b))
  | _ => none

variable (m : Machine Q W)
def next : Next (Γ W) (Label Q W)
  | .boot,z => match (z none : Symbol) with
    | some b => (some .boot,bootOp b)
    | none => (some (.run m.init (fun _ => none)),fun _ => none)
  | .run q h,z => match m.delta q (unport h) with
    | some (q',c) => (some (.run q' (advance c h z)),applyBank c z)
    | none => (some (.check (decide (z (dst W) = some (some true)))),popDst)
  | .check b,z => (some (.flush (b && decide (z (dst W) = none))),fun _ => none)
  | .flush b,z => if ∀ i, z i = none then (none,io (put b))
      else (some (.flush b),fun _ => some none)

variable [Fintype W]

def Reach (n : ℕ) (l : Label Q W) (s : D W) (r : Option (Label Q W)) (t : D W) :=
  ∃ i ≤ n, (flip bind (TM2.step (code (Γ W) (next m))))^[i]
    (some (cfg (Γ W) (some l) s)) = some (cfg (Γ W) r t)

theorem once {l s r t} (e : (next m l (heads (Γ W) s)).1 = r)
    (a : applyEdits (Γ W) s (next m l (heads (Γ W) s)).2 = t) :
    Reach m 1 l s r t := ⟨1,le_rfl,by
      change TM2.step (code (Γ W) (next m)) (cfg (Γ W) (some l) s) = _
      rw [Parallel.step,e,a]⟩

theorem join {n j l s k t r u} (a : Reach m n l s (some k) t) (b : Reach m j k t r u) :
    Reach m (n+j) l s r u := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  exact ⟨y+x,by omega,by rw [Function.iterate_add_apply,ex,ey]⟩

theorem simulate {q s n r t} (h : Steps m q s n r t) :
    Reach m n (.run q (rd s)) (data [] s) (some (.run r (rd t))) (data [] t) := by
  induction h with
  | refl => exact ⟨0,le_rfl,rfl⟩
  | @step q s q' c k r t e _ ih =>
    have u : unport (rd s) = read s := rfl
    rw [Nat.add_comm]
    apply join m _ ih
    apply once
    · simp only [next,u,e,advance_ok]
    · simp only [next,u,e,bank_ok]

def fits (s : D W) (n : ℕ) := ∀ k, (s k).length ≤ n

omit [Fintype W] in
theorem fits_step {s : D W} {n} (h : fits s n) (a : E W) :
    fits (applyEdits (Γ W) s a) (n+1) := by
  intro k
  specialize h k
  unfold applyEdits
  rcases a k with _|(_|b) <;> simp [edit] <;> omega

omit [Fintype W] in
theorem fits_run {q s n r t} (h : Steps m q s n r t) {j} (b : fits (data [] s) j) :
    fits (data [] t) (j+n) := by
  induction h generalizing j with
  | refl => exact b
  | @step q s q' c n r t _ _ ih =>
    rw [show j+(n+1) = j+1+n by omega]
    apply ih
    rw [← bank_ok]
    exact fits_step b _

theorem boot (x y : Code) :
    Reach m (x.length+1) .boot (data x (start W y))
      (some (.run m.init (rd (start W (x.reverse ++ y))))) (data [] (start W (x.reverse ++ y))) := by
  induction x generalizing y with
  | nil =>
    apply once
    · have h : rd (start W y) = fun _ => none := by
        funext i; rcases i with _|(_|k) <;> rfl
      simp only [List.reverse_nil,List.nil_append,h]; rfl
    · rfl
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.add_comm (x.length+1) 1]
    apply join m _ (ih (b::y))
    apply once
    · rfl
    · funext i
      rcases i with _|⟨_|(_|k),_|_⟩ <;> rfl

theorem flush (s : D W) (b : Bool) (n : ℕ) (h : fits s n) :
    Reach m (n+1) (.flush b) s none (data [b] (start W [])) := by
  have stop (s : D W) (j : ℕ) (z : ∀ k, heads (Γ W) s k = none) :
      Reach m (j+1) (.flush b) s none (data [b] (start W [])) := by
    have nil (k) : s k = [] := List.head?_eq_none_iff.mp (z k)
    have u : Reach m 1 (.flush b) s none (data [b] (start W [])) := by
      apply once
      · simp [next,z]
      · simp only [next,ite_eq_left z]
        funext i
        simp only [applyEdits,nil]
        rcases i with _|⟨_|(_|k),_|_⟩ <;> rfl
    obtain ⟨i,hi,e⟩ := u
    exact ⟨i,by omega,e⟩
  induction n generalizing s with
  | zero => exact stop s _ (fun k => List.head?_eq_none_iff.mpr
      (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h k))))
  | succ n ih =>
    by_cases z : ∀ k, heads (Γ W) s k = none
    · exact stop s _ z
    let t : D W := fun i => (s i).tail
    have ht : fits t n := fun i => by simp [t]; have := h i; omega
    rw [Nat.add_comm (n+1) 1]
    apply join m _ (ih t ht)
    apply once
    · simp [next,z]
    · simp only [next,ite_eq_right z]; rfl

theorem finish_run (q : Q) (s : Memory W) (y : Code) (n : ℕ)
    (b : fits (data [] s) n) (halt : m.delta q (read s) = none) (e : s.dst = output y) :
    Reach m (1+(1+(n+1))) (.run q (rd s)) (data [] s) none
      (data [decide (y = [true])] (start W [])) := by
  let t := applyEdits (Γ W) (data [] s) popDst
  let u := heads (Γ W) (data [] s) (dst W)
  have ht : fits t n := by
    intro i
    have := b i
    rcases i with _|⟨_|(_|k),_|_⟩ <;> simp [t,applyEdits,popDst,edit] <;> omega
  have ok : (decide (u = some (some true)) && decide (heads (Γ W) t (dst W) = none)) =
      decide (y = [true]) := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    change (s.dst.l.head? = some (some true) ∧ s.dst.l.tail.head? = none) ↔ _
    rw [e]
    generalize hy : y.reverse = l
    have ey := congrArg List.reverse hy
    rw [List.reverse_reverse] at ey
    simp only [output,hy]
    rw [ey]
    rcases l with _|⟨a,_|⟨b,l⟩⟩ <;> simp
    intro eq; have := congrArg List.length eq; simp at this
  have first : Reach m 1 (.run q (rd s)) (data [] s) (some (.check (decide (u = some (some true))))) t := by
    have eq : unport (rd s) = read s := rfl
    apply once <;> simp only [next,eq,halt] <;> rfl
  apply join m first
  apply join m _ (flush m t _ n ht)
  apply once
  · simp only [next,ok]
  · rfl

variable [Fintype Q]
def machine : FinTM2 where
  K := Key W
  k₀ := none
  k₁ := none
  Γ := Γ W
  Λ := Label Q W
  main := .boot
  σ := V W
  initialState := fun _ => none
  m := code (Γ W) (next m)

def serial (x : Code) : List ((machine m).Γ (machine m).k₀) := x

theorem run {x y k} (h : Runs m x y k) :
    ∃ i ≤ 2*x.length + 2*k + 4, (flip bind (machine m).step)^[i]
      (some (initList (machine m) (serial m x.reverse))) =
      some (haltList (machine m) (serial m [decide (y = [true])])) := by
  obtain ⟨q,s,t,halt,e⟩ := h
  have z : fits (data [] (start W x)) x.length := by
    intro i
    rcases i with _|⟨_|(_|j),_|_⟩ <;> simp [data,start,input,blank,port,Γ]
  have a := boot m x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  obtain ⟨i,b,hi⟩ := join m (join m a (simulate m t)) (finish_run m q s y _ (fits_run m t z) halt e)
  have init : initList (machine m) (serial m x.reverse) =
      cfg (Γ W) (some (Label.boot (Q := Q) (W := W))) (data x.reverse (start W [])) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext i
    rcases i with _|⟨_|(_|j),_|_⟩ <;> rfl
  have stop : haltList (machine m) (serial m [decide (y = [true])]) =
      cfg (Γ W) (L := Label Q W) none (data [decide (y = [true])] (start W [])) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext i
    rcases i with _|⟨_|(_|j),_|_⟩ <;> rfl
  exact ⟨i,by omega,by rw [init,stop]; exact hi⟩

theorem checker {f : Code → Code} {t : Poly} (h : Computes f t) :
    ComputableInPolyTime id encodeBool (fun x => decide (f x = [true])) := by
  obtain ⟨a,ha⟩ := h
  let p := (((Poly.const 2).mul .size).add ((Poly.const 2).mul t)).add (.const 4)
  have hf : ComputableInTime id encodeBool p.eval
      (fun x : Code => decide (f x.reverse = [true])) := by
    apply computableInTime_iff.mpr
    refine ⟨{ tm := machine a.machine
              inputAlphabet := Equiv.refl Bool
              outputAlphabet := Equiv.refl Bool
              time := p.eval
              outputsFun := ?_ },fun _ => le_rfl⟩
    intro x
    have ex : ∃ i ≤ p.eval x.length, (flip bind (machine a.machine).step)^[i]
        (some (initList (machine a.machine) (serial a.machine x))) =
        some (haltList (machine a.machine) (serial a.machine [decide (f x.reverse = [true])])) := by
      obtain ⟨k,hk,b⟩ := ha x.reverse
      have u := run a.machine hk
      rw [List.reverse_reverse,List.length_reverse] at u
      rw [List.length_reverse] at b
      obtain ⟨i,e,hi⟩ := u
      exact ⟨i,by simp only [p,Poly.eval]; omega,hi⟩
    refine ⟨⟨ex.choose,?_⟩,ex.choose_spec.1⟩
    change (flip bind (machine a.machine).step)^[ex.choose]
      (some (initList (machine a.machine) (serial a.machine (x.map id)))) = _
    rw [List.map_id]
    exact ex.choose_spec.2
  exact (computableInPolyTime_list_reverse.comp (CookMachine.clocked hf)).of_eq
    (fun x => by simp)

end ToStacks

theorem tagged_pair : ComputableInPolyTime CookMachine.tagged id
    (fun p => pair p.1 p.2) := by
  have l := computableInPolyTime_fst (id : Code → Code) (id : Code → Code)
  have r := computableInPolyTime_snd (id : Code → Code) (id : Code → Code)
  have bits := (l.prodMk r).comp computableInPolyTime_list_append
  have len := l.comp (computableInPolyTime_length (id : Code → Code))
  have cons := ((computableInPolyTime_const CookMachine.tagged encodeBool false).prodMk bits).comp
    computableInPolyTime_list_cons
  have pre := (len.prodMk (computableInPolyTime_const CookMachine.tagged encodeBool true)).comp
    computableInPolyTime_list_replicate
  exact (pre.prodMk cons).comp computableInPolyTime_list_append

theorem standard_inSharpP {F : Code → ℕ} (h : SharpP StandardClasses.standard F) :
    InSharpP id F := by
  apply CookMachine.sharpP_inSharpP
  obtain ⟨q,t,p,⟨v,hv,hc⟩,hf⟩ := h
  obtain ⟨_,a⟩ := StandardMachine.map_iff_polytime.mp ⟨t,hv⟩
  have e := tagged_pair.comp (ToStacks.checker a)
  obtain ⟨b,hb⟩ := computableInPolyTime_iff_exists_poly.mp e
  obtain ⟨u,hu⟩ := CookMachine.fromPolynomial b
  exact ⟨q,u,p,⟨_,hb.mono (fun n => (hu n).symm.le),fun x w => by
    simp only [Function.comp_apply,decide_eq_true_eq]; exact hc x w⟩,hf⟩

end
end TemporalFiber.CookSimulation
