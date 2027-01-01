module
public import TemporalFiber.PositiveSAT
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases

@[expose] public section
namespace TemporalFiber.PositiveGadget
open PositiveSAT
variable {n m : ℕ}

abbrev Wire (n : ℕ) := Fin 4 ⊕ Fin n ⊕ Fin n
abbrev V (n m : ℕ) := Wire n ⊕ Fin m × Fin 10
abbrev I (n m : ℕ) := Fin 3 ⊕ Fin n ⊕ Fin m × Fin 9
abbrev Row (α : Type) := α × α × α

def numV (n m : ℕ) : V n m ≃ Fin (4+2*n+10*m) :=
  ((Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv).trans (finCongr (by omega))

def numI (n m : ℕ) : I n m ≃ Fin (3+n+9*m) :=
  ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv).trans (finCongr (by omega))

def con (k : Fin 4) : V n m := .inl (.inl k)
def pos (i : Fin n) : V n m := .inl (.inr (.inl i))
def neg (i : Fin n) : V n m := .inl (.inr (.inr i))
def aux (j : Fin m) (k : Fin 10) : V n m := .inr (j,k)

def input (c : Clause n) (k : ℕ) : Wire n :=
  match c[k]? with
  | none => .inl 2
  | some (i,true) => .inr (.inl i)
  | some (i,false) => .inr (.inr i)

def constants : Fin 3 → Row (V n m)
  | 0 => (con 0,con 1,con 2)
  | 1 => (con 0,con 1,con 3)
  | 2 => (con 0,con 2,con 3)

def gates (j : Fin m) (a b c : Wire n) : Fin 9 → Row (V n m)
  | 0 => (aux j 0,aux j 1,con 1)
  | 1 => (aux j 1,.inl a,aux j 2)
  | 2 => (aux j 1,.inl b,aux j 3)
  | 3 => (aux j 2,aux j 3,aux j 4)
  | 4 => (aux j 5,aux j 6,con 1)
  | 5 => (aux j 6,aux j 0,aux j 7)
  | 6 => (aux j 6,.inl c,aux j 8)
  | 7 => (aux j 7,aux j 8,aux j 9)
  | 8 => (aux j 5,con 2,con 3)

def row (cs : Fin m → Clause n) : I n m → Row (V n m)
  | .inl k => constants k
  | .inr (.inl i) => (pos i,neg i,con 1)
  | .inr (.inr (j,k)) => gates j (input (cs j) 0) (input (cs j) 1) (input (cs j) 2) k

def rename {α β : Type} (e : α → β) (r : Row α) : Row β := (e r.1,e r.2.1,e r.2.2)
def vars {α : Type} [DecidableEq α] (r : Row α) : Finset α := {r.1,r.2.1,r.2.2}

theorem mem_vars {α : Type} [DecidableEq α] (r : Row α) (x : α) :
    x ∈ vars r ↔ x = r.1 ∨ x = r.2.1 ∨ x = r.2.2 := by simp [vars]

def tag : V n m → Fin 11
  | .inl _ => 10
  | .inr (_,k) => k.castSucc

def signature (k : Fin 9) :=
  vars (rename tag (gates (0 : Fin 1) (.inl 0 : Wire 0) (.inl 0) (.inl 0) k))

theorem sig_inj : Function.Injective signature := by
  change ∀ i j, signature i = signature j → i = j
  decide

theorem view {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (r : Row α) :
    (vars r).image f = vars (rename f r) := by simp [vars,rename]

theorem gate_view (j : Fin m) (a b c : Wire n) (k : Fin 9) :
    (vars (gates j a b c k)).image tag = signature k := by
  rw [view]
  fin_cases k <;> rfl

theorem gate_first (j : Fin m) (a b c : Wire n) (k : Fin 9) :
    ∃ i, (gates j a b c k).1 = aux j i := by
  fin_cases k <;> exact ⟨_,rfl⟩

theorem gate_index (j : Fin m) (a b c : Wire n) (k : Fin 9) (l : Fin m) (i : Fin 10)
    (h : aux l i ∈ vars (gates j a b c k)) : l = j := by
  fin_cases k <;> simp [mem_vars,gates,aux,con] at h <;> grind


variable (cs : Fin m → Clause n)

theorem row_inj : Function.Injective (fun i => vars (row cs i)) := by
  intro x y he
  change vars (row cs x) = vars (row cs y) at he
  have first : (row cs x).1 ∈ vars (row cs y) := he ▸ (show (row cs x).1 ∈ vars (row cs x) by
    rw [mem_vars]; exact .inl rfl)
  have back : (row cs y).1 ∈ vars (row cs x) := by rw [he,mem_vars]; exact .inl rfl
  rcases x with i | (i | ⟨j,k⟩) <;> rcases y with u | (u | ⟨v,w⟩)
  · have get (a : Fin 3) (b : Fin 4) :
        con b ∈ vars (row cs (.inl a)) ↔ b.val ≠ 3-a.val := by
      fin_cases a <;> fin_cases b <;> simp [row,constants,mem_vars,con]
    have hh := get i ⟨3-i.val,by omega⟩
    rw [he,get] at hh
    change (3-i.val ≠ 3-u.val ↔ 3-i.val ≠ 3-i.val) at hh
    congr 1
    omega
  · fin_cases i <;> simp [row,constants,mem_vars,con,pos] at back
  · obtain ⟨l,hl⟩ := gate_first v (input (cs v) 0) (input (cs v) 1) (input (cs v) 2) w
    simp only [row,hl] at back
    fin_cases i <;> simp [constants,mem_vars,aux,con] at back
  · fin_cases u <;> simp [row,constants,mem_vars,con,pos] at first
  · simp [row,mem_vars,pos,neg,con] at first
    rw [first]
  · obtain ⟨l,hl⟩ := gate_first v (input (cs v) 0) (input (cs v) 1) (input (cs v) 2) w
    simp only [row,hl] at back
    simp [mem_vars,aux,con,pos,neg] at back
  · obtain ⟨l,hl⟩ := gate_first j (input (cs j) 0) (input (cs j) 1) (input (cs j) 2) k
    simp only [row,hl] at first
    fin_cases u <;> simp [constants,mem_vars,aux,con] at first
  · obtain ⟨l,hl⟩ := gate_first j (input (cs j) 0) (input (cs j) 1) (input (cs j) 2) k
    simp only [row,hl] at first
    simp [mem_vars,aux,con,pos,neg] at first
  · obtain ⟨l,hl⟩ := gate_first j (input (cs j) 0) (input (cs j) 1) (input (cs j) 2) k
    simp only [row,hl] at first
    have h := gate_index _ _ _ _ _ _ _ first
    have e := congrArg (fun s => Finset.image tag s) he
    simp only [row,gate_view] at e
    rw [h,sig_inj e]

theorem proper (i : I n m) :
    (row cs i).1 ≠ (row cs i).2.1 ∧ (row cs i).1 ≠ (row cs i).2.2 ∧
      (row cs i).2.1 ≠ (row cs i).2.2 := by
  rcases i with i | (i | ⟨j,k⟩)
  · fin_cases i <;> simp [row,constants,con]
  · simp [row,pos,neg,con]
  · fin_cases k <;> simp [row,gates,aux,con]

theorem covers (x : V n m) : ∃ i, x ∈ vars (row cs i) := by
  rcases x with (i | (i | i)) | ⟨j,k⟩
  · fin_cases i
    · exact ⟨.inl 0, by simp [row,constants,mem_vars,con]⟩
    · exact ⟨.inl 0, by simp [row,constants,mem_vars,con]⟩
    · exact ⟨.inl 0, by simp [row,constants,mem_vars,con]⟩
    · exact ⟨.inl 1, by simp [row,constants,mem_vars,con]⟩
  · exact ⟨.inr (.inl i), by simp [row,mem_vars,pos]⟩
  · exact ⟨.inr (.inl i), by simp [row,mem_vars,neg]⟩
  · have cover (r : Fin 9) (h : aux j k ∈ vars (gates j (input (cs j) 0)
        (input (cs j) 1) (input (cs j) 2) r)) : ∃ i, Sum.inr (j,k) ∈ vars (row cs i) :=
      ⟨.inr (.inr (j,r)),h⟩
    fin_cases k
    · exact cover 0 (by simp [mem_vars,gates,aux])
    · exact cover 0 (by simp [mem_vars,gates,aux])
    · exact cover 3 (by simp [mem_vars,gates,aux])
    · exact cover 3 (by simp [mem_vars,gates,aux])
    · exact cover 3 (by simp [mem_vars,gates,aux])
    · exact cover 4 (by simp [mem_vars,gates,aux])
    · exact cover 4 (by simp [mem_vars,gates,aux])
    · exact cover 7 (by simp [mem_vars,gates,aux])
    · exact cover 7 (by simp [mem_vars,gates,aux])
    · exact cover 7 (by simp [mem_vars,gates,aux])



def table := List.ofFn fun i => rename (numV n m) (row cs ((numI n m).symm i))

theorem mem_table (r) : r ∈ table cs ↔ ∃ i, rename (numV n m) (row cs i) = r := by
  rw [table,List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨numI n m i,by simpa using h⟩⟩

theorem compile_valid : PosOK (table cs) := by
  refine ⟨by simp [table],?_,?_,?_⟩
  · intro i
    obtain ⟨x,rfl⟩ := (numV n m).surjective i
    obtain ⟨k,hk⟩ := covers cs x
    refine ⟨_,(mem_table cs _).mpr ⟨k,rfl⟩,?_⟩
    simpa [names,rename,mem_vars] using hk
  · intro r hr
    obtain ⟨i,rfl⟩ := (mem_table cs _).mp hr
    simpa [rename] using proper cs i
  · rw [table,List.map_ofFn,List.nodup_ofFn]
    intro i j e
    apply (numI n m).symm.injective
    apply row_inj cs
    have back (r : Row (V n m)) :
        (names (rename (numV n m) r)).image (numV n m).symm = vars r := by
      simp [names,rename,vars]
    exact (back _).symm.trans ((congrArg (Finset.image (numV n m).symm) e).trans (back _))

def compile (F : Three) : Pos := ⟨_,table F.clauses.get,compile_valid _⟩

theorem compile_size (F : Three) :
    (compile F).vars = 4+2*F.vars+10*F.clauses.length ∧
    (compile F).clauses.length = 3+F.vars+9*F.clauses.length := by
  simp [compile,table]



abbrev E (a b c : Bool) := a.toNat + b.toNat + c.toNat = 1

theorem const_iff : ∀ t f g h : Bool, E t f g ∧ E t f h ∧ E t g h ↔
    t = true ∧ f = false ∧ g = false ∧ h = false := by decide

theorem or_iff : ∀ a b z p u v w : Bool,
    E z p false ∧ E p a u ∧ E p b v ∧ E u v w ↔
    z = (a || b) ∧ p = !(a || b) ∧ u = (!a && b) ∧ v = (a && !b) ∧ w = (a == b) := by
  decide

def base (x : Word n) : Wire n → Bool
  | .inl k => decide (k = 0)
  | .inr (.inl i) => x i
  | .inr (.inr i) => !x i

def values (a b c : Bool) : Fin 10 → Bool
  | 0 => a || b
  | 1 => !(a || b)
  | 2 => !a && b
  | 3 => a && !b
  | 4 => a == b
  | 5 => a || b || c
  | 6 => !(a || b || c)
  | 7 => !(a || b) && c
  | 8 => (a || b) && !c
  | 9 => (a || b) == c

def fill (x : Word n) : V n m → Bool
  | .inl a => base x a
  | .inr (j,k) => values (base x (input (cs j) 0)) (base x (input (cs j) 1))
      (base x (input (cs j) 2)) k

def check (w : V n m → Bool) (r : Row (V n m)) := E (w r.1) (w r.2.1) (w r.2.2)



theorem clause_iff (x : Word n) (c : Clause n) (h : c.length ≤ 3) :
    (base x (input c 0) || base x (input c 1) || base x (input c 2)) = true ↔
    ∃ l ∈ c, x l.1 = l.2 := by
  rcases c with _ | ⟨⟨i,a⟩, _ | ⟨⟨j,b⟩, _ | ⟨⟨k,d⟩, _ | tail⟩⟩⟩
  · simp [input,base]
  · cases a <;> simp [input,base]
  · cases a <;> cases b <;> simp [input,base]
  · cases a <;> cases b <;> cases d <;> simp [input,base,or_assoc]
  · simp at h; omega



theorem gate_iff (w : V n m → Bool) (j : Fin m) (a b c : Wire n)
    (hf : w (con 1) = false) (hg : w (con 2) = false) (hh : w (con 3) = false) :
    (∀ k, check w (gates j a b c k)) ↔
    (w (.inl a) || w (.inl b) || w (.inl c)) = true ∧
    ∀ k, w (aux j k) = values (w (.inl a)) (w (.inl b)) (w (.inl c)) k := by
  let x := w (.inl a)
  let y := w (.inl b)
  let z := w (.inl c)
  let r := fun k => w (aux j k)
  have h1 : (∀ k, check w (gates j a b c k)) ↔
      (E (r 0) (r 1) false ∧ E (r 1) x (r 2) ∧ E (r 1) y (r 3) ∧ E (r 2) (r 3) (r 4)) ∧
      (E (r 5) (r 6) false ∧ E (r 6) (r 0) (r 7) ∧ E (r 6) z (r 8) ∧ E (r 7) (r 8) (r 9)) ∧
      E (r 5) false false := by
    have split (p : Fin 9 → Prop) : (∀ k, p k) ↔
        (p 0 ∧ p 1 ∧ p 2 ∧ p 3) ∧ (p 4 ∧ p 5 ∧ p 6 ∧ p 7) ∧ p 8 := by
      constructor
      · exact fun h => ⟨⟨h _,h _,h _,h _⟩,⟨h _,h _,h _,h _⟩,h _⟩
      · rintro ⟨⟨a0,a1,a2,a3⟩,⟨a4,a5,a6,a7⟩,a8⟩ k
        fin_cases k <;> assumption
    rw [split]
    simp only [check,gates,hf,hg,hh]
    rfl
  have endbit (a : Bool) : E a false false ↔ a = true := by cases a <;> decide
  rw [h1,or_iff,or_iff]
  change _ ↔ (x || y || z) = true ∧ ∀ k, r k = values x y z k
  constructor
  · rintro ⟨⟨h0,h1',h2,h3,h4⟩,⟨h5,h6,h7,h8,h9⟩,e⟩
    rw [h5,h0,endbit] at e
    rw [h0] at h5 h6 h7 h8 h9
    refine ⟨e,?_⟩
    intro k
    fin_cases k <;> assumption
  · rintro ⟨e,h⟩
    simp only [h,values,endbit,e,and_self]

def Good (w : V n m → Bool) := ∀ i, check w (row cs i)

theorem fixed {w : V n m → Bool} (h : Good cs w) :
    ∀ a, w (.inl a) = base (fun i => w (pos i)) a := by
  obtain ⟨ht,hf,hg,hh⟩ := (const_iff (w (con 0)) (w (con 1)) (w (con 2)) (w (con 3))).mp
    ⟨h (.inl 0),h (.inl 1),h (.inl 2)⟩
  rintro (i | (i | i))
  · fin_cases i <;> assumption
  · rfl
  · have e : E (w (pos i)) (w (neg i)) (w (con 1)) := h (.inr (.inl i))
    rw [hf] at e
    change w (neg i) = !w (pos i)
    exact (show ∀ a b : Bool, E a b false → b = !a by decide) _ _ e



theorem good_iff (hc : ∀ j, (cs j).length ≤ 3) (w : V n m → Bool) :
    Good cs w ↔ (∀ j, ∃ l ∈ cs j, w (pos l.1) = l.2) ∧
      w = fill cs (fun i => w (pos i)) := by
  let x := fun i => w (pos i)
  constructor
  · intro h
    have hw := fixed cs h
    have spec (j : Fin m) :
        (∃ l ∈ cs j, w (pos l.1) = l.2) ∧ ∀ k, w (aux j k) = fill cs x (aux j k) := by
      have hg := (gate_iff w j (input (cs j) 0) (input (cs j) 1) (input (cs j) 2)
        (hw (.inl 1)) (hw (.inl 2)) (hw (.inl 3))).mp (fun k => h (.inr (.inr (j,k))))
      simp only [hw] at hg
      exact ⟨(clause_iff x _ (hc j)).mp hg.1,hg.2⟩
    refine ⟨fun j => (spec j).1,?_⟩
    funext v
    rcases v with a | ⟨j,k⟩
    · exact hw a
    · exact (spec j).2 k
  · rintro ⟨sat,he⟩
    change w = fill cs x at he
    rw [he]
    rintro (i | (i | ⟨j,k⟩))
    · fin_cases i <;> rfl
    · change E (x i) (!x i) false
      cases x i <;> rfl
    · exact (gate_iff (fill cs x) j (input (cs j) 0) (input (cs j) 1) (input (cs j) 2)
        rfl rfl rfl).mpr ⟨(clause_iff x _ (hc j)).mpr (sat j),fun _ => rfl⟩ k

variable (F : Three)
def extend (x : Word F.vars) : Word (compile F).vars :=
  fun i => fill F.clauses.get x ((numV _ _).symm i)

def project (v : Word (compile F).vars) : Word F.vars :=
  fun i => v (numV F.vars F.clauses.length (pos i))

theorem project_extend (x : Word F.vars) : project F (extend F x) = x := by
  funext i
  simp [project,extend,pos,fill,base]

theorem extend_iff (v : Word (compile F).vars) :
    posSat (compile F) v ↔ threeSat F (project F v) ∧ v = extend F (project F v) := by
  let w := fun i => v (numV F.vars F.clauses.length i)
  have h : posSat (compile F) v ↔ Good F.clauses.get w := by
    constructor
    · intro hv i
      exact hv _ ((mem_table _ _).mpr ⟨i,rfl⟩)
    · intro hg c hc
      obtain ⟨i,rfl⟩ := (mem_table F.clauses.get c).mp hc
      exact hg i
  rw [h,good_iff _ (fun j => F.valid _ (List.get_mem _ j))]
  constructor
  · rintro ⟨hs,he⟩
    constructor
    · intro c hc
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
      exact hs j
    · funext i
      obtain ⟨j,rfl⟩ := (numV F.vars F.clauses.length).surjective i
      unfold extend
      rw [Equiv.symm_apply_apply]
      exact congrFun he j
  · rintro ⟨hs,he⟩
    refine ⟨fun j => hs _ (List.get_mem _ j),?_⟩
    funext i
    have e := congrFun he (numV F.vars F.clauses.length i)
    unfold extend at e
    rw [Equiv.symm_apply_apply] at e
    exact e

def modelsEquiv : {x // threeSat F x} ≃ {v // posSat (compile F) v} where
  toFun x := ⟨extend F x.val,(extend_iff F _).mpr (by rw [project_extend]; exact ⟨x.property,rfl⟩)⟩
  invFun v := ⟨project F v.val,((extend_iff F _).mp v.property).1⟩
  left_inv x := Subtype.ext (project_extend F x.val)
  right_inv v := Subtype.ext ((extend_iff F _).mp v.property).2.symm

end TemporalFiber.PositiveGadget
