module
public import TemporalFiber.Core
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace TemporalFiber.Selector
variable {α β : Type}

/-- A clause excludes one assignment of its three variables. -/
structure Clause (β : Type) where
  a : β
  b : β
  c : β
  x : Bool
  y : Bool
  z : Bool

def Sat (w : β → Bool) (cs : List (Clause β)) :=
  ∀ d ∈ cs, ¬ (w d.a = d.x ∧ w d.b = d.y ∧ w d.c = d.z)

def Proper (cs : List (Clause β)) :=
  ∀ d ∈ cs, d.a ≠ d.b ∧ d.a ≠ d.c ∧ d.b ≠ d.c

theorem sat_append (w : β → Bool) (a b : List (Clause β)) :
    Sat w (a ++ b) ↔ Sat w a ∧ Sat w b := by simp [Sat, or_imp, forall_and]

theorem proper_append (a b : List (Clause β)) :
    Proper (a ++ b) ↔ Proper a ∧ Proper b := by simp [Proper, or_imp, forall_and]; tauto

def force (p : Fin 3 → β) : List (Clause β) :=
  [⟨p 0,p 1,p 2,false,false,true⟩
  ,⟨p 0,p 1,p 2,false,true,false⟩
  ,⟨p 0,p 1,p 2,false,true,true⟩
  ,⟨p 0,p 1,p 2,true,false,false⟩
  ,⟨p 0,p 1,p 2,true,false,true⟩
  ,⟨p 0,p 1,p 2,true,true,false⟩
  ,⟨p 0,p 1,p 2,true,true,true⟩]

theorem force_iff (w : β → Bool) (p : Fin 3 → β) :
    Sat w (force p) ↔ ∀ i, w (p i) = false := by
  have e : (∀ i, w (p i) = false) ↔
      w (p 0) = false ∧ w (p 1) = false ∧ w (p 2) = false := by
    simp [Fin.forall_fin_succ]
  rw [e]
  simp only [Sat, force, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
  cases w (p 0) <;> cases w (p 1) <;> cases w (p 2) <;> simp

inductive Expr (α : Type) where
  | lit (i : α) (f : Bool → Bool)
  | const (b : Bool)
  | gate (f : Bool → Bool → Bool) (l r : Expr α)

namespace Expr

def eval (x : α → Bool) : Expr α → Bool
  | lit i f => f (x i)
  | const b => b
  | gate f l r => f (eval x l) (eval x r)

def Aux : Expr α → Type
  | lit .. | const .. => Unit
  | gate _ l r => Option (Aux l ⊕ Aux r)

def root : (e : Expr α) → e.Aux
  | lit .. | const .. => ()
  | gate .. => none

def values (x : α → Bool) : (e : Expr α) → e.Aux → Bool
  | lit i f => fun _ => f (x i)
  | const b => fun _ => b
  | gate f l r => fun
    | none => f (eval x l) (eval x r)
    | some s => Sum.elim (values x l) (values x r) s

theorem root_val (x : α → Bool) (e : Expr α) :
    values x e e.root = eval x e := by cases e <;> rfl

def truth (f : Bool → Bool → Bool) (a b c : β) : List (Clause β) :=
  [⟨a,b,c,false,false,!(f false false)⟩,⟨a,b,c,false,true,!(f false true)⟩,
   ⟨a,b,c,true,false,!(f true false)⟩,⟨a,b,c,true,true,!(f true true)⟩]

theorem truth_iff (w : β → Bool) (f : Bool → Bool → Bool) (a b c : β) :
    Sat w (truth f a b c) ↔ w c = f (w a) (w b) := by
  simp only [Sat, truth, List.forall_mem_cons]
  cases w a <;> cases w b <;> simp

def emit (v : α → β) (p : Fin 3 → β) : (e : Expr α) → (e.Aux → β) → List (Clause β)
  | lit i f, g => [⟨v i,g (),p 0,false,!(f false),false⟩,⟨v i,g (),p 0,true,!(f true),false⟩]
  | const b, g => [⟨g (),p 0,p 1,!b,false,false⟩]
  | gate f l r, g =>
    emit v p l (fun a => g (some (.inl a))) ++
    emit v p r (fun a => g (some (.inr a))) ++
    truth f (g (some (.inl l.root))) (g (some (.inr r.root))) (g none)

variable (v : α → β) (p : Fin 3 → β)

theorem emit_iff (w : β → Bool) (hp : ∀ i, w (p i) = false)
    (e : Expr α) (g : e.Aux → β) :
    Sat w (emit v p e g) ↔ ∀ a, w (g a) = values (w ∘ v) e a := by
  induction e with
  | lit i f =>
    simp [emit, Sat, hp, Aux, values]
    cases w (v i) <;> simp <;> exact ⟨fun h a => by cases a; exact h, fun h => h ()⟩
  | const b =>
    simp [emit, Sat, hp, Aux, values]
    exact ⟨fun h a => by cases a; exact h, fun h => h ()⟩
  | gate f l r il ir =>
    rw [emit, sat_append, sat_append, il, ir, truth_iff]
    constructor
    · rintro ⟨⟨hl,hr⟩,h⟩ a
      change Option (l.Aux ⊕ r.Aux) at a
      rcases a with _ | (a|a)
      · rw [hl, hr, root_val, root_val] at h
        exact h
      · exact hl a
      · exact hr a
    · intro h
      refine ⟨⟨fun a => h (some (.inl a)), fun a => h (some (.inr a))⟩, ?_⟩
      have hl : w (g (some (.inl l.root))) = values (w ∘ v) l l.root := h _
      have hr : w (g (some (.inr r.root))) = values (w ∘ v) r r.root := h _
      rw [hl,hr,root_val,root_val]
      exact h none

theorem emit_proper (hp : Function.Injective p) (hv : ∀ i j, v i ≠ p j)
    (e : Expr α) (g : e.Aux → β) (hg : Function.Injective g)
    (ha : ∀ a i, v i ≠ g a) (hb : ∀ a j, g a ≠ p j) : Proper (emit v p e g) := by
  induction e with
  | lit i f => simp [Proper, emit, hv]; exact ⟨ha _ _, hb _ _⟩
  | const b => simp [Proper, emit, hp.eq_iff]; exact ⟨hb _ _, hb _ _⟩
  | gate f l r il ir =>
    rw [emit, proper_append, proper_append]
    refine ⟨⟨il _ ?_ (fun _ => ha _) (fun _ => hb _),
      ir _ ?_ (fun _ => ha _) (fun _ => hb _)⟩, ?_⟩
    · intro a b h; have e := hg h; cases e; rfl
    · intro a b h; have e := hg h; cases e; rfl
    · simp [Proper, truth]
      refine ⟨?_,?_,?_⟩
      all_goals intro h; have eq := hg h; cases eq

def nodes : Expr α → ℕ
  | lit .. | const .. => 1
  | gate _ l r => l.nodes + r.nodes + 1

theorem emit_size (e : Expr α) (g : e.Aux → β) :
    (emit v p e g).length ≤ 4 * e.nodes := by
  induction e with
  | lit | const => simp [emit,nodes]
  | gate f l r il ir =>
    simp only [emit,List.length_append,nodes]
    have a := il (fun i => g (some (.inl i)))
    have b := ir (fun i => g (some (.inr i)))
    have t (a b c : β) : (truth f a b c).length = 4 := rfl
    rw [t]
    omega

abbrev Var (e : Expr α) := α ⊕ Fin 3 ⊕ e.Aux

def cnf (e : Expr α) : List (Clause e.Var) :=
  force (fun i => .inr (.inl i)) ++
  emit Sum.inl (fun i => .inr (.inl i)) e (fun a => .inr (.inr a)) ++
  [⟨.inr (.inr e.root), .inr (.inl 0), .inr (.inl 1), false,false,false⟩]

theorem proper (e : Expr α) : Proper e.cnf := by
  rw [cnf, proper_append, proper_append]
  refine ⟨⟨?_, emit_proper _ _ ?_ ?_ _ _ ?_ ?_ ?_⟩,?_⟩
  all_goals simp [Proper,force,Function.Injective]

theorem size (e : Expr α) : e.cnf.length ≤ 4*e.nodes+8 := by
  unfold cnf
  simp only [List.length_append]
  have h := emit_size (β := e.Var) Sum.inl (fun i => .inr (.inl i)) e (fun a => .inr (.inr a))
  simp only [force,List.length_cons,List.length_nil]
  omega

def extend (e : Expr α) (x : α → Bool) : e.Var → Bool :=
  Sum.elim x (Sum.elim (fun _ => false) (values x e))

theorem cnf_iff (e : Expr α) (w : e.Var → Bool) :
    Sat w e.cnf ↔ w = e.extend (w ∘ Sum.inl) ∧ eval (w ∘ Sum.inl) e = true := by
  rw [cnf, sat_append, sat_append, force_iff]
  constructor
  · rintro ⟨⟨hp,hg⟩,ho⟩
    rw [emit_iff _ _ w hp] at hg
    constructor
    · funext a
      rcases a with a | (a|a)
      · rfl
      · exact hp _
      · exact hg _
    · have h := hg e.root
      rw [root_val] at h
      simp [Sat, hp 0, hp 1, h] at ho
      exact ho
  · rintro ⟨he,h⟩
    have hp (i : Fin 3) : w (.inr (.inl i)) = false := congrFun he _
    have hg (a : e.Aux) : w (.inr (.inr a)) = values (w ∘ Sum.inl) e a := congrFun he _
    refine ⟨⟨hp, (emit_iff _ _ _ hp _ _).mpr hg⟩,?_⟩
    simp [Sat,hg,root_val,h]


def rename (f : α → β) : Expr α → Expr β
  | lit i h => lit (f i) h
  | const b => const b
  | gate h l r => gate h (rename f l) (rename f r)

@[simp] theorem rename_eval (f : α → β) (x : β → Bool) (e : Expr α) :
    eval x (rename f e) = eval (x ∘ f) e := by
  induction e <;> simp_all [rename,eval]

@[simp] theorem rename_nodes (f : α → β) (e : Expr α) :
    (rename f e).nodes = e.nodes := by induction e <;> simp_all [rename,nodes]

def zeros : List α → Expr (Option α)
  | [] => const true
  | i::is => gate (· && ·) (lit (some i) Bool.not) (zeros is)

theorem zeros_eval (w : Option α → Bool) (is : List α) :
    eval w (zeros is) = true ↔ ∀ i ∈ is, w (some i) = false := by
  induction is <;> simp_all [zeros,eval]

theorem zeros_nodes (is : List α) : (zeros is).nodes = 2*is.length+1 := by
  induction is <;> simp_all [zeros,nodes]; omega

variable {n : ℕ} (e : Expr (Fin n))

def select : Expr (Option (Fin n)) :=
  gate (· || ·)
    (gate (· && ·) (lit none Bool.not) (zeros (List.finRange n)))
    (gate (· && ·) (lit none id) (rename some e))

theorem select_eval (w : Option (Fin n) → Bool) :
    eval w e.select = true ↔
      (w none = false ∧ ∀ i, w (some i) = false) ∨
      (w none = true ∧ eval (w ∘ some) e = true) := by
  simp [select,eval,zeros_eval]

theorem select_size : e.select.cnf.length ≤ 4*(2*n+e.nodes+6)+8 := by
  apply le_trans e.select.size
  simp [select,nodes,zeros_nodes]
  omega

abbrev Models := {x : Fin n → Bool // eval x e = true}
abbrev Solutions := {w : e.select.Var → Bool // Sat w e.select.cnf}

def input : Option e.Models → Option (Fin n) → Bool
  | none => fun _ => false
  | some x => fun i => Option.elim i true x.val

def encode (a : Option e.Models) : e.Solutions := by
  refine ⟨e.select.extend (e.input a), (cnf_iff _ _).mpr ⟨rfl,?_⟩⟩
  change eval (e.input a) e.select = true
  rw [select_eval]
  cases a with
  | none => exact Or.inl ⟨rfl,fun _ => rfl⟩
  | some x => exact Or.inr ⟨rfl,x.property⟩

def project (w : e.Solutions) : Option e.Models :=
  if h : w.val (.inl none) = true then
    some ⟨fun i => w.val (.inl (some i)), by
      have a := (e.select_eval (w.val ∘ Sum.inl)).mp ((cnf_iff _ _).mp w.property).2
      exact (a.resolve_left (fun b => Bool.false_ne_true (b.1.symm.trans h))).2⟩
  else none

def equivalence : Option e.Models ≃ e.Solutions where
  toFun := e.encode
  invFun := e.project
  left_inv := by
    intro a
    cases a <;> simp [project,encode,extend,input]
  right_inv := by
    intro w
    have hw := (cnf_iff _ _).mp w.property
    have a := (e.select_eval (w.val ∘ Sum.inl)).mp hw.2
    apply Subtype.ext
    change e.select.extend (e.input (e.project w)) = w.val
    refine Eq.trans (congrArg e.select.extend ?_) hw.1.symm
    funext i
    rcases a with ⟨h,z⟩ | ⟨h,_⟩
    · change w.val (.inl none) = false at h
      cases i <;> simp [project,h,input,Function.comp] at *
      exact z _
    · change w.val (.inl none) = true at h
      cases i <;> simp [project,h,input]


theorem count : Nat.card e.Solutions = 1 + Nat.card e.Models := by
  classical
  rw [← Nat.card_congr e.equivalence]
  simp [Nat.card_eq_fintype_card, Nat.add_comm]

theorem aux_count (t : Expr α) : ∃ f : Fintype t.Aux, @Fintype.card _ f = t.nodes := by
  induction t with
  | lit | const => exact ⟨inferInstanceAs (Fintype Unit),by change Fintype.card Unit = 1; simp⟩
  | gate f l r il ir =>
    obtain ⟨fl,hl⟩ := il
    obtain ⟨fr,hr⟩ := ir
    let := fl
    let := fr
    refine ⟨inferInstanceAs (Fintype (Option (l.Aux ⊕ r.Aux))),?_⟩
    change Fintype.card (Option (l.Aux ⊕ r.Aux)) = _
    rw [Fintype.card_option, Fintype.card_sum, hl, hr, nodes]

/-- A literal is satisfied when the bit equals its polarity.
No deduplication or omission of unused inputs is involved. -/
def disj : List (α × Bool) → Expr α
  | [] => const false
  | (i,b)::xs => gate (· || ·) (lit i (· == b)) (disj xs)

def fromCNF : List (List (α × Bool)) → Expr α
  | [] => const true
  | xs::cs => gate (· && ·) (disj xs) (fromCNF cs)

theorem disj_eval (x : α → Bool) (xs : List (α × Bool)) :
    eval x (disj xs) = true ↔ ∃ p ∈ xs, x p.1 = p.2 := by
  induction xs with
  | nil => simp [disj,eval]
  | cons p xs ih => rcases p with ⟨i,b⟩; simp [disj,eval,ih]

theorem fromCNF_eval (x : α → Bool) (cs : List (List (α × Bool))) :
    eval x (fromCNF cs) = true ↔ ∀ xs ∈ cs, ∃ p ∈ xs, x p.1 = p.2 := by
  induction cs <;> simp_all [fromCNF, eval, disj_eval]

theorem fromCNF_nodes (cs : List (List (α × Bool))) :
    (fromCNF cs).nodes = 2 * (cs.map List.length).sum + 2 * cs.length + 1 := by
  have h (xs : List (α × Bool)) : (disj xs).nodes = 2*xs.length + 1 := by
    induction xs with
    | nil => rfl
    | cons p xs ih => rcases p with ⟨i,b⟩; simp [disj,nodes,ih]; omega
  induction cs <;> simp_all [fromCNF,nodes]; omega

end Expr
end TemporalFiber.Selector
