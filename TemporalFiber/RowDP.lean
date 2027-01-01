module
public import TemporalFiber.Rank
public import Mathlib.Algebra.BigOperators.Fin
public import TemporalFiber.Functional
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace TemporalFiber.RowDP
noncomputable section
open Finset
open scoped Classical

variable {α β F : Type} {t n T : ℕ}

structure Ranked (P : α → Prop) where
  count : ℕ
  decode : Fin count ≃ {x // P x}

def transport {P : α → Prop} {Q : β → Prop} (e : α ≃ β)
    (h : ∀ x, P x ↔ Q (e x)) (r : Ranked P) : Ranked Q :=
  ⟨r.count, r.decode.trans (e.subtypeEquiv h)⟩

def dead {P : α → Prop} (h : ∀ x, ¬ P x) : Ranked P :=
  ⟨0, { toFun := Fin.elim0
        invFun := fun x => False.elim (h x.val x.property)
        left_inv := fun i => Fin.elim0 i
        right_inv := fun x => False.elim (h x.val x.property) }⟩

def leaf [Unique α] (P : α → Prop) : Ranked P :=
  if h : P default then
    ⟨1, { toFun := fun _ => ⟨default,h⟩
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }⟩
  else dead fun x => by rw [Unique.eq_default x]; exact h

def fork (P : β → Prop) (e : Bool × α ≃ β)
    (r : ∀ b, Ranked (fun x => P (e (b,x)))) : Ranked P :=
  let j := (Equiv.boolProdEquivSum α).symm.trans e
  ⟨(r false).count + (r true).count,
    (branchRank (r false).decode (r true).decode).trans
      ((Equiv.subtypeSum (p := fun x => P (j x))).symm.trans
        (Equiv.subtypeEquivOfSubtype j))⟩

abbrev Charge (F : Type) (t : ℕ) := Fin t → Option Bool → Bool → F → ℕ

def prev (p : Option Bool) (w : Word t) (j : Fin t) :=
  if h : j.val = 0 then p else some (w ⟨j.val-1, by omega⟩)

def spend (d : Charge F t) (p : Option Bool) (w : Word t) (f : F) :=
  ∑ j, d j (prev p w j) (w j) f

def tail {γ : Type} (a : Fin (t+1) → γ) : Fin t → γ := fun i => a i.succ

theorem spend_cons (d : Charge F (t+1)) (p : Option Bool) (b : Bool)
    (w : Word t) (f : F) :
    spend d p (Fin.cons b w) f = d 0 p b f + spend (tail d) (some b) w f := by
  unfold spend
  rw [Fin.sum_univ_succ]
  have he (i : Fin t) : prev p (Fin.cons b w) i.succ = prev (some b) w i := by
    cases t with
    | zero => exact Fin.elim0 i
    | succ k =>
      cases i using Fin.cases with
      | zero => simp [prev]
      | succ j =>
        unfold prev
        rw [dite_eq_right (by simp), dite_eq_right (by simp)]
        change some ((Fin.cons b w : Word (k+2)) j.castSucc.succ) = some (w j.castSucc)
        rw [Fin.cons_succ]
  simp [he, tail, show prev p (Fin.cons b w) 0 = p by simp [prev]]

theorem weight_le (w : Word t) : weight w ≤ t := by
  calc
    _ ≤ ∑ _ : Fin t, 1 := sum_le_sum fun i _ => by cases w i <;> decide
    _ = _ := by simp

def valid (pin : Fin t → Bool → Prop) (w : Word t) := ∀ j, pin j (w j)

def completions (P : α → Prop) (C : α → F → ℕ) (pin : Fin t → Bool → Prop)
    (d : Charge F t) (r u : ℕ) (p : Option Bool) (a : F → ℕ) (z : Word t × α) :=
  valid pin z.1 ∧ u + weight z.1 = r ∧ P z.2 ∧ ∀ f, spend d p z.1 f + C z.2 f = a f

def allowed (pin : Fin (t+1) → Bool → Prop) (d : Charge F (t+1))
    (r u : ℕ) (p : Option Bool) (a : F → ℕ) (b : Bool) :=
  pin 0 b ∧ u+b.toNat ≤ r ∧ r ≤ u+b.toNat+t ∧ ∀ f, d 0 p b f ≤ a f

theorem step (P : α → Prop) (C : α → F → ℕ) (pin : Fin (t+1) → Bool → Prop)
    (d : Charge F (t+1)) (r u : ℕ) (p : Option Bool) (a : F → ℕ)
    (b : Bool) (z : Word t × α) :
    completions P C pin d r u p a (Fin.cons b z.1, z.2) ↔
      allowed pin d r u p a b ∧ completions P C (tail pin) (tail d) r (u+b.toNat)
        (some b) (fun f => a f - d 0 p b f) z := by
  simp only [completions, valid, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    weight, Fin.sum_univ_succ, spend_cons, allowed, tail]
  have hw := weight_le z.1
  unfold weight at hw
  constructor
  · rintro ⟨⟨h,k⟩,e,q,l⟩
    exact ⟨⟨h,by omega,by omega,fun f => by specialize l f; omega⟩,
      k,by omega,q,fun f => by specialize l f; omega⟩
  · rintro ⟨⟨h,_,_,l⟩,k,e,q,s⟩
    exact ⟨⟨h,k⟩,by omega,q,fun f => by specialize l f; specialize s f; omega⟩
def prepend (t : ℕ) (α : Type) : Bool × (Word t × α) ≃ Word (t+1) × α :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Fin.consEquiv (fun _ : Fin (t+1) => Bool)).prodCongr (Equiv.refl α))

/-- The continuation ranks the remaining labelled rows for each residual vector. -/
def row (P : α → Prop) (C : α → F → ℕ)
    (next : ∀ a : F → ℕ, Ranked (fun x => P x ∧ ∀ f, C x f = a f))
    (r : ℕ) : ∀ {t} (pin : Fin t → Bool → Prop) (d : Charge F t)
      (u : ℕ) (p : Option Bool) (a : F → ℕ), Ranked (completions P C pin d r u p a)
  | 0, pin, d, u, p, a => by
    by_cases h : u = r
    · exact transport (Equiv.uniqueProd α (Word 0)).symm
        (by intro x; simp [completions, valid, weight, spend, h, Equiv.uniqueProd]) (next a)
    · exact dead fun z => by simp [completions, weight, h]
  | t+1, pin, d, u, p, a => fork _ (prepend t α) fun b => by
    by_cases h : allowed pin d r u p a b
    · exact transport (Equiv.refl _) (fun z => ((step P C pin d r u p a b z).trans
        (and_iff_right h)).symm)
        (row P C next r (tail pin) (tail d) (u+b.toNat) (some b) (fun f => a f - d 0 p b f))
    · exact dead fun z hz => h ((step P C pin d r u p a b z).mp hz).1

def rowsOK (r : Fin n → ℕ) (pins : Fin n → Fin T → Bool → Prop) (X : Panel n T) :=
  ∀ i, valid (pins i) (X i) ∧ weight (X i) = r i

def used (d : Charge F T) (X : Panel n T) (f : F) := ∑ i, spend d none (X i) f

def solve (d : Charge F T) : ∀ {n} (r : Fin n → ℕ) (pins : Fin n → Fin T → Bool → Prop)
    (a : F → ℕ), Ranked (fun X => rowsOK r pins X ∧ ∀ f, used d X f = a f)
  | 0, r, pins, a => leaf _
  | n+1, r, pins, a =>
    transport (Fin.consEquiv (fun _ : Fin (n+1) => Word T))
      (by
        rintro ⟨w,X⟩
        simp only [completions, Fin.consEquiv_apply, rowsOK, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ, used, Fin.sum_univ_succ, tail, zero_add]
        tauto)
      (row (rowsOK (tail r) (tail pins)) (used d) (solve d (tail r) (tail pins))
        (r 0) (pins 0) d 0 none a)

abbrev Cell (T : ℕ) := Boundary T × Bool × Bool

def tick (s : F → Cell T) : Charge F T := fun j p b f =>
  if j = right (s f).1 then
    ((p == some (s f).2.1) && (b == (s f).2.2)).toNat else 0

theorem spent (s : F → Cell T) (X : Panel n T) (f : F) :
    used (tick s) X f = transitionCount X (s f).1 (s f).2.1 (s f).2.2 := by
  have hp (w : Word T) (k : Boundary T) : prev none w (right k) = some (w (left k)) := by
    simp [prev, right, left]
  unfold used transitionCount
  apply sum_congr rfl
  intro i _
  simp [spend, tick, hp]

def Sufficient (M : Margins n T) (s : F → Cell T) (a : F → ℕ) :=
  ∀ X : Panel n T, (∀ i, weight (X i) = M.r i) →
    (realizes X M ↔ ∀ f, transitionCount X (s f).1 (s f).2.1 (s f).2.2 = a f)

def pinned (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop) (X : Panel n T) :=
  realizes X M ∧ ∀ i, valid (pins i) (X i)

def direct (M : Margins n T) (s : F → Cell T) (a : F → ℕ) (hs : Sufficient M s a)
    (pins : Fin n → Fin T → Bool → Prop) : Ranked (pinned M pins) :=
  transport (Equiv.refl _) (by
    intro X
    simp only [Equiv.refl_apply, pinned, spent, rowsOK]
    constructor
    · rintro ⟨hr,hc⟩
      exact ⟨(hs X (fun i => (hr i).2)).mpr hc, fun i => (hr i).1⟩
    · rintro ⟨hx,hp⟩
      exact ⟨fun i => ⟨hp i,hx.1 i⟩, (hs X hx.1).mp hx⟩)
    (solve (tick s) M.r pins a)

theorem Ranked.card {P : α → Prop} [Fintype {x // P x}] (r : Ranked P) :
    Fintype.card {x // P x} = r.count := rank_card r.decode

theorem Ranked.empty {P : α → Prop} (r : Ranked P) :
    r.count = 0 ↔ ¬ ∃ x, P x := by
  constructor
  · rintro h ⟨x,hx⟩
    have := (r.decode.symm ⟨x,hx⟩).isLt
    omega
  · intro h
    by_contra hn
    obtain ⟨x,hx⟩ := r.decode ⟨0, by omega⟩
    exact h ⟨x,hx⟩

theorem Ranked.uniform {P : α → Prop} [DecidableEq {x // P x}] (r : Ranked P)
    (h : 0 < r.count) (z : {x // P x}) :
    ((univ.filter (fun i => r.decode i = z)).card : ℚ) / r.count = 1 / (r.count : ℚ) :=
  (rank_uniform r.decode h z).1

/-- TF-07 interface. Supply quotient spanning, the pointwise cell indicator
identity, and natural targets for the retained coordinates. -/
theorem sufficient_of_span (M : Margins n T) (s : F → Cell T) (a : F → ℕ)
    (c : F → V T)
    (span : Submodule.span ℚ ((U T).mkQ '' Set.range c) = ⊤)
    (total : ∑ i, M.r i = ∑ j, M.c j)
    (eval : ∀ f (w : Word T), (c f).val w =
      if w (left (s f).1) = (s f).2.1 ∧ w (right (s f).1) = (s f).2.2 then 1 else 0)
    (target : ∀ f, D M (c f) = a f) : Sufficient M s a := by
  intro X hr
  rw [realizes_iff_quotient_targets span hr total]
  have he (f : F) : (∑ i, (c f).val (X i)) =
      (transitionCount X (s f).1 (s f).2.1 (s f).2.2 : ℚ) := by
    unfold transitionCount
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [eval]
    cases X i (left (s f).1) <;> cases X i (right (s f).1) <;>
      cases ha : (s f).2.1 <;> cases hb : (s f).2.2 <;> simp
  constructor
  · intro h f
    have hh := h _ (Set.mem_range_self f)
    rw [he, target] at hh
    exact Nat.cast_injective (R := ℚ) hh
  · rintro h _ ⟨f,rfl⟩
    rw [he, target, h]

end
end TemporalFiber.RowDP
