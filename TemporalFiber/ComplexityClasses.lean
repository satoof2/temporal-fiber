module
public import TemporalFiber.Core
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
namespace TemporalFiber.ComplexityClasses
open Fintype
abbrev Code := List Bool

/-- Nonnegative polynomial expressions, including substitution. -/
inductive Poly where
  | const (k : ℕ)
  | size
  | add (a b : Poly)
  | mul (a b : Poly)
  | comp (a b : Poly)

def Poly.eval : Poly → ℕ → ℕ
  | .const k, _ => k
  | .size, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .comp a b, n => a.eval (b.eval n)

theorem Poly.mono (p : Poly) : Monotone p.eval := by
  induction p with
  | const => exact fun _ _ _ => le_rfl
  | size => exact fun _ _ h => h
  | add a b ha hb => exact fun _ _ h => Nat.add_le_add (ha h) (hb h)
  | mul a b ha hb => exact fun _ _ h => Nat.mul_le_mul (ha h) (hb h)
  | comp a b ha hb => exact fun _ _ h => ha (hb h)

def seqCost (t u l : Poly) := t.add (u.comp l)

theorem seq_bound {x y : Code} {l t u : Poly} {a b : ℕ}
    (hl : y.length ≤ l.eval x.length) (ha : a ≤ t.eval x.length)
    (hb : b ≤ u.eval y.length) : a+b ≤ (seqCost t u l).eval x.length :=
  Nat.add_le_add ha (hb.trans (u.mono hl))

def cut {m n : ℕ} (h : m ≤ n) : Word n ≃ Word m × Word (n-m) :=
  let e : Fin n ≃ Fin m ⊕ Fin (n-m) :=
    (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm
  (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

open scoped Classical
noncomputable def hits {n : ℕ} (p : Word n → Prop) := card {w // p w}

theorem padding {m n : ℕ} (h : m ≤ n) (p : Word m → Prop) :
    hits (fun w => p (cut h w).1) = hits p * card (Word (n-m)) := by
  let e : {w // p (cut h w).1} ≃ {v // p v} × Word (n-m) :=
    { toFun := fun w => (⟨(cut h w.val).1, w.property⟩, (cut h w.val).2)
      invFun := fun z => ⟨(cut h).symm (z.1.val,z.2), by simp [z.1.property]⟩
      left_inv := fun w => Subtype.ext ((cut h).symm_apply_apply w.val)
      right_inv := fun z => by
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp }
  exact (card_congr e).trans (card_prod _ _)

abbrev Test (q : Poly) := (x : Code) → Word (q.eval x.length) → Prop

def pull {q l : Poly} {f : Code → Code}
    (hf : ∀ x, (f x).length ≤ l.eval x.length) (p : Test q) : Test (q.comp l) :=
  fun x w => p (f x) (cut (q.mono (hf x)) w).1

/-- External machine interface. map and verify certify a single uniform
program within the stated bit time. Sequential composition assumes direct
handoff. Padded verification charges an extra polynomial for computing
the prefix length, clocking and copying. -/
structure Model where
  map : (Code → Code) → Poly → Prop
  verify : {q : Poly} → Test q → Poly → Prop
  seq : ∀ {f g t u l}, map f t → map g u →
    (∀ x, (f x).length ≤ l.eval x.length) → map (g ∘ f) (seqCost t u l)
  pad : ∀ {f t q u l} {p : Test q}, map f t → verify p u →
    ∀ hf : ∀ x, (f x).length ≤ Poly.eval l x.length,
    ∃ extra, verify (pull hf p) ((seqCost t u l).add extra)

structure Reduction (M : Model) (F G : Code → ℕ) where
  f : Code → Code
  len : Poly
  time : Poly
  bound : ∀ x, (f x).length ≤ len.eval x.length
  program : M.map f time
  preserves : ∀ x, F x = G (f x)

variable {M : Model} {F G H : Code → ℕ}

def Reduction.trans (a : Reduction M F G) (b : Reduction M G H) : Reduction M F H :=
  ⟨b.f ∘ a.f, b.len.comp a.len, seqCost a.time b.time a.len,
    fun x => (b.bound _).trans (b.len.mono (a.bound x)),
    M.seq a.program b.program a.bound, fun x => (a.preserves x).trans (b.preserves _)⟩

theorem Reduction.support (a : Reduction M F G) (x : Code) :
    0 < F x ↔ 0 < G (a.f x) := by rw [a.preserves]

def SharpP (M : Model) (F : Code → ℕ) :=
  ∃ (q t : Poly) (p : Test q), M.verify p t ∧ ∀ x, F x = hits (p x)

def NP (M : Model) (L : Code → Prop) :=
  ∃ F, SharpP M F ∧ ∀ x, L x ↔ 0 < F x

def RP (M : Model) (L : Code → Prop) :=
  ∃ (q t : Poly) (p : Test q), M.verify p t ∧ ∀ x,
    (L x → card (Word (q.eval x.length)) ≤ 2 * hits (p x)) ∧
    (¬L x → hits (p x) = 0)

variable {L : Code → Prop}

theorem RP.np (h : RP M L) : NP M L := by
  obtain ⟨q,t,p,hp,h⟩ := h
  refine ⟨fun x => hits (p x), ⟨q,t,p,hp,fun _ => rfl⟩, fun x => ?_⟩
  change L x ↔ 0 < hits (p x)
  constructor
  · intro hx
    have := (h x).1 hx
    have := Fintype.card_pos (α := Word (q.eval x.length))
    omega
  · exact fun hx => by_contra fun hn => (Nat.ne_of_gt hx) ((h x).2 hn)

theorem RP.preimage (h : RP M L) {f : Code → Code} {t l : Poly}
    (hm : M.map f t) (hf : ∀ x, (f x).length ≤ l.eval x.length) : RP M (L ∘ f) := by
  obtain ⟨q,u,p,hp,h⟩ := h
  obtain ⟨extra,he⟩ := M.pad hm hp hf
  refine ⟨q.comp l, _, pull hf p, he, fun x => ?_⟩
  let b := q.mono (hf x)
  have eq : hits (pull hf p x) = hits (p (f x)) * card (Word _) := padding b _
  rw [eq]
  constructor
  · intro hx
    exact (card_congr (cut b)).le.trans ((card_prod _ _).le.trans
      ((Nat.mul_le_mul_right _ ((h (f x)).1 hx)).trans (Nat.mul_assoc _ _ _).le))
  · intro hx
    rw [(h (f x)).2 hx, Nat.zero_mul]

end TemporalFiber.ComplexityClasses
