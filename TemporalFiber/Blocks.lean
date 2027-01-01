module
public import TemporalFiber.Transitions
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace TemporalFiber.Blocks
variable {T n q : ℕ} {X : Panel n T} {M : Margins n T}

def flat (A : Margins n T) (t : Boundary T) :=
  A.c (left t) = A.d t ∧ A.c (right t) = A.d t

theorem adjacent (h : realizes X M) (t : Boundary T) :
    flat M t ↔ ∀ i, X i (left t) = X i (right t) := by
  constructor
  · rintro ⟨hl, hr⟩ i
    obtain ⟨_, a, b, _⟩ := h.transition_sums t
    have z : transitionCount X t true false = 0 := by omega
    have w : transitionCount X t false true = 0 := by omega
    unfold transitionCount at z w
    have u := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z i (Finset.mem_univ i)
    have v := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp w i (Finset.mem_univ i)
    cases e : X i (left t) <;> cases f : X i (right t) <;> simp_all
  · intro he
    unfold flat
    simp only [← h.2.1, ← h.2.2, he, Bool.and_self, and_self]

/-- Ordered nonempty blocks. -/
structure Layout (T q : ℕ) where
  block : Fin T → Fin q
  mono : Monotone block
  onto : Function.Surjective block

variable (L : Layout T q)

def len (j : Fin q) := (Finset.univ.filter fun t => L.block t = j).card

theorem positive (j : Fin q) : 0 < len L j := by
  obtain ⟨t, ht⟩ := L.onto j
  exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

def weighted (l : Fin q → ℕ) (w : Word q) := ∑ j, l j * (w j).toNat

def expand (Y : Panel n q) : Panel n T := fun i t => Y i (L.block t)

theorem weight_expand (Y : Panel n q) (i : Fin n) :
    weight (expand L Y i) = weighted (len L) (Y i) := by
  unfold weight expand weighted len
  rw [← Finset.sum_fiberwise_of_maps_to (g := L.block) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

def compatible (A : Margins n T) :=
  ∀ t, L.block (left t) = L.block (right t) → flat A t

theorem constant (hc : compatible L M) (h : realizes X M) (i : Fin n)
    (s t : Fin T) (he : L.block s = L.block t) : X i s = X i t := by
  suffices aux : ∀ a b : Fin T, a ≤ b → L.block a = L.block b → X i a = X i b by
    rcases le_total s t with le | le
    · exact aux s t le he
    · exact (aux t s le he.symm).symm
  cases T
  · exact Fin.elim0 s
  intro a b hab eq
  induction b using Fin.induction with
  | zero => rw [show a = 0 by exact le_antisymm hab (Fin.zero_le _)]
  | succ b ih =>
    by_cases e : a = b.succ
    · rw [e]
    have le : a ≤ b.castSucc := by exact Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hab e)
    have mid : L.block a = L.block b.castSucc :=
      le_antisymm (L.mono le) (eq.symm ▸ L.mono (Fin.castSucc_le_succ b))
    have ht := (adjacent h ⟨b.val, by omega⟩).mp
    exact (ih le mid).trans (ht (hc _ (mid.symm.trans eq)) i)


def compressed (C : Margins n q) (Y : Panel n q) : Prop :=
  (∀ i, weighted (len L) (Y i) = C.r i) ∧
  (∀ j, ∑ i, (Y i j).toNat = C.c j) ∧
  (∀ j : Boundary q, ∑ i, (Y i (left j) && Y i (right j)).toNat = C.d j)

structure Matches (A : Margins n T) (C : Margins n q) : Prop where
  rows : A.r = C.r
  cols : ∀ t, A.c t = C.c (L.block t)
  inside : compatible L A
  cross : ∀ t : Boundary T, L.block (left t) ≠ L.block (right t) →
    ∃ j : Boundary q, L.block (left t) = left j ∧ L.block (right t) = right j ∧ A.d t = C.d j
  covers : ∀ j : Boundary q, ∃ t : Boundary T,
    L.block (left t) = left j ∧ L.block (right t) = right j ∧ A.d t = C.d j

variable {C : Margins n q}

theorem expand_iff (hm : Matches L M C) (Y : Panel n q) :
    realizes (expand L Y) M ↔ compressed L C Y := by
  unfold realizes compressed
  simp only [weight_expand, hm.rows]
  apply and_congr_right
  intro _
  unfold expand
  constructor
  · rintro ⟨c,d⟩
    constructor
    · intro j
      obtain ⟨t,rfl⟩ := L.onto j
      exact (c t).trans (hm.cols t)
    · intro j
      obtain ⟨t,a,b,e⟩ := hm.covers j
      rw [← a, ← b, ← e]
      exact d t
  · rintro ⟨c,d⟩
    constructor
    · intro t
      rw [c, hm.cols]
    · intro t
      by_cases h : L.block (left t) = L.block (right t)
      · simp only [← (hm.inside t h).1, hm.cols, h, Bool.and_self, c]
      obtain ⟨j,a,b,e⟩ := hm.cross t h
      rw [a,b,e]
      exact d j

noncomputable def contract (P : Panel n T) : Panel n q :=
  fun i j => P i (L.onto j).choose

noncomputable def fiberEquiv (hm : Matches L M C) :
    {Y // compressed L C Y} ≃ {P // realizes P M} := by
  have inv (P : Panel n T) (hp : realizes P M) : expand L (contract L P) = P := by
    funext i t
    exact constant L hm.inside hp i _ t (L.onto (L.block t)).choose_spec
  exact {
    toFun := fun Y => ⟨expand L Y.val, (expand_iff L hm _).mpr Y.property⟩
    invFun := fun P => ⟨contract L P.val, (expand_iff L hm _).mp
      (by rw [inv P.val P.property]; exact P.property)⟩
    left_inv := by
      intro Y
      apply Subtype.ext
      funext i j
      change Y.val i (L.block (L.onto j).choose) = Y.val i j
      rw [(L.onto j).choose_spec]
    right_inv := fun P => Subtype.ext (inv P.val P.property) }

end TemporalFiber.Blocks
