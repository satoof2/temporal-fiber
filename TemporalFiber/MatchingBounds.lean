module
public import TemporalFiber.Core
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TemporalFiber.MatchingBounds

structure Input where
  n : ℕ
  X : Fin n → ℕ
  Y : Fin n → ℕ
  Z : Fin n → ℕ
  B : ℕ

namespace Input
variable (D : Input)

def Valid := (∀ i, 0 < D.X i ∧ 0 < D.Y i ∧ 0 < D.Z i) ∧
  Function.Injective (fun p : Fin 3 × Fin D.n =>
    if p.1 = 0 then D.X p.2 else if p.1 = 1 then D.Y p.2 else D.Z p.2)

def total := (∑ i, D.X i) + (∑ i, D.Y i) + ∑ i, D.Z i
abbrev Small := ∀ i, D.X i < D.B ∧ D.Y i < D.B ∧ D.Z i < D.B
def Ready := D.Valid ∧ 2 ≤ D.n ∧ D.total = D.n * D.B ∧ D.Small

/-- Index by the X coordinate, so there is no factor n! from ordering triples. -/
abbrev Sol := {p : Equiv.Perm (Fin D.n) × Equiv.Perm (Fin D.n) //
  ∀ i, D.X i + D.Y (p.1 i) + D.Z (p.2 i) = D.B}

def canonical (x y z : Equiv.Perm (Fin D.n))
    (h : ∀ i, D.X (x i) + D.Y (y i) + D.Z (z i) = D.B) : D.Sol :=
  ⟨(x.symm.trans y, x.symm.trans z), fun i => by simpa using h (x.symm i)⟩

theorem canonical_spec (x y z : Equiv.Perm (Fin D.n))
    (h : ∀ i, D.X (x i) + D.Y (y i) + D.Z (z i) = D.B) (i : Fin D.n) :
    (D.canonical x y z h).val.1 (x i) = y i ∧
    (D.canonical x y z h).val.2 (x i) = z i := by simp [canonical]

theorem necessary (hv : D.Valid) (s : D.Sol) : D.total = D.n * D.B ∧ D.Small := by
  obtain ⟨⟨y,z⟩,h⟩ := s
  change ∀ i, D.X i + D.Y (y i) + D.Z (z i) = D.B at h
  constructor
  · have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
    simpa [total, Finset.sum_add_distrib, Equiv.sum_comp] using e
  intro i
  have aux (j : Fin D.n) :
      D.X j < D.B ∧ D.Y (y j) < D.B ∧ D.Z (z j) < D.B := by
    have := hv.1 j
    have := hv.1 (y j)
    have := hv.1 (z j)
    have := h j
    omega
  exact ⟨(aux i).1, by simpa using (aux (y.symm i)).2.1,
    by simpa using (aux (z.symm i)).2.2⟩

def fixed (a b : ℕ) : Input :=
  ⟨2, fun i => i.val+1, fun i => i.val+3, fun i => if i = 0 then 5 else a, b⟩
abbrev yes := fixed 7 11
abbrev no := fixed 9 12

theorem fixed_ready : yes.Ready ∧ no.Ready := by
  unfold Ready Valid Function.Injective total Small yes no fixed
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide

local instance : NeZero no.n := ⟨by decide⟩
local instance : NeZero yes.n := ⟨by decide⟩
theorem no_empty : IsEmpty no.Sol := by
  refine ⟨?_⟩
  rintro ⟨⟨y,z⟩,h⟩
  have e := h (z.symm 1)
  simp only [Equiv.apply_symm_apply] at e
  change (z.symm 1).val + 1 + ((y (z.symm 1)).val + 3) + 9 = 12 at e
  omega


def witness : yes.Sol :=
  ⟨(Equiv.refl _, Equiv.swap 0 1), by change ∀ i : Fin 2, _; decide⟩

theorem unique_yes (s : yes.Sol) : s = witness := by
  obtain ⟨⟨y,z⟩,h⟩ := s
  change Equiv.Perm (Fin 2) at y z
  have e := h 0
  change 0+1 + ((y 0).val + 3) + (if z 0 = 0 then 5 else 7) = 11 at e
  have y0 : y 0 = 0 := by split at e <;> omega
  have z0 : z 0 = 1 := by split at e <;> omega
  have y1 := y.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
  have z1 := z.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
  rw [y0] at y1
  rw [z0] at z1
  apply Subtype.ext
  apply Prod.ext
  · change y = Equiv.refl _
    ext i
    fin_cases i <;> simp <;> omega
  · change z = Equiv.swap 0 1
    apply Equiv.ext
    intro i
    fin_cases i
    · exact z0
    · change z 1 = 0
      omega

theorem tiny (hn : D.n < 2) (he : D.total = D.n * D.B) :
    ∃ s : D.Sol, ∀ t : D.Sol, t = s := by
  have : Subsingleton (Fin D.n) := ⟨fun a b => by omega⟩
  have eq (i : Fin D.n) : D.X i + D.Y i + D.Z i = D.B := by
    have one : D.n = 1 := by have := i.isLt; omega
    have univ : Finset.univ = ({i} : Finset (Fin D.n)) := by
      ext j
      simp [Subsingleton.elim j i]
    unfold total at he
    simp only [univ, Finset.sum_singleton] at he
    rw [one, one_mul] at he
    exact he
  refine ⟨⟨(Equiv.refl _, Equiv.refl _),eq⟩,fun t => ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Equiv.ext <;> intro i <;> exact Subsingleton.elim _ _

def normalize : Input :=
  if D.total = D.n * D.B ∧ D.Small then if D.n < 2 then yes else D else no


theorem ready (hv : D.Valid) : D.normalize.Ready := by
  unfold normalize
  split
  next h =>
    split
    · exact fixed_ready.1
    next hn => exact ⟨hv,by omega,h⟩
  · exact fixed_ready.2

def transport (hv : D.Valid) : D.Sol ≃ D.normalize.Sol := by
  unfold normalize
  split
  next h =>
    split
    next hn =>
      have sub : Subsingleton (Fin D.n) := ⟨fun a b => by omega⟩
      have ok : ∀ i, D.X i + D.Y i + D.Z i = D.B := by
        obtain ⟨t,_⟩ := D.tiny hn h.1
        intro i
        have eq := t.property i
        rwa [Subsingleton.elim (t.val.1 i) i, Subsingleton.elim (t.val.2 i) i] at eq
      let s : D.Sol := ⟨(Equiv.refl _,Equiv.refl _),ok⟩
      exact ⟨fun _ => witness, fun _ => s,
        fun t => by
          obtain ⟨a,ha⟩ := D.tiny hn h.1
          exact (ha s).trans (ha t).symm, fun t => (unique_yes t).symm⟩
    · exact Equiv.refl _
  next h =>
    have : IsEmpty D.Sol := ⟨fun s => h (D.necessary hv s)⟩
    have := no_empty
    exact ⟨fun s => (h (D.necessary hv s)).elim, fun t => (no_empty.false t).elim, fun s => (h (D.necessary hv s)).elim, fun t => (no_empty.false t).elim⟩

def M := 4*D.B+1
def length := 3*D.n*D.M + (∑ i, D.Y i) + ∑ i, D.Z i

theorem length_lt (h : D.Ready) : D.length < D.n * (3*D.M+2*D.B) := by
  obtain ⟨_,hn,_,hs⟩ := h
  have : Nonempty (Fin D.n) := ⟨⟨0,by omega⟩⟩
  have aux (f : Fin D.n → ℕ) (hf : ∀ i, f i < D.B) :
      ∑ i, f i < D.n * D.B := by
    simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => hf i)
  have hy := aux D.Y (fun i => (hs i).2.1)
  have hz := aux D.Z (fun i => (hs i).2.2)
  unfold length
  rw [show D.n * (3*D.M+2*D.B) = 3*D.n*D.M + D.n*D.B + D.n*D.B by ring]
  omega

theorem count (hv : D.Valid) : Nat.card D.Sol = Nat.card D.normalize.Sol :=
  Nat.card_congr (D.transport hv)

theorem nondivisible (h : ¬ D.n ∣ D.total) : D.normalize = no := by
  have e : D.total ≠ D.n * D.B := fun he => h ⟨D.B,he⟩
  simp [normalize,e]

theorem oversized (h : ¬ D.Small) : D.normalize = no := by simp [normalize,h]

theorem known_yes (hv : D.Valid) (s : D.Sol) (hn : D.n < 2) :
    D.normalize = yes := by simp [normalize, D.necessary hv s, hn]

theorem known_regular (hv : D.Valid) (s : D.Sol) (hn : 2 ≤ D.n) :
    D.normalize = D := by simp [normalize, D.necessary hv s, Nat.not_lt.mpr hn]

/-- Substitute any polynomial envelopes for the original row count and target.
The constants also cover both fixed instances. -/
def cap (p q : ℕ) := (p+2) * (3*(4*(q+12)+1)+2*(q+12))

theorem expanded {p q : ℕ} (hv : D.Valid) (hp : D.n ≤ p) (hq : D.B ≤ q) :
    D.normalize.length < cap p q ∧
    D.normalize.n * D.normalize.length ≤ (p+2)*cap p q ∧
    D.normalize.length.size ≤ cap p q ∧
    (D.normalize.n * D.normalize.length).size ≤ (p+2)*cap p q := by
  have e : D.normalize.n ≤ p+2 ∧ D.normalize.B ≤ q+12 := by
    unfold normalize
    split_ifs <;> first | exact ⟨by omega,by omega⟩ | simp [yes,no,fixed]
  have ht : D.normalize.length < cap p q := by
    apply lt_of_lt_of_le (D.normalize.length_lt (D.ready hv))
    apply Nat.mul_le_mul e.1
    unfold M
    have := e.2
    omega
  have hw {x k : ℕ} (h : x ≤ k) : x.size ≤ k :=
    Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)
  have ha := Nat.mul_le_mul e.1 ht.le
  exact ⟨ht,ha,hw ht.le,hw ha⟩


/-- Forward mapping of a supplied witness needs no search. -/
def forward (hv : D.Valid) (s : D.Sol) : D.normalize.Sol := D.transport hv s

end Input
end TemporalFiber.MatchingBounds
