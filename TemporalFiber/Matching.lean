module
public import TemporalFiber.Blocks
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
namespace TemporalFiber.Matching
open Finset Blocks

variable {n : ℕ}

/-- Two distinct translates cannot both equal the same n-element set. -/
theorem forbidden (X Y Z : Fin n → ℕ) (B : ℕ) (hn : 2 ≤ n)
    (hy : Function.Injective Y) (hz : Function.Injective Z) :
    ∃ y z, ∀ i, X i + Y y + Z z ≠ B := by
  by_contra! h
  choose f hf using h
  have onto (z : Fin n) : Function.Surjective (fun y => f y z) := by
    apply Finite.surjective_of_injective
    intro a b e
    change f a z = f b z at e
    have ha := hf a z
    rw [e] at ha
    have hb := hf b z
    exact hy (by omega)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have le (u v : Fin n) : Z u ≤ Z v := by
    obtain ⟨y,_,hm⟩ := exists_max_image univ Y ⟨a, mem_univ _⟩
    obtain ⟨w,hw⟩ := onto v (f y u)
    change f w v = f y u at hw
    have e := hf w v
    rw [hw] at e
    have := hm w (mem_univ _)
    have := hf y u
    omega
  have := congrArg Fin.val (hz (le_antisymm (le a b) (le b a)))
  contradiction

def lo (i : Fin n) : Fin (n+n) := i.castAdd n
def hi (i : Fin n) : Fin (n+n) := i.natAdd n

structure Data (n : ℕ) where
  B : ℕ
  X : Fin n → ℕ
  Y : Fin n → ℕ
  Z : Fin n → ℕ
  small : ∀ i, X i < B ∧ Y i < B ∧ Z i < B
  join : ∀ i j k, j.val + 1 = n → k.val = 0 → X i + Y j + Z k ≠ B

namespace Data
variable (d : Data n)
def M := 4*d.B+1
def target (i : Fin n) := 3*d.M+d.B-d.X i
def size : Fin (n+n) → ℕ := Fin.addCases (fun j => d.M+d.Y j) (fun j => 2*d.M+d.Z j)
@[simp] theorem size_lo (j : Fin n) : d.size (lo j) = d.M+d.Y j := by simp [size, lo]
@[simp] theorem size_hi (j : Fin n) : d.size (hi j) = 2*d.M+d.Z j := by simp only [size, hi, Fin.addCases_right]

theorem shorter (i : Fin n) (j : Fin (n+n)) : d.size j < d.target i := by
  have := d.small i
  induction j using Fin.addCases with
  | left j =>
    rw [show Fin.castAdd n j = lo j from rfl, size_lo]
    have := d.small j
    unfold target M
    omega
  | right j =>
    rw [show Fin.natAdd n j = hi j from rfl, size_hi]
    have := d.small j
    unfold target M
    omega

abbrev Sol := {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
  ∀ i, d.X i + d.Y (p.1 i) + d.Z (p.2 i) = d.B}

def supp (w : Word (n+n)) := univ.filter fun j => w j = true

theorem supp_card (w : Word (n+n)) : (supp w).card = ∑ j, (w j).toNat := by
  simp only [supp, Finset.card_filter]
  apply sum_congr rfl
  intro j _
  cases w j <;> simp

theorem supp_sum (w : Word (n+n)) :
    ∑ j ∈ supp w, d.size j = weighted d.size w := by
  rw [supp, sum_filter]
  apply sum_congr rfl
  intro j _
  cases w j <;> simp

theorem two (P : Panel n (n+n)) (hr : ∀ i, weighted d.size (P i) = d.target i)
    (hc : ∀ j, ∑ i, (P i j).toNat = 1) (i : Fin n) : (supp (P i)).card = 2 := by
  have lb (k : Fin n) : 2 ≤ (supp (P k)).card := by
    have e := (d.supp_sum (P k)).trans (hr k)
    by_contra! h
    have h1 : (supp (P k)).card ≤ 1 := by omega
    have : Nonempty (Fin (n+n)) := ⟨lo k⟩
    obtain ⟨j,hj⟩ := card_le_one_iff_subset_singleton.mp h1
    have hh := sum_le_sum_of_subset hj (f := d.size)
    rw [sum_singleton, e] at hh
    exact (d.shorter k j).not_ge hh
  have total : ∑ k, (supp (P k)).card = ∑ _ : Fin n, 2 := by
    simp only [supp_card]
    rw [sum_comm]
    simp [hc, Nat.mul_two]
  by_contra h
  exact (sum_lt_sum (fun k _ => lb k) ⟨i,mem_univ _,lt_of_le_of_ne (lb i) (Ne.symm h)⟩).ne total.symm


theorem pair (w : Word (n+n)) (i : Fin n) (ht : (supp w).card = 2)
    (hr : weighted d.size w = d.target i) :
    ∃ j k, supp w = {lo j, hi k} ∧ d.X i + d.Y j + d.Z k = d.B := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp ht
  have h := (d.supp_sum w).trans hr
  rw [he, sum_pair hab] at h
  have := d.small i
  have split' (v : Fin (n+n)) : (∃ j, v = lo j) ∨ (∃ k, v = hi k) := by
    induction v using Fin.addCases with
    | left j => exact .inl ⟨j,rfl⟩
    | right k => exact .inr ⟨k,rfl⟩
  rcases split' a with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    rcases split' b with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    simp only [size_lo, size_hi, target, M] at h <;>
    have hj := d.small j <;> have hk := d.small k
  · omega
  · exact ⟨j,k,he,by omega⟩
  · exact ⟨k,j,he.trans (pair_comm _ _),by omega⟩
  · omega

theorem column_unique {P : Panel n (n+n)} (hc : ∀ j, ∑ i, (P i j).toNat = 1)
    {a b : Fin n} {j : Fin (n+n)} (ha : j ∈ supp (P a)) (hb : j ∈ supp (P b)) : a = b := by
  by_contra h
  have e := sum_le_sum_of_subset (f := fun i => (P i j).toNat)
    (subset_univ ({a,b} : Finset _))
  rw [sum_pair h, (mem_filter.mp ha).2, (mem_filter.mp hb).2, hc] at e
  contradiction

def encode (s : d.Sol) : Panel n (n+n) := fun i j =>
  decide (j = lo (s.val.1 i) ∨ j = hi (s.val.2 i))

theorem encode_supp (s : d.Sol) (i : Fin n) :
    supp (d.encode s i) = {lo (s.val.1 i), hi (s.val.2 i)} := by
  ext
  simp [supp, encode]

theorem distinct (j k : Fin n) : lo j ≠ hi k := by
  intro h
  have e : j.val = n + k.val := congrArg Fin.val h
  omega

theorem decode_exists (P : Panel n (n+n)) (hr : ∀ i, weighted d.size (P i) = d.target i)
    (hc : ∀ j, ∑ i, (P i j).toNat = 1) : ∃ s : d.Sol, d.encode s = P := by
  choose y z hz using fun i => d.pair (P i) i (d.two P hr hc i) (hr i)
  have iy : Function.Injective y := by
    intro a b e
    apply column_unique hc (j := lo (y a)) <;> simp [(hz _).1, e]
  have iz : Function.Injective z := by
    intro a b e
    apply column_unique hc (j := hi (z a)) <;> simp [(hz _).1, e]
  let s : d.Sol := ⟨(Equiv.ofBijective y ⟨iy,Finite.surjective_of_injective iy⟩,
    Equiv.ofBijective z ⟨iz,Finite.surjective_of_injective iz⟩), fun i => (hz i).2⟩
  refine ⟨s, ?_⟩
  funext i j
  have h := (d.encode_supp s i).trans (hz i).1.symm
  have h' : j ∈ supp (d.encode s i) ↔ j ∈ supp (P i) := by rw [h]
  apply Bool.eq_iff_iff.mpr
  simpa [supp] using h'


@[simp] theorem lo_eq (a b : Fin n) : lo a = lo b ↔ a = b := by
  exact ⟨fun h => Fin.ext (congrArg (fun i : Fin (n+n) => i.val) h), congrArg lo⟩

@[simp] theorem hi_eq (a b : Fin n) : hi a = hi b ↔ a = b := by
  constructor
  · intro h
    have e : n + a.val = n + b.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel e)
  · exact congrArg hi

theorem encode_inj : Function.Injective d.encode := by
  intro s t e
  have h (i : Fin n) := ((d.encode_supp s i).symm.trans
    (congrArg (fun P : Panel n (n+n) => supp (P i)) e)).trans (d.encode_supp t i)
  apply Subtype.ext
  apply Prod.ext
  · ext i : 1
    have hm := (h i) ▸ (show lo (s.val.1 i) ∈ ({lo (s.val.1 i),hi (s.val.2 i)} :
      Finset _) by simp)
    simpa [distinct] using hm
  · ext i : 1
    have hm : hi (s.val.2 i) ∈ ({lo (t.val.1 i),hi (t.val.2 i)} : Finset _) := by
      rw [← h i]; simp
    simpa [fun a b => (distinct a b).symm] using hm

def compressedMargins : Margins n (n+n) := ⟨d.target, fun _ => 1, fun _ => 0⟩

theorem perm_col (p : Equiv.Perm (Fin n)) (a : Fin n) :
    ∑ x, (decide (a = p x)).toNat = 1 := by
  rw [sum_eq_single (p.symm a)]
  · simp
  · intro b _ hb
    have e : a ≠ p b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [e]
  · simp

theorem encode_cols (s : d.Sol) (j : Fin (n+n)) :
    ∑ i, (d.encode s i j).toNat = 1 := by
  induction j using Fin.addCases with
  | left a =>
    change ∑ i, (d.encode s i (lo a)).toNat = 1
    simp [encode, distinct, perm_col]
  | right a =>
    change ∑ i, (d.encode s i (hi a)).toNat = 1
    simp [encode, fun u v => (distinct u v).symm, perm_col]

theorem encode_cross (s : d.Sol) (j : Boundary (n+n)) (i : Fin n) :
    (d.encode s i (left j) && d.encode s i (right j)) = false := by
  by_contra! h
  have e := Bool.eq_true_of_not_eq_false h
  simp only [Bool.and_eq_true, encode, decide_eq_true_eq] at e
  have hj := d.join i (s.val.1 i) (s.val.2 i)
  have hs := s.property i
  rcases e with ⟨a|a,b|b⟩ <;>
    replace a := congrArg Fin.val a <;> replace b := congrArg Fin.val b <;>
    simp only [left,right,lo,hi,Fin.val_castAdd,Fin.val_natAdd] at a b
  · omega
  · exact hj (by omega) (by omega) hs
  · omega
  · omega

variable {T : ℕ} (L : Layout T (n+n))

theorem encode_ok (hl : len L = d.size) (s : d.Sol) :
    compressed L d.compressedMargins (d.encode s) := by
  refine ⟨fun i => ?_, d.encode_cols s, fun j => ?_⟩
  · rw [hl, ← supp_sum, encode_supp, sum_pair (distinct _ _), size_lo, size_hi]
    change _ = d.target i
    have := s.property i
    unfold target
    omega
  · simp [encode_cross, compressedMargins]

noncomputable def bijection {A : Margins n T} (hl : len L = d.size)
    (hm : Matches L A d.compressedMargins) : d.Sol ≃ {P // realizes P A} :=
  (Equiv.ofBijective (fun s => (⟨d.encode s,d.encode_ok L hl s⟩ :
      {P // compressed L d.compressedMargins P})) (by
    constructor
    · exact fun _ _ e => d.encode_inj (congrArg Subtype.val e)
    · intro P
      have hr := P.property.1
      rw [hl] at hr
      obtain ⟨s,h⟩ := d.decode_exists P.val hr P.property.2.1
      exact ⟨s,Subtype.ext h⟩)).trans (fiberEquiv L hm)


theorem forward {A : Margins n T} (hl : len L = d.size)
    (hm : Matches L A d.compressedMargins) (s : d.Sol) :
    (d.bijection L hl hm s).val = expand L (d.encode s) := rfl

section Construction
variable {q : ℕ} (f : Fin q → ℕ)

def startAt (j : Fin q) := ∑ i ∈ univ.filter (fun i => i < j), f i

theorem start_eq (j : Fin q) :
    startAt f j = ∑ i : Fin j.val, f (Fin.castLE j.isLt.le i) := by
  symm
  apply sum_bij (fun i _ => Fin.castLE j.isLt.le i)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · intro a _ b _ h
    exact Fin.ext (congrArg (fun k : Fin q => k.val) h)
  · intro k hk
    exact ⟨⟨k.val,(mem_filter.mp hk).2⟩,mem_univ _,rfl⟩
  · intros; rfl

theorem precedes (a b : (j : Fin q) × Fin (f j)) (h : a.1 < b.1) :
    finSigmaFinEquiv a < finSigmaFinEquiv b := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, ← start_eq, ← start_eq]
  have e : startAt f a.1 + f a.1 ≤ startAt f b.1 := by
    unfold startAt
    rw [Nat.add_comm, ← sum_insert (by simp : a.1 ∉ univ.filter (fun i => i < a.1))]
    apply sum_le_sum_of_subset
    intro i hi
    simp at hi ⊢
    rcases hi with rfl | hi
    · exact h
    · exact lt_trans hi h
  have := a.2.isLt
  omega

def layout (hp : ∀ i, 0 < f i) : Layout (∑ i, f i) q where
  block t := (finSigmaFinEquiv.symm t).1
  mono := by
    intro x y h
    by_contra! hn
    have e := precedes f (finSigmaFinEquiv.symm y) (finSigmaFinEquiv.symm x) hn
    simp at e
    exact h.not_gt e
  onto j := ⟨finSigmaFinEquiv ⟨j,⟨0,hp j⟩⟩, by simp⟩

theorem layout_len (hp : ∀ i, 0 < f i) : len (layout f hp) = f := by
  funext j
  unfold len
  rw [← Fintype.card_fin (f j)]
  rw [← card_univ]
  symm
  apply card_bij (fun k _ => finSigmaFinEquiv (n := f) ⟨j,k⟩)
  · intro i _
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [layout]⟩
  · intro a _ b _ h
    simpa using h
  · intro t ht
    obtain ⟨⟨k,i⟩,rfl⟩ := (finSigmaFinEquiv (n := f)).surjective t
    replace ht := (mem_filter.mp ht).2
    simp [layout] at ht
    subst k
    exact ⟨i,mem_univ _,rfl⟩

end Construction


def margins : Margins n T :=
  ⟨d.target,fun _ => 1,fun t => if L.block (left t) = L.block (right t) then 1 else 0⟩

theorem consecutive (t : Boundary T) (h : L.block (left t) ≠ L.block (right t)) :
    (L.block (left t)).val + 1 = (L.block (right t)).val := by
  have lt := lt_of_le_of_ne (L.mono (show left t ≤ right t by simp [left,right])) h
  let j : Fin (n+n) := ⟨(L.block (left t)).val + 1,by omega⟩
  obtain ⟨u,hu⟩ := L.onto j
  have hl : left t < u := by
    by_contra! hn
    have := L.mono hn
    rw [hu] at this
    exact (Nat.lt_irrefl _ (show (L.block (left t)).val < _ from this))
  have e := L.mono (show right t ≤ u from hl)
  rw [hu] at e
  change (L.block (right t)).val ≤ (L.block (left t)).val + 1 at e
  omega

theorem matches_layout : Matches L (d.margins L) d.compressedMargins := by
  refine ⟨rfl,fun _ => rfl,?_,?_,?_⟩
  · intro t e
    simp [flat,margins,e]
  · intro t e
    have h := consecutive L t e
    exact ⟨⟨(L.block (left t)).val,by omega⟩, rfl, Fin.ext h.symm,
      by simp [margins, compressedMargins, e]⟩
  · intro j
    obtain ⟨u,hu⟩ := L.onto (right j)
    obtain ⟨v,hv⟩ := L.onto (left j)
    obtain ⟨b,hb,hmin⟩ := exists_min_image
      (univ.filter fun t => L.block t = right j) Fin.val
      ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    have eb := (mem_filter.mp hb).2
    have vb : v < b := by
      by_contra! hn
      have := L.mono hn
      rw [eb,hv] at this
      simp [left,right] at this
    let t : Boundary T := ⟨b.val-1,by omega⟩
    have et : right t = b := Fin.ext (by simp [right,t]; omega)
    have er : L.block (right t) = right j := et ▸ eb
    have ne : L.block (left t) ≠ L.block (right t) := by
      intro e
      have hh := hmin (left t) (mem_filter.mpr ⟨mem_univ _,e.trans er⟩)
      simp [left,t] at hh
      omega
    have h := consecutive L t ne
    rw [er] at h
    exact ⟨t,Fin.ext (Nat.succ.inj h),er,by simp [margins,compressedMargins,ne]⟩

theorem positive (j : Fin (n+n)) : 0 < d.size j := by
  induction j using Fin.addCases with
  | left i => change 0 < d.size (lo i); rw [size_lo]; unfold M; omega
  | right i => change 0 < d.size (hi i); rw [size_hi]; unfold M; omega

def blocks := layout d.size d.positive
def output := d.margins d.blocks

noncomputable def panelEquiv : d.Sol ≃ {P // realizes P d.output} :=
  d.bijection d.blocks (layout_len _ _) (d.matches_layout _)

def known (s : d.Sol) := expand d.blocks (d.encode s)

theorem known_valid (s : d.Sol) : realizes (d.known s) d.output :=
  (d.panelEquiv s).property


theorem size_injective (hy : Function.Injective d.Y) (hz : Function.Injective d.Z) :
    Function.Injective d.size := by
  have dis (a b : Fin n) : d.size (lo a) ≠ d.size (hi b) := by
    rw [size_lo,size_hi]
    have := d.small a
    unfold M
    omega
  intro a b
  induction a using Fin.addCases <;> induction b using Fin.addCases
  · intro e
    rename_i j k
    change d.size (lo j) = d.size (lo k) at e
    rw [size_lo,size_lo] at e
    exact congrArg lo (hy (Nat.add_left_cancel e))
  · exact fun e => False.elim (dis _ _ e)
  · exact fun e => False.elim (dis _ _ e.symm)
  · intro e
    rename_i j k
    change d.size (hi j) = d.size (hi k) at e
    rw [size_hi,size_hi] at e
    exact congrArg hi (hz (Nat.add_left_cancel e))

theorem target_injective (hx : Function.Injective d.X) : Function.Injective d.target := by
  intro a b h
  have := d.small a
  have := d.small b
  unfold target at h
  apply hx
  omega

/-- The two swaps are fixed once per input, independently of the solution. -/
theorem order_exists (X Y Z : Fin n → ℕ) (B : ℕ) (hn : 2 ≤ n)
    (hy : Function.Injective Y) (hz : Function.Injective Z) :
    ∃ p q : Equiv.Perm (Fin n), ∀ (i j k : Fin n), j.val+1 = n → k.val = 0 →
      X i + Y (p j) + Z (q k) ≠ B := by
  obtain ⟨y,z,h⟩ := forbidden X Y Z B hn hy hz
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨0, by omega⟩
  refine ⟨Equiv.swap a y, Equiv.swap b z, ?_⟩
  intro i j k hj hk
  have ej : j = a := Fin.ext (by change j.val = n-1; omega)
  have ek : k = b := Fin.ext hk
  simpa [ej,ek] using h i

abbrev Original (X Y Z : Fin n → ℕ) (B : ℕ) :=
  {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
    ∀ i, X i + Y (p.1 i) + Z (p.2 i) = B}

def ordered (X Y Z : Fin n → ℕ) (B : ℕ) (p q : Equiv.Perm (Fin n))
    (hs : ∀ i, X i < B ∧ Y i < B ∧ Z i < B)
    (hj : ∀ (i j k : Fin n), j.val+1 = n → k.val = 0 →
      X i + Y (p j) + Z (q k) ≠ B) : Data n :=
  ⟨B,X,Y ∘ p,Z ∘ q,fun i => ⟨(hs i).1,(hs (p i)).2.1,(hs (q i)).2.2⟩,hj⟩

def reindex (X Y Z : Fin n → ℕ) (B : ℕ) (p q : Equiv.Perm (Fin n))
    (hs : ∀ i, X i < B ∧ Y i < B ∧ Z i < B)
    (hj : ∀ (i j k : Fin n), j.val+1 = n → k.val = 0 →
      X i + Y (p j) + Z (q k) ≠ B) :
    Original X Y Z B ≃ (ordered X Y Z B p q hs hj).Sol where
  toFun s := ⟨(s.val.1.trans p.symm,s.val.2.trans q.symm), by
    intro i
    simpa [ordered] using s.property i⟩
  invFun s := ⟨(s.val.1.trans p,s.val.2.trans q),s.property⟩
  left_inv s := by apply Subtype.ext; ext <;> simp
  right_inv s := by apply Subtype.ext; ext <;> simp

def fixedNo : Data 2 where
  B := 12
  X i := i.val+1
  Y i := i.val+3
  Z i := if i.val = 0 then 9 else 5
  small := by intro i; split <;> omega
  join := by intro i j k _ hk; simp [hk]; omega

theorem fixedNo_empty : IsEmpty {P // realizes P fixedNo.output} := by
  constructor
  intro P
  let s := fixedNo.panelEquiv.symm P
  obtain ⟨i,e⟩ := s.val.2.surjective 0
  have h := s.property i
  rw [e] at h
  simp [fixedNo] at h
  omega


theorem length_eq : ∑ j, d.size j = 3*n*d.M + (∑ i, d.Y i) + ∑ i, d.Z i := by
  rw [Fin.sum_univ_add]
  change (∑ i, d.size (lo i)) + (∑ i, d.size (hi i)) = _
  simp only [size_lo, size_hi, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← Nat.mul_assoc, Nat.mul_comm n 2]
  rw [Nat.mul_assoc 2, Nat.mul_assoc 3]
  omega

theorem target_pos (i : Fin n) : 0 < d.target i :=
  lt_trans (d.positive (lo i)) (d.shorter i (lo i))

end Data
end TemporalFiber.Matching
