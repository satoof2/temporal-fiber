module
public import TemporalFiber.BitBounds
public import TemporalFiber.GreedyRank
public import TemporalFiber.ComplexityClasses
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace TemporalFiber.SelectionCost
open Finset Matrix

variable {I J K : Type} [Fintype K] [DecidableEq K]

theorem minor_bound (A : Matrix K K ℤ) {M : ℕ} (h : ∀ i j, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ (Fintype.card K).factorial * M ^ Fintype.card K := by
  rw [det_apply]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm K, M ^ Fintype.card K := by
      apply sum_le_sum
      intro σ _
      rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_prod]
      simpa using (prod_le_prod (s := univ) (f := fun i => (A (σ i) i).natAbs)
        (g := fun _ => M) (fun i _ => h (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

variable (A : Matrix I J ℤ) (r : K → I) (c : K → J)

def extend {α : Type} (f : K → α) (x : α) : K ⊕ Unit → α :=
  Sum.elim f (fun _ => x)

def pivotDet := (A.submatrix r c).det
def border (i : I) (j : J) := pivotDet A (extend r i) (extend c j)

/-- Integer row combination certificate. The scale need not be stored. -/
def Represents (i : I) (d : ℤ) (v : J → ℤ) :=
  ∃ a : K → ℤ, ∀ j, v j = d * A i j + ∑ k, a k * A (r k) j

theorem bordered {i : I} {d : ℤ} {v : J → ℤ}
    (h : Represents A r i d v) (hz : ∀ k, v (c k) = 0) (j : J) :
    pivotDet A r c * v j = d * border A r c i j := by
  obtain ⟨a,ha⟩ := h
  let B := A.submatrix (extend r i) (extend c j)
  let w := extend a d
  let L : Matrix K Unit ℤ := Matrix.of fun k _ => A (r k) j
  let D : Matrix Unit Unit ℤ := Matrix.of fun _ _ => v j
  have he : B.updateRow (.inr ()) (∑ k, w k • B k) =
      fromBlocks (A.submatrix r c) L 0 D := by
    ext x y
    rcases x with k|⟨⟩
    · cases y <;> simp [B,extend,L]
    · have hh (y : K ⊕ Unit) : (∑ k, w k • B k) y = v (extend c j y) := by
        rw [ha, Fintype.sum_sum_type]
        simp [B,w,extend,add_comm]
      rcases y with l|⟨⟩
      · rw [updateRow_self,hh]
        exact hz l
      · rw [updateRow_self,hh]; rfl
  have e := congrArg Matrix.det he
  rw [det_updateRow_sum, det_fromBlocks_zero₂₁, det_unique D,smul_eq_mul] at e
  exact e.symm


variable {A r c} {R : Matrix I J ℤ}

/-- Fraction-free elimination on arbitrary ordered pivot tuples. -/
structure Stage (A : Matrix I J ℤ) (r : K → I) (c : K → J) (R : Matrix I J ℤ) : Prop where
  regular : pivotDet A r c ≠ 0
  zeros : ∀ i k, R i (c k) = 0
  cert : ∃ s : ℤ, s ≠ 0 ∧ ∀ i, Represents A r i (s * pivotDet A r c) (fun j => s * R i j)

theorem initial (A : Matrix I J ℤ) : Stage A (Fin.elim0 : Fin 0 → I) Fin.elim0 A := by
  refine ⟨by simp [pivotDet], fun _ k => Fin.elim0 k, 1, one_ne_zero, ?_⟩
  intro i
  exact ⟨fun _ => 0,fun j => by simp [pivotDet]⟩

theorem Stage.entry (h : Stage A r c R) (i : I) (j : J) :
    R i j = border A r c i j := by
  obtain ⟨s,hs,hrep⟩ := h.cert
  have e := bordered A r c (hrep i) (fun k => by simp [h.zeros]) j
  apply mul_left_cancel₀ (mul_ne_zero hs h.regular)
  rw [← e]
  ring

def cross (R : Matrix I J ℤ) (p : I) (q : J) : Matrix I J ℤ :=
  Matrix.of fun i j => R p q * R i j - R i q * R p j

def update (R : Matrix I J ℤ) (p : I) (q : J) (d : ℤ) : Matrix I J ℤ :=
  Matrix.of fun i j => cross R p q i j / d

theorem Stage.advance (h : Stage A r c R) (p : I) (q : J) (hp : R p q ≠ 0) :
    (∀ i j, cross R p q i j = pivotDet A r c *
      border A (extend r p) (extend c q) i j) ∧
    Stage A (extend r p) (extend c q) (update R p q (pivotDet A r c)) := by
  obtain ⟨s,hs,hrep⟩ := h.cert
  let d := pivotDet A r c
  have hd : d ≠ 0 := h.regular
  have he : pivotDet A (extend r p) (extend c q) = R p q := (h.entry p q).symm
  have hz (i : I) (k : K ⊕ Unit) : cross R p q i (extend c q k) = 0 := by
    rcases k with k|⟨⟩
    · simp [cross,extend,h.zeros]
    · simp [cross,extend,mul_comm]
  have hr (i : I) : Represents A (extend r p) i (s*d*R p q)
      (fun j => s * cross R p q i j) := by
    obtain ⟨a,ha⟩ := hrep i
    obtain ⟨b,hb⟩ := hrep p
    refine ⟨extend (fun k => R p q * a k - R i q * b k) (-(R i q * (s*d))), ?_⟩
    intro j
    rw [Fintype.sum_sum_type]
    simp only [extend,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,sub_mul,
      sum_sub_distrib,mul_assoc,← mul_sum,cross,of_apply]
    have h₁ := ha j
    have h₂ := hb j
    unfold d
    linear_combination R p q * h₁ - R i q * h₂
  have exactDiv (i : I) (j : J) : cross R p q i j = d *
      border A (extend r p) (extend c q) i j := by
    have e := bordered A (extend r p) (extend c q) (hr i) (fun k => by simp [hz]) j
    rw [he] at e
    apply mul_left_cancel₀ (mul_ne_zero hp hs)
    calc
      _ = R p q * (s * cross R p q i j) := by ring
      _ = _ := e.trans (by ring)
  have hu (i : I) (j : J) : d * update R p q d i j = cross R p q i j := by
    rw [update,of_apply,exactDiv,Int.mul_ediv_cancel_left _ hd]
  refine ⟨exactDiv, by rw [he]; exact hp, ?_, s*d, mul_ne_zero hs hd, ?_⟩
  · intro i k
    apply mul_left_cancel₀ hd
    rw [hu,hz,mul_zero]
  · intro i
    rw [he]
    have heq : (fun j => s*d * update R p q (pivotDet A r c) i j) =
        (fun j => s * cross R p q i j) := by
      funext j
      rw [mul_assoc, ← hu]
    rw [heq]
    exact hr i


def bits (d B : ℕ) := (d+B)*d

theorem minor_pow {d B : ℕ} (hk : Fintype.card K ≤ d)
    (h : ∀ i j, (A i j).natAbs ≤ 2^B) (r : K → I) (c : K → J) :
    (pivotDet A r c).natAbs ≤ 2 ^ bits d B := by
  apply (minor_bound (A.submatrix r c) (fun i j => h (r i) (c j))).trans
  have hf : (Fintype.card K).factorial ≤ (2^d)^Fintype.card K :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hk.trans (Nat.lt_two_pow_self).le) _)
  apply (Nat.mul_le_mul_right _ hf).trans
  rw [← mul_pow, ← pow_add, bits, pow_mul]
  exact Nat.pow_le_pow_right (by positivity) hk

theorem Stage.bound {d B : ℕ} (h : Stage A r c R) (hk : Fintype.card K + 1 ≤ d)
    (ha : ∀ i j, (A i j).natAbs ≤ 2^B) (i : I) (j : J) :
    (R i j).natAbs ≤ 2 ^ bits d B := by
  rw [h.entry]
  exact minor_pow (by simpa using hk : Fintype.card (K ⊕ Unit) ≤ d) ha _ _

theorem Stage.cross_bound {d B : ℕ} (h : Stage A r c R) (hk : Fintype.card K + 1 ≤ d)
    (ha : ∀ i j, (A i j).natAbs ≤ 2^B) (p : I) (q : J) (i : I) (j : J) :
    (cross R p q i j).natAbs ≤ 2 ^ (bits d B + bits d B + 1) := by
  have hb := h.bound hk ha
  rw [cross,of_apply,sub_eq_add_neg,pow_succ,pow_add,mul_two]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (hb _ _) (hb _ _)) (Nat.mul_le_mul (hb _ _) (hb _ _))

/-- The current column cannot be selected twice, even with complete pivoting. -/
theorem Stage.fresh (h : Stage A r c R) {p : I} {q : J} (hp : R p q ≠ 0) :
    ∀ k, c k ≠ q := by
  rintro k rfl
  exact hp (h.zeros p k)

theorem Stage.extend_inj (h : Stage A r c R) {p : I} {q : J} (hp : R p q ≠ 0)
    (hc : Function.Injective c) : Function.Injective (extend c q) := by
  rintro (a|⟨⟩) (b|⟨⟩) e
  · exact congrArg Sum.inl (hc e)
  · exact False.elim (h.fresh hp a e)
  · exact False.elim (h.fresh hp b e.symm)
  · rfl


def rowQ (A : Matrix I J ℤ) (i : I) (j : J) : ℚ := A i j

theorem Stage.dependent (h : Stage A r c R) (i : I) :
    (∀ j, R i j = 0) ↔ rowQ A i ∈ Submodule.span ℚ (Set.range (rowQ A ∘ r)) := by
  rw [Submodule.mem_span_range_iff_exists_fun ℚ]
  constructor
  · intro hz
    obtain ⟨s,hs,hr⟩ := h.cert
    obtain ⟨a,ha⟩ := hr i
    let d := s * pivotDet A r c
    have hd : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hs h.regular)
    refine ⟨fun k => -(a k : ℚ) / d, ?_⟩
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, rowQ,
      div_mul_eq_mul_div, neg_mul]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hd).mpr
    have he : (0 : ℤ) = d * A i j + ∑ k, a k * A (r k) j := by
      simpa only [hz,mul_zero] using ha j
    have he' := congrArg (fun z : ℤ => (z : ℚ)) he
    simp only [Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_sum] at he'
    rw [sum_neg_distrib]
    linear_combination he'
  · rintro ⟨a,ha⟩ j
    by_contra hn
    let B := A.submatrix (extend r i) (extend c j)
    have hb : B.det ≠ 0 := by rw [h.entry] at hn; exact hn
    have ht : (B.map (fun z => (z : ℚ))).det ≠ 0 := by
      rw [← Int.cast_det]; exact Int.cast_ne_zero.mpr hb
    have hl := Matrix.linearIndependent_rows_of_det_ne_zero ht
    have he := Fintype.linearIndependent_iff.mp hl (extend a (-1))
    have bad : (-1 : ℚ) = 0 := by
      apply he _ (.inr ())
      funext y
      rw [Fintype.sum_sum_type]
      simpa [B,extend,Matrix.row,rowQ,sub_eq_add_neg,← sub_eq_zero] using
        congrFun ha (extend c j y)
    exact neg_ne_zero.mpr one_ne_zero bad


/-- One signed bit plus magnitudes for a product difference, the largest
temporary in the division-exact update. -/
def width (d B : ℕ) := 2 * bits d B + 3

theorem Stage.widths {d B : ℕ} (h : Stage A r c R) (hk : Fintype.card K < d)
    (ha : ∀ i j, (A i j).natAbs ≤ 2^B) (p : I) (q : J) (i : I) (j : J) :
    (pivotDet A r c).natAbs.size + 1 ≤ width d B ∧
    (R i j).natAbs.size + 1 ≤ width d B ∧
    (R p q * R i j).natAbs.size + 1 ≤ width d B ∧
    (cross R p q i j).natAbs.size + 1 ≤ width d B := by
  have hd := BitBounds.count_width (minor_pow hk.le ha r c)
  have he := BitBounds.count_width (h.bound hk ha i j)
  have hp := Nat.mul_le_mul (h.bound hk ha p q) (h.bound hk ha i j)
  rw [← Int.natAbs_mul, ← pow_add] at hp
  have hm := BitBounds.count_width hp
  have hc := BitBounds.count_width (h.cross_bound hk ha p q i j)
  unfold width
  omega


section Coordinates
variable {T : ℕ}
abbrev Coord (T : ℕ) := Unit ⊕ Fin T ⊕ Boundary T

theorem dim (ht : 0 < T) : Fintype.card (Coord T) = 2*T := by
  simp [Coord,Boundary]
  omega

def evalRow (v : Coord T → ℤ) (w : Word T) : ℤ :=
  v (.inl ()) + (∑ i : Fin T, v (.inr (.inl i)) * (w i).toNat) +
    ∑ t : Boundary T, v (.inr (.inr t)) * ((w (left t)).toNat * (w (right t)).toNat : ℤ)

def scoreRow (L : Fin T → ℕ) : Coord T → ℤ
  | .inr (.inl i) => L i
  | _ => 0

def constRow (T : ℕ) : Coord T → ℤ
  | .inl _ => 1
  | _ => 0

def base (a : Bool) : ℤ := if a then 0 else 1
def slope (a : Bool) : ℤ := if a then 1 else -1

def cellRow (t : Boundary T) (a b : Bool) : Coord T → ℤ
  | .inl _ => base a * base b
  | .inr (.inl i) => (if i = left t then slope a * base b else 0) +
      (if i = right t then base a * slope b else 0)
  | .inr (.inr j) => if j = t then slope a * slope b else 0

theorem eval_const (w : Word T) : evalRow (constRow T) w = 1 := by
  simp [evalRow,constRow]

theorem eval_score (L : Fin T → ℕ) (w : Word T) :
    evalRow (scoreRow L) w = ∑ i, (L i : ℤ) * (w i).toNat := by
  simp [evalRow,scoreRow]

theorem eval_cell (t : Boundary T) (a b : Bool) (w : Word T) :
    evalRow (cellRow t a b) w =
      if w (left t) = a ∧ w (right t) = b then 1 else 0 := by
  simp only [evalRow,cellRow,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true]
  cases a <;> cases b <;> cases w (left t) <;> cases w (right t) <;> decide

theorem cell_bound (t : Boundary T) (a b : Bool) (j : Coord T) :
    (cellRow t a b j).natAbs ≤ 1 := by
  have hne : left t ≠ right t := by simp [left,right]
  rcases j with _|i|k
  · cases a <;> cases b <;> simp [cellRow,base]
  · by_cases h : i = left t
    · subst i; cases a <;> cases b <;> simp [cellRow,hne,slope,base]
    · by_cases e : i = right t <;> cases a <;> cases b <;> simp [cellRow,h,e,hne.symm,slope,base]
  · by_cases h : k = t <;> cases a <;> cases b <;> simp [cellRow,h,slope]

end Coordinates

section Budget
open ComplexityClasses

/-- Insertion sort: allow a comparison and a shift for the entire sorted prefix. -/
def sortOps : ℕ → ℕ
  | 0 => 0
  | k+1 => sortOps k + (2*k+1)

theorem sort_exact (m : ℕ) : sortOps m = m*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sortOps,ih]; ring

/-- Full pivot search, swaps of one row and one column (three assignments
per entry), and two products, subtraction, exact division and storage per
entry. The old table remains intact until all new entries are computed. -/
def stageOps (m d : ℕ) := m*d + 3*(m+d) + 5*(m*d)

/-- Copy the matrix, charge every successful pivot, and allow a last failed scan. -/
def rankOps (m d k : ℕ) := m*d + k*stageOps m d + m*d

/-- One trial per candidate. A fresh trial may rebuild all previous pivots. -/
def calls (m d : ℕ) (ks : List ℕ) := (ks.map (rankOps m d)).sum

theorem calls_bound (m d : ℕ) (ks : List ℕ) (hk : ∀ k ∈ ks, k ≤ d) :
    calls m d ks ≤ ks.length * rankOps m d d := by
  unfold calls
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add (ih (fun a ha => hk a (by simp [ha])))
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (hk k (by simp))) _) _

/-- A word covers signs, products, pivot remainders, sort keys, and addresses.
The extra linear allowance covers indices and row-major address arithmetic. -/
def wordBits (m d B : ℕ) := width d B + B + 2*(m+d) + 8

/-- Bit operation budget: schoolbook multiplication and binary long division.
Each scalar operation includes a constant number of reads and writes. -/
def scalar (w : ℕ) := 32*(w+1)*(w+1)

def time (m d B : ℕ) (ks : List ℕ) :=
  (m*d + sortOps m + calls m d ks) * scalar (wordBits m d B)

def space (m d B : ℕ) :=
  (2*(m*d) + 4*(m+d) + 32) * wordBits m d B



def wordPoly (x : Poly) : Poly :=
  let b := (x.add x).mul x
  ((((Poly.const 2).mul b).add (.const 3)).add x).add
    ((Poly.const 2).mul (x.add x)) |>.add (.const 8)

def timePoly (x : Poly) : Poly :=
  let area := x.mul x
  let stage := (area.add ((Poly.const 3).mul (x.add x))).add ((Poly.const 5).mul area)
  let test := (area.add (x.mul stage)).add area
  let w := (wordPoly x).add (.const 1)
  ((area.add area).add (x.mul test)).mul (((Poly.const 32).mul w).mul w)

def spacePoly (x : Poly) : Poly :=
  ((((Poly.const 2).mul (x.mul x)).add ((Poly.const 4).mul (x.add x))).add
    (.const 32)).mul (wordPoly x)

/-- L counts explicitly listed positions and binary input bits. There are at
most 4L candidates and two initial rows. -/
def envelope := ((Poly.const 4).mul Poly.size).add (.const 2)

theorem selection_bounds {m d B L : ℕ} (ks : List ℕ)
    (hm : m ≤ 4*L+2) (hd : d ≤ 2*L) (hb : B ≤ L+1)
    (ht : ks.length ≤ m) (hk : ∀ k ∈ ks, k ≤ d) :
    time m d B ks ≤ (timePoly envelope).eval L ∧
    space m d B ≤ (spacePoly envelope).eval L := by
  let x := 4*L+2
  have hm' : m ≤ x := hm
  have hd' : d ≤ x := by unfold x; omega
  have hb' : B ≤ x := by unfold x; omega
  have hw : wordBits m d B ≤ wordBits x x x := by
    unfold wordBits width bits
    gcongr
  have hr : rankOps m d d ≤ rankOps x x x := by
    unfold rankOps stageOps
    gcongr
  have hc := (calls_bound m d ks hk).trans (Nat.mul_le_mul (ht.trans hm') hr)
  constructor
  · change time m d B ks ≤ (x*x+x*x+x*rankOps x x x)*scalar (wordBits x x x)
    rw [time,sort_exact]
    unfold scalar
    gcongr
  · change space m d B ≤ space x x x
    unfold space
    gcongr
end Budget


section Pass
variable [Fintype J]

/-- Scan candidate rows in order, searching the columns for a nonzero pivot.
Only the current integer matrix and the previous pivot enter the recursion. -/
noncomputable def pivots (R : Matrix I J ℤ) (prev : ℤ) : List I → ℕ
  | [] => 0
  | i::is =>
    match (univ : Finset J).toList.find? (fun j => R i j != 0) with
    | none => pivots R prev is
    | some j => 1 + pivots (update R i j prev) (R i j) is

theorem Stage.pivot_count (h : Stage A r c R) (hc : Function.Injective c) (is : List I) :
    Fintype.card K + pivots R (pivotDet A r c) is ≤ Fintype.card J := by
  induction is generalizing K R with
  | nil => simpa [pivots] using Fintype.card_le_of_injective c hc
  | cons i is ih =>
    rw [pivots]
    split
    · exact ih h hc
    · rename_i j he
      have hp : R i j ≠ 0 := by simpa using List.find?_some he
      have hnext := ih (h.advance i j hp).2 (h.extend_inj hp hc)
      have e : pivotDet A (extend r i) (extend c j) = R i j := (h.entry i j).symm
      rw [e, Fintype.card_sum, Fintype.card_unit] at hnext
      omega

theorem pivots_bound (A : Matrix I J ℤ) (is : List I) :
    pivots A 1 is ≤ Fintype.card J := by
  have hi : Function.Injective (Fin.elim0 : Fin 0 → J) := fun i => Fin.elim0 i
  simpa [pivotDet] using (initial A).pivot_count hi is

/-- Recheck the rank after each prefix, including the two seed rows. -/
noncomputable def trials (A : Matrix I J ℤ) (is : List I) :=
  (List.range is.length).map fun k => pivots A 1 (is.take (k+1))

theorem trial_bounds {L B : ℕ} (A : Matrix I J ℤ) (is : List I)
    (hm : is.length ≤ 4*L+2) (hd : Fintype.card J ≤ 2*L) (hb : B ≤ L+1) :
    time is.length (Fintype.card J) B (trials A is) ≤ (timePoly envelope).eval L ∧
    space is.length (Fintype.card J) B ≤ (spacePoly envelope).eval L := by
  apply selection_bounds _ hm hd hb (by simp [trials])
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  exact pivots_bound _ _
end Pass


section Candidates
variable {T : ℕ}

/-- The two seeds followed by the four cells of each boundary, in any tie order. -/
abbrev Candidate (T : ℕ) := Unit ⊕ Unit ⊕ (Boundary T × Bool × Bool)

def matrix (L : Fin T → ℕ) : Matrix (Candidate T) (Coord T) ℤ :=
  Matrix.of fun i => match i with
    | .inl _ => constRow T
    | .inr (.inl _) => scoreRow L
    | .inr (.inr (t,a,b)) => cellRow t a b

theorem matrix_bound {B : ℕ} (L : Fin T → ℕ) (hl : ∀ i, (L i).size ≤ B)
    (i : Candidate T) (j : Coord T) : (matrix L i j).natAbs ≤ 2^B := by
  have hp : 1 ≤ 2^B := Nat.pow_pos (by decide)
  rcases i with _|_|⟨t,a,b⟩
  · change (constRow T j).natAbs ≤ _
    rcases j with _|_ <;> simp [constRow,hp]
  · change (scoreRow L j).natAbs ≤ _
    rcases j with _|k|_
    · simp [scoreRow]
    · simpa [scoreRow] using (Nat.size_le.mp (hl k)).le
    · simp [scoreRow]
  · exact (cell_bound t a b j).trans hp

/-- The length parameter accounts for explicit positions, binary block lengths
and target keys. A constant-one length vector gives the uncompressed case. -/
theorem candidate_bounds {N : ℕ} (ht : 0 < T) (hn : T ≤ N) (L : Fin T → ℕ)
    (hl : ∀ i, (L i).size ≤ N+1) (order : List (Candidate T)) (ho : order.Nodup) :
    (∀ i j, (matrix L i j).natAbs ≤ 2^(N+1)) ∧
    time order.length (2*T) (N+1) (trials (matrix L) order) ≤ (timePoly envelope).eval N ∧
    space order.length (2*T) (N+1) ≤ (spacePoly envelope).eval N := by
  refine ⟨matrix_bound L hl, ?_⟩
  have hm : order.length ≤ 4*N+2 := by
    have h : order.length ≤ Fintype.card (Candidate T) := by
      simpa [List.toFinset_card_of_nodup ho] using card_le_univ order.toFinset
    simp [Candidate,Boundary] at h
    omega
  have hd : Fintype.card (Coord T) ≤ 2*N := by rw [dim ht]; omega
  simpa only [dim ht] using trial_bounds (matrix L) order hm hd (le_refl (N+1))
end Candidates


/-- A nonzero pivot guarantees room for the bordered minor used in the update. -/
theorem Stage.room [Fintype J] (h : Stage A r c R) (hc : Function.Injective c)
    {p : I} {q : J} (hp : R p q ≠ 0) : Fintype.card K < Fintype.card J := by
  have hle := Fintype.card_le_of_injective _ (h.extend_inj hp hc)
  rw [Fintype.card_sum,Fintype.card_unit] at hle
  exact hle

end TemporalFiber.SelectionCost
