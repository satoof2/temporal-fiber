module
public import TemporalFiber.Difference
public import TemporalFiber.RowDP
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
namespace TemporalFiber.Streaming
open Difference Finset
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n T : ℕ}

abbrev Poly := Polynomial ℤ

/-- Only coefficients zero through K are stored, even after multiplication. -/
def prefixCoeffs (K : ℕ) (p : Poly) : Fin (K+1) → ℤ := fun i => p.coeff i.val

def convolution {K : ℕ} (p q : Fin (K+1) → ℤ) (i : Fin (K+1)) : ℤ :=
  ∑ x ∈ antidiagonal i.val,
    if h : x.1 ≤ K ∧ x.2 ≤ K then p ⟨x.1,by omega⟩ * q ⟨x.2,by omega⟩ else 0

theorem truncate_mul (K : ℕ) (p q : Poly) :
    convolution (prefixCoeffs K p) (prefixCoeffs K q) = prefixCoeffs K (p*q) := by
  funext i
  unfold convolution prefixCoeffs
  rw [Polynomial.coeff_mul]
  apply sum_congr rfl
  intro x hx
  have := mem_antidiagonal.mp hx
  rw [dite_eq_left (by omega)]

def multiply (K : ℕ) : List Poly → Fin (K+1) → ℤ
  | [] => prefixCoeffs K 1
  | p :: ps => convolution (prefixCoeffs K p) (multiply K ps)

theorem multiply_spec (K : ℕ) (ps : List Poly) :
    multiply K ps = prefixCoeffs K ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [multiply, ih, truncate_mul, List.prod_cons]

variable (a b : ι → ℕ) (W : Fin n → Finset (Word T)) (e : Word T → ι → ℕ)

def exponent (X : Panel n T) (j : ι) := ∑ i, e (X i) j
def term (j : ι → ℕ) : Poly := Polynomial.monomial (degree j) (value a j)
def factorAt (i : Fin n) : Poly := ∑ w ∈ W i, term a (e w)

omit [DecidableEq ι] in
theorem term_prod (X : Panel n T) :
    ∏ i, term a (e (X i)) = term a (exponent e X) := by
  have h (s : Finset (Fin n)) :
      ∏ i ∈ s, term a (e (X i)) = term a (fun j => ∑ i ∈ s, e (X i) j) := by
    induction s using Finset.induction with
    | empty => simp [term, degree, value, Polynomial.monomial_zero_left]
    | @insert i s hi ih =>
      rw [prod_insert hi, ih]
      simp only [term, degree, value, sum_insert hi, pow_add, prod_mul_distrib,
        sum_add_distrib, Polynomial.monomial_mul_monomial]
  exact h univ

omit [DecidableEq ι] in
theorem expand :
    ∏ i, factorAt a W e i =
      scaledPolynomial a (Fintype.piFinset W) (exponent e) (fun _ => 1) := by
  unfold factorAt
  rw [prod_univ_sum W (fun _ w => term a (e w))]
  simp only [scaledPolynomial, term_prod, one_mul]
  rfl

def atGrid (a : ι → ℕ) (K : ℕ) :=
  multiply K ((univ : Finset (Fin n)).toList.map (factorAt a W e)) ⟨K, by omega⟩

def fiber := (Fintype.piFinset W).filter fun X => exponent e X = b

theorem streaming_count :
    scale b * (fiber b W e).card =
      ∑ a ∈ grid b, signWeight b a * atGrid W e a (degree b) := by
  have h := difference_formula b (Fintype.piFinset W) (exponent e) (fun _ => 1)
  have hc : targetCoeff b (Fintype.piFinset W) (exponent e) (fun _ => 1) =
      ((fiber b W e).card : ℤ) := by
    simp [targetCoeff, fiber]
  rw [hc] at h
  rw [h]
  apply sum_congr rfl
  intro y _
  rw [atGrid, multiply_spec, prod_map_toList, expand]
  rfl

def recount : ℕ :=
  ((∑ a ∈ grid b, signWeight b a * atGrid W e a (degree b)) / scale b).toNat

theorem recount_eq : recount b W e = (fiber b W e).card := by
  have hp : scale b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast Nat.factorial_ne_zero (b i)
  unfold recount
  rw [← streaming_count, Int.mul_ediv_cancel_left _ hp, Int.toNat_natCast]

abbrev Site (n T : ℕ) := Fin n × Fin T

def pin (j : Site n T) (y : Bool) (i : Fin n) :=
  (W i).filter fun w => i = j.1 → w j.2 = y

omit [DecidableEq ι] in
theorem pin_iff (j : Site n T) (y : Bool) (X : Panel n T) :
    X ∈ fiber b (pin W j y) e ↔ X ∈ fiber b W e ∧ X j.1 j.2 = y := by
  simp only [fiber, mem_filter, Fintype.mem_piFinset, pin]
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨⟨fun i => (h i).1,hb⟩,(h j.1).2 rfl⟩
  · rintro ⟨⟨h,hb⟩,hy⟩
    exact ⟨fun i => ⟨h i,fun hi => by subst i; exact hy⟩,hb⟩

def pinnedEquiv (j : Site n T) (y : Bool) :
    ↥(fiber b (pin W j y) e) ≃ {X : ↥(fiber b W e) // X.val j.1 j.2 = y} :=
  (Equiv.subtypeEquivRight (pin_iff b W e j y)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun X => X ∈ fiber b W e)
      (fun X => X j.1 j.2 = y)).symm

/-- Branch sizes are obtained by the finite-difference recount with the next pin.
No row-DP table is an input. -/
def decode : ∀ (_sites : List (Site n T)) (W : Fin n → Finset (Word T)),
    Fin (recount b W e) ≃ ↥(fiber b W e)
  | [], W => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, recount_eq])).symm
  | j :: js, W => by
    let l := (decode js (pin W j false)).trans (pinnedEquiv b W e j false)
    let r := (decode js (pin W j true)).trans ((pinnedEquiv b W e j true).trans
      (Equiv.subtypeEquivRight (q := fun X => ¬ X.val j.1 j.2 = false)
        (fun X => by cases X.val j.1 j.2 <;> decide)))
    let d := splitRank (fun X : ↥(fiber b W e) => X.val j.1 j.2 = false) l r
    have hc := rank_card d
    rw [Fintype.card_coe, ← recount_eq] at hc
    exact (finCongr hc).trans d

/-- Once all sites have been visited the leaf is empty or a singleton. -/
def Fixed (sites : List (Site n T)) :=
  ∀ X ∈ fiber b W e, ∀ Y ∈ fiber b W e, ∀ j : Site n T,
    j ∉ sites → X j.1 j.2 = Y j.1 j.2

omit [DecidableEq ι] in
theorem fixed_start : Fixed b W e univ.toList := by
  intro X _ Y _ j hj
  simp at hj

omit [DecidableEq ι] in
theorem fixed_next {j : Site n T} {js : List (Site n T)}
    (h : Fixed b W e (j :: js)) (y : Bool) : Fixed b (pin W j y) e js := by
  intro X hx Y hy k hk
  obtain ⟨hx,hx'⟩ := (pin_iff b W e j y X).mp hx
  obtain ⟨hy,hy'⟩ := (pin_iff b W e j y Y).mp hy
  by_cases he : k = j
  · subst k; exact hx'.trans hy'.symm
  · exact h X hx Y hy k (by simp [he,hk])

omit [DecidableEq ι] in
theorem leaf_unique (h : Fixed b W e []) : (fiber b W e).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro X hx Y hy
  funext i t
  exact h X hx Y hy (i,t) (by simp)

def words (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop) (i : Fin n) :=
  univ.filter fun w : Word T => weight w = M.r i ∧ ∀ t, pins i t (w t)

def solutions (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop) :=
  {X : Panel n T // realizes X M ∧ ∀ i t, pins i t (X i t)}

def sampler (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop)
    (hs : ∀ X : Panel n T, (∀ i, weight (X i) = M.r i) →
      (realizes X M ↔ exponent e X = b)) :
    Fin (recount b (words M pins) e) ≃ solutions M pins :=
  (decode b e univ.toList (words M pins)).trans (Equiv.subtypeEquivRight (by
    intro X
    simp only [fiber, mem_filter, Fintype.mem_piFinset, words, mem_univ, true_and]
    constructor
    · rintro ⟨h,he⟩
      exact ⟨(hs X (fun i => (h i).1)).mpr he,fun i => (h i).2⟩
    · rintro ⟨h,hp⟩
      exact ⟨fun i => ⟨h.1 i,hp i⟩,(hs X h.1).mp h⟩))


theorem exact_division :
    scale b ∣ ∑ a ∈ grid b, signWeight b a * atGrid W e a (degree b) :=
  ⟨(fiber b W e).card, (streaming_count b W e).symm⟩

/-- Specialize the exponent oracle to the same retained cells as direct generation. -/
def stream (M : Margins n T) (s : ι → RowDP.Cell T)
    (hs : RowDP.Sufficient M s b) (pins : Fin n → Fin T → Bool → Prop) :
    Fin (recount b (words M pins) (RowDP.spend (RowDP.tick s) none)) ≃
      solutions M pins :=
  sampler b (RowDP.spend (RowDP.tick s) none) M pins (by
    intro X hr
    rw [hs X hr, funext_iff]
    exact forall_congr' fun f => by rw [← RowDP.spent s X f]; rfl)

omit [DecidableEq ι] in
theorem term_add (x y : ι → ℕ) :
    term a (fun f => x f + y f) = term a x * term a y := by
  simp only [term,degree,value,sum_add_distrib,pow_add,prod_mul_distrib,
    Polynomial.monomial_mul_monomial]

/-- Row evaluation. The state carries the previous bit and the number used.
The vector holds exactly K+1 coefficients, including the constant term. -/
def path (K r : ℕ) : ∀ {t : ℕ}, (Fin t → Bool → Prop) → RowDP.Charge ι t →
    Option Bool → ℕ → Fin (K+1) → ℤ
  | 0, _, _, _, u => prefixCoeffs K (if u = r then 1 else 0)
  | _+1, pinAt, d, p, u => fun j =>
      ∑ y : Bool, if pinAt 0 y then
        convolution (prefixCoeffs K (term a (d 0 p y)))
          (path K r (RowDP.tail pinAt) (RowDP.tail d) (some y) (u+y.toNat)) j else 0

def rowPoly (r : ℕ) (pinAt : Fin T → Bool → Prop) (d : RowDP.Charge ι T)
    (p : Option Bool) (u : ℕ) : Poly :=
  ∑ w : Word T, if RowDP.valid pinAt w ∧ u + weight w = r then
    term a (RowDP.spend d p w) else 0

omit [DecidableEq ι] in
theorem row_step (r : ℕ) (pinAt : Fin (T+1) → Bool → Prop) (d : RowDP.Charge ι (T+1))
    (p : Option Bool) (u : ℕ) :
    rowPoly a r pinAt d p u =
    ∑ y : Bool, if pinAt 0 y then term a (d 0 p y) *
      rowPoly a r (RowDP.tail pinAt) (RowDP.tail d) (some y) (u+y.toNat) else 0 := by
  unfold rowPoly
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (T+1) => Bool)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  by_cases h : pinAt 0 y
  · rw [ite_eq_left h, mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [Fin.consEquiv_apply, RowDP.valid, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, h, true_and, weight, Fin.sum_univ_succ,
      RowDP.tail, Nat.add_assoc, mul_ite, mul_zero]
    have he : RowDP.spend d p (Fin.cons y w) =
        fun f => d 0 p y f + RowDP.spend (RowDP.tail d) (some y) w f :=
      funext (RowDP.spend_cons d p y w)
    rw [he, term_add]
  · simp [Fin.consEquiv_apply, RowDP.valid, Fin.forall_fin_succ, h]

omit [DecidableEq ι] in
theorem path_spec (K r : ℕ) (pinAt : Fin T → Bool → Prop) (d : RowDP.Charge ι T)
    (p : Option Bool) (u : ℕ) :
    path a K r pinAt d p u = prefixCoeffs K (rowPoly a r pinAt d p u) := by
  induction T generalizing p u with
  | zero =>
    rw [path]
    simp [rowPoly, RowDP.valid, weight, RowDP.spend, term, degree, value,
      Polynomial.monomial_zero_left]
  | succ t ih =>
    funext j
    rw [path, row_step]
    unfold prefixCoeffs
    rw [Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro y _
    rw [ih]
    by_cases h : pinAt 0 y
    · rw [ite_eq_left h, ite_eq_left h]
      exact congrFun (truncate_mul K (term a (d 0 p y)) (rowPoly a r (RowDP.tail pinAt) (RowDP.tail d) (some y) (u+y.toNat))) j
    · simp [h]

omit [DecidableEq ι] in
theorem path_factor (K : ℕ) (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop)
    (d : RowDP.Charge ι T) (i : Fin n) :
    path a K (M.r i) (pins i) d none 0 =
      prefixCoeffs K (factorAt a (words M pins) (RowDP.spend d none) i) := by
  rw [path_spec]
  simp only [rowPoly, factorAt, words, sum_filter, RowDP.valid, zero_add, and_comm]

/-- Evaluate a grid point directly from bounded row vectors. -/
def point (K : ℕ) (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop)
    (d : RowDP.Charge ι T) (is : List (Fin n)) :=
  is.foldr (fun i acc => convolution (path a K (M.r i) (pins i) d none 0) acc)
    (prefixCoeffs K 1)

omit [DecidableEq ι] in
theorem point_eq (K : ℕ) (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop)
    (d : RowDP.Charge ι T) (is : List (Fin n)) :
    point a K M pins d is =
      multiply K (is.map (factorAt a (words M pins) (RowDP.spend d none))) := by
  unfold point
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.foldr_cons, List.map_cons, multiply, path_factor, ih]

theorem count_paths (M : Margins n T) (pins : Fin n → Fin T → Bool → Prop)
    (d : RowDP.Charge ι T) :
    scale b * (fiber b (words M pins) (RowDP.spend d none)).card =
      ∑ a ∈ grid b, signWeight b a *
        point a (degree b) M pins d univ.toList ⟨degree b, by omega⟩ := by
  simp only [point_eq]
  exact streaming_count b (words M pins) (RowDP.spend d none)

end
end TemporalFiber.Streaming
