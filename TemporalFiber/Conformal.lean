module
public import TemporalFiber.Moves
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
namespace TemporalFiber.Conformal
noncomputable section
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]

theorem prod_bound (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {b : ℝ} (hb : 0 < b)
    (h : ∑ i, x i ≤ Fintype.card I * b) : ∏ i, x i ≤ b ^ Fintype.card I := by
  have he : ∑ i, (x i / b - 1) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_div, sum_const,card_univ,nsmul_eq_mul,mul_one,
      sub_nonpos, div_le_iff₀ hb]
    exact h
  have e := prod_le_prod₀ (s := univ) (f := fun i => x i / b)
    (g := fun i => Real.exp (x i / b - 1)) (fun i _ => div_nonneg (hx i) hb.le)
    (fun i _ => by linarith [Real.add_one_le_exp (x i / b - 1)])
  rw [prod_div_distrib,prod_const,card_univ,← Real.exp_sum] at e
  exact (div_le_one (pow_pos hb _)).mp (e.trans (Real.exp_le_one_iff.mpr he))

theorem determinant_bound [DecidableEq I] (B : Matrix I I ℝ) {C : ℝ} (hc : 0 < C)
    (h : ∀ j, ∑ i, B i j ^ 2 ≤ C ^ 2) : |B.det| ≤ C ^ Fintype.card I := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self B
  have tr : (Bᴴ * B).trace ≤ Fintype.card I * C ^ 2 := by
    simpa [Matrix.trace,Matrix.mul_apply,pow_two] using
      (sum_le_sum (s := univ) (fun j _ => h j))
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at tr
  have e := prod_bound _ hp.eigenvalues_nonneg (pow_pos hc 2) tr
  have de := hp.isHermitian.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at de
  rw [← de,det_mul,det_conjTranspose] at e
  rw [← pow_mul, Nat.mul_comm,pow_mul] at e
  have hn := pow_pos hc (Fintype.card I)
  simp only [star_trivial] at e
  rw [abs_le]
  constructor <;> nlinarith

def mass (x : I → ℤ) := ∑ i, (x i).natAbs

def Part (x y : I → ℤ) := ∀ i, min 0 (y i) ≤ x i ∧ x i ≤ max 0 (y i)

variable (A : Matrix J I ℤ)

def Primitive (g : I → ℤ) := A *ᵥ g = 0 ∧ g ≠ 0 ∧
  ∀ v, A *ᵥ v = 0 → v ≠ 0 → Part v g → v = g

theorem part_strict {x y : I → ℤ} (h : Part x y) (hne : x ≠ y) : mass x < mass y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact sum_lt_sum (fun j _ => by have := h j; omega)
    ⟨i,mem_univ _,by have := h i; omega⟩

omit [Fintype J] in
theorem primitive_part (d : I → ℤ) (hd : A *ᵥ d = 0) (hn : d ≠ 0) :
    ∃ g, Primitive A g ∧ Part g d := by
  by_cases h : Primitive A d
  · exact ⟨d,h,fun i => ⟨min_le_right _ _,le_max_right _ _⟩⟩
  unfold Primitive at h
  push Not at h
  obtain ⟨v,hv,hz,hp,ne⟩ := h hd hn
  obtain ⟨g,hg,hgv⟩ := primitive_part v hv hz
  exact ⟨g,hg,fun i => by have := hgv i; have := hp i; omega⟩
termination_by mass d
decreasing_by exact part_strict hp ne

open Moves

def totals (x : I → ℕ) := A *ᵥ (fun i => (x i : ℤ))

omit [Fintype J] in
theorem step_path (x y : I → ℕ) (h : totals A x = totals A y) :
    Path (totals A) {g | Primitive A g} x y := by
  by_cases e : x = y
  · subst y; exact .refl
  have hd : A *ᵥ diff x y = 0 := by
    unfold totals at h
    exact (mulVec_sub A (fun i => (y i : ℤ)) (fun i => (x i : ℤ))).trans (sub_eq_zero.mpr h.symm)
  have hn : diff x y ≠ 0 := by
    intro z
    apply e
    funext i
    have t := congrFun z i
    simp [diff] at t
    omega
  obtain ⟨g,hg,hp⟩ := primitive_part A _ hd hn
  let z := fun i => ((x i : ℤ) + g i).toNat
  have hz (i) : (z i : ℤ) = x i + g i := by
    have := hp i
    unfold diff at this
    exact Int.toNat_of_nonneg (by omega)
  have eq : diff x z = g := by funext i; simp [diff,hz]
  have hz' : totals A x = totals A z := by
    unfold totals
    rw [show (fun i => (z i : ℤ)) = (fun i => (x i : ℤ)) + g from funext hz,
      mulVec_add,hg.1,add_zero]
  have dec : mass (diff z y) < mass (diff x y) := by
    apply part_strict
    · intro i
      have := hp i
      unfold diff at *
      rw [hz]
      omega
    · intro he
      apply hg.2.1
      funext i
      have t := congrFun he i
      simp only [diff,hz,Pi.zero_apply] at *
      omega
  exact Relation.ReflTransGen.head (b := z) ⟨hz',Or.inl (by rw [eq]; exact hg)⟩
    (step_path z y (hz'.symm.trans h))
termination_by mass (diff x y)

omit [Fintype J] in
theorem connects : Connects (totals A) {g | Primitive A g} := step_path A

def realA := A.map (Int.cast : ℤ → ℝ)
def liftZ (v : I → ℤ) (i : I) : ℝ := v i
def supp (x : I → ℝ) := univ.filter fun i => x i ≠ 0
def Same (x y : I → ℝ) := ∀ i, (y i = 0 → x i = 0) ∧ 0 ≤ x i * y i
def size (x : I → ℝ) := ∑ i, |x i|

omit [Fintype I] in
theorem same_trans {x y z : I → ℝ} (h : Same x y) (g : Same y z) : Same x z := by
  intro i
  refine ⟨(h i).1 ∘ (g i).1, ?_⟩
  have a := (h i).2
  have b := (g i).2
  rcases lt_trichotomy (y i) 0 with e|e|e
  · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left a e)
      (nonpos_of_mul_nonneg_right b e)
  · rw [(h i).1 e,zero_mul]
  · exact mul_nonneg (nonneg_of_mul_nonneg_left a e) (nonneg_of_mul_nonneg_right b e)

theorem ratio {x y : I → ℝ} (hn : y ≠ 0) :
    ∃ j, y j ≠ 0 ∧ ∀ i, |(x j / y j) * y i| ≤ |x i| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj,m⟩ := exists_min_image (supp y) (fun k => |x k / y k|)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨j,(mem_filter.mp hj).2,fun k => ?_⟩
  by_cases e : y k = 0
  · simp [e]
  have t := m k (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [abs_mul]
  rw [abs_div (x k)] at t
  exact (le_div_iff₀ (abs_pos.mpr e)).mp t

theorem shrink {x y : I → ℝ} {t : ℝ} {j : I} (hj : x j ≠ 0)
    (eq : t * y j = x j) (h : ∀ i, |t * y i| ≤ |x i|) :
    Same (x - t • y) x ∧ (supp (x - t • y)).card < (supp x).card := by
  have s : Same (x - t • y) x := by
    intro i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have a := abs_le.mp (h i)
    constructor
    · intro e
      simpa [e] using (show t * y i = 0 by simpa only [e,abs_zero,abs_nonpos_iff] using h i)
    · rcases le_total 0 (x i) with p|p
      · rw [abs_of_nonneg p] at a
        exact mul_nonneg (sub_nonneg.mpr a.2) p
      · rw [abs_of_nonpos p] at a
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by linarith)) p
  refine ⟨s,card_lt_card ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,
    mt (s i).1 (mem_filter.mp hi).2⟩,fun g => ?_⟩⟩
  exact (mem_filter.mp (g (mem_filter.mpr ⟨mem_univ j,hj⟩))).2 (sub_eq_zero.mpr eq.symm)

def Minimal (x : I → ℝ) := ∀ y, realA A *ᵥ y = 0 → y ≠ 0 →
  (∀ i, x i = 0 → y i = 0) → ∀ i, y i = 0 → x i = 0

omit [Fintype J] in
theorem minimal_ray (x : I → ℝ) (hx : realA A *ᵥ x = 0) (hn : x ≠ 0) :
    ∃ y, realA A *ᵥ y = 0 ∧ y ≠ 0 ∧ Same y x ∧ Minimal A y := by
  by_cases m : Minimal A x
  · exact ⟨x,hx,hn,fun i => ⟨id,mul_self_nonneg _⟩,m⟩
  unfold Minimal at m
  push Not at m
  obtain ⟨y,hy,ne,sub,k,hk,nk⟩ := m
  obtain ⟨j,hj,b⟩ := ratio (x := x) ne
  let t := x j / y j
  obtain ⟨s,d⟩ := shrink (mt (sub j) hj) (div_mul_cancel₀ _ hj) b
  have hr : realA A *ᵥ (x - t • y) = 0 := by rw [mulVec_sub,mulVec_smul,hx,hy,smul_zero,sub_zero]
  have nz : x - t • y ≠ 0 := fun e => nk (by simpa [hk] using congrFun e k)
  obtain ⟨v,hv,nv,sv,mv⟩ := minimal_ray (x - t • y) hr nz
  exact ⟨v,hv,nv,same_trans sv s,mv⟩
termination_by (supp x).card

theorem square_rows [DecidableEq I] (B : Matrix J I ℝ) (h : Function.Injective B.mulVec) :
    ∃ r : I ↪ J, IsUnit (B.submatrix r id) := by
  obtain ⟨K,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ B.row
  let _ := Fintype.ofInjective a ha
  have ec : Fintype.card I = Fintype.card K := by
    rw [← finrank_span_eq_card (Matrix.mulVec_injective_iff.mp h),
      ← finrank_span_eq_card hi,hs,finrank_span_range_col,finrank_span_range_row]
  let e := Fintype.equivOfCardEq ec
  exact ⟨⟨a ∘ e,ha.comp e.injective⟩,linearIndependent_row_iff_isUnit.mp (hi.comp e e.injective)⟩

omit [Fintype I] in
theorem minor {K : Type} [Fintype K] [DecidableEq K]
    (r : K ↪ J) (c : K → I) {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ j, ∑ i, realA A i j ^ 2 ≤ C ^ 2) :
    ∃ z : ℤ, (z : ℝ) = ((realA A).submatrix r c).det ∧ |(z : ℝ)| ≤ C ^ Fintype.card K := by
  have e : (((A.submatrix r c).det : ℤ) : ℝ) = ((realA A).submatrix r c).det :=
    (Int.castRingHom ℝ).map_det (A.submatrix r c)
  refine ⟨_,e,?_⟩
  rw [e]
  apply determinant_bound _ (by linarith)
  intro j
  classical
  apply le_trans _ (h (c j))
  exact sum_le_sum_of_injOn r r.injective.injOn (subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)

omit [Fintype I] [Fintype J] in
theorem restricted_sum (s : Finset I) (y : I → ℝ) (i : J) :
    ((realA A).submatrix id (fun k : s => k.val) *ᵥ (fun k => y k.val)) i =
    ∑ k ∈ s, realA A i k * y k := by
  exact sum_attach s (fun k => realA A i k * y k)

omit [Fintype J] in
theorem columns_inj [DecidableEq I] (x : I → ℝ) (m : Minimal A x) (j : I)
    (hj : x j ≠ 0) (s : Finset I) (es : s = (supp x).erase j) :
    Function.Injective ((realA A).submatrix id (fun k : s => k.val)).mulVec := by
  intro u v e
  let y := fun i => if hi : i ∈ s then (u - v) ⟨i,hi⟩ else 0
  have ys (i : s) : y i.val = (u-v) i := by simp [y,i.property]
  have ker : realA A *ᵥ y = 0 := by
    funext i
    change ∑ k, realA A i k * y k = 0
    rw [← sum_subset (subset_univ s) (fun k _ hk => by simp [y,hk]),
      ← restricted_sum,show (fun k : s => y k.val) = u-v from funext ys,mulVec_sub,e,sub_self]
    rfl
  have sub (i) (hi : x i = 0) : y i = 0 := by simp [y,es,supp,hi]
  have z : y = 0 := by
    by_contra ne
    exact hj (m y ker ne sub j (by simp [y,es]))
  exact sub_eq_zero.mp (funext fun i => (ys i).symm.trans (congrFun z i.val))

theorem ray_scale [DecidableEq I] {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ j, ∑ i, realA A i j ^ 2 ≤ C ^ 2)
    (x : I → ℝ) (hx : realA A *ᵥ x = 0) (hn : x ≠ 0) (m : Minimal A x) :
    (supp x).card ≤ (realA A).rank + 1 ∧
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i, ∃ z : ℤ, (z : ℝ) = t * x i ∧ |(z : ℝ)| ≤ C ^ (realA A).rank := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change x j ≠ 0 at hj
  let s := (supp x).erase j
  let B := (realA A).submatrix id (fun k : s => k.val)
  have hi : Function.Injective B.mulVec := columns_inj A x m j hj s rfl
  have rank : Fintype.card s ≤ (realA A).rank := by
    rw [← finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hi),finrank_span_range_col]
    exact rank_submatrix_le _ _ _
  have mem : j ∈ supp x := mem_filter.mpr ⟨mem_univ _,hj⟩
  refine ⟨?_,?_⟩
  · rw [Fintype.card_coe] at rank
    exact (card_erase_add_one mem).symm.trans_le (Nat.add_le_add_right rank _)
  obtain ⟨r,hr⟩ := square_rows B hi
  let D := B.submatrix r id
  let b := fun i => realA A (r i) j
  have det : D.det ≠ 0 := ((isUnit_iff_isUnit_det D).mp hr).ne_zero
  have rel : D *ᵥ (fun k => x k.val) = (-x j) • b := by
    funext i
    change (B *ᵥ (fun k => x k.val)) (r i) = -x j * b i
    rw [restricted_sum]
    have eq : ∑ k, realA A (r i) k * x k = 0 := congrFun hx (r i)
    rw [← sum_subset (subset_univ (supp x)) (fun k _ hk => by
      have z : x k = 0 := by simpa [supp] using hk
      simp [z]),← add_sum_erase _ _ mem] at eq
    unfold b s
    linarith
  let t := D.det / (-x j)
  have ct : D.cramer b = t • (fun k : s => x k.val) := by
    apply mulVec_injective_iff_isUnit.mpr hr
    rw [mulVec_cramer,mulVec_smul,rel,smul_smul,div_mul_cancel₀ _ (neg_ne_zero.mpr hj)]
  refine ⟨t,div_ne_zero det (neg_ne_zero.mpr hj),fun i => ?_⟩
  have pow := pow_le_pow_right₀ hc rank
  by_cases e : i = j
  · subst i
    obtain ⟨z,ez,hz⟩ := minor A r (fun k : s => k.val) hc h
    change (z : ℝ) = D.det at ez
    exact ⟨-z,by rw [Int.cast_neg,ez]; unfold t; field_simp,
      by rw [Int.cast_neg,abs_neg]; exact hz.trans pow⟩
  by_cases z : x i = 0
  · exact ⟨0,by simp [z],by simp; positivity⟩
  let k : s := ⟨i,by simp [s,supp,e,z]⟩
  let c := fun u : s => if u = k then j else u.val
  obtain ⟨w,ew,hw⟩ := minor A r c hc h
  have E : (realA A).submatrix r c = D.updateCol k b := by
    ext a u
    by_cases hu : u = k <;> simp [D,B,b,c,hu]
  rw [E,← cramer_apply,ct] at ew
  exact ⟨w,ew,hw.trans pow⟩

def rayBound (C : ℝ) := ((realA A).rank + 1 : ℝ) * C ^ (realA A).rank

omit [Fintype J] in
theorem lift_ker (v : I → ℤ) : realA A *ᵥ liftZ v = 0 ↔ A *ᵥ v = 0 := by
  simp [funext_iff,realA,liftZ,mulVec,dotProduct,← Int.cast_mul,← Int.cast_sum]

theorem small_ray {C : ℝ} (hc : 1 ≤ C) (h : ∀ j, ∑ i, realA A i j ^ 2 ≤ C ^ 2)
    (x : I → ℝ) (hx : realA A *ᵥ x = 0) (hn : x ≠ 0) :
    ∃ v : I → ℤ, A *ᵥ v = 0 ∧ v ≠ 0 ∧ Same (liftZ v) x ∧ size (liftZ v) ≤ rayBound A C := by
  classical
  obtain ⟨y,hy,ny,sy,m⟩ := minimal_ray A x hx hn
  obtain ⟨card,t,nt,H⟩ := ray_scale A hc h y hy ny m
  choose z ez bz using H
  obtain ⟨v,ev⟩ : ∃ v : I → ℤ, liftZ v = |t| • y := by
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p]
      exact ⟨z,funext ez⟩
    · rw [abs_of_nonpos p]
      exact ⟨-z,by funext i; simp [liftZ,ez]⟩
  refine ⟨v,(lift_ker A v).mp (by rw [ev,mulVec_smul,hy,smul_zero]),?_,?_,?_⟩
  · intro e
    rw [e,show liftZ (0 : I → ℤ) = 0 by funext i; simp [liftZ]] at ev
    exact (smul_ne_zero (abs_ne_zero.mpr nt) ny) ev.symm
  · rw [ev]
    exact same_trans (y := y) (fun i => ⟨fun e => by simp [e],
      by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]; exact mul_nonneg (abs_nonneg _) (mul_self_nonneg _)⟩) sy
  · unfold size
    rw [ev,← sum_subset (subset_univ (supp y)) (fun i _ hi => by
      have e : y i = 0 := by simpa [supp] using hi
      simp [e])]
    calc
      _ ≤ ∑ _i ∈ supp y, C ^ (realA A).rank := by
        apply sum_le_sum
        intro i _
        simpa [ez,abs_mul] using bz i
      _ ≤ rayBound A C := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (pow_nonneg (by linarith) _)

def Within (x y : I → ℝ) := Same x y ∧ ∀ i, |x i| ≤ |y i|

omit [Fintype I] in
theorem within_trans {x y z : I → ℝ} (h : Within x y) (g : Within y z) : Within x z :=
  ⟨same_trans h.1 g.1,fun i => (h.2 i).trans (g.2 i)⟩

theorem cone_bound {C : ℝ} (hc : 1 ≤ C) (h : ∀ j, ∑ i, realA A i j ^ 2 ≤ C ^ 2)
    (x : I → ℝ) (hx : realA A *ᵥ x = 0) :
    size x ≤ (supp x).card * rayBound A C ∨
    ∃ v : I → ℤ, A *ᵥ v = 0 ∧ v ≠ 0 ∧ Within (liftZ v) x ∧ size (liftZ v) ≤ rayBound A C := by
  by_cases e : x = 0
  · left; simp [e,size,supp]
  obtain ⟨v,hv,nv,sv,bv⟩ := small_ray A hc h x hx e
  let y := liftZ v
  have ny : y ≠ 0 := by simpa [y,liftZ,funext_iff] using nv
  obtain ⟨j,hj,b⟩ := ratio (x := x) ny
  let t := x j / y j
  have tp : 0 ≤ t := by
    rw [show t = y j * x j / (y j)^2 by unfold t; field_simp]
    exact div_nonneg (sv j).2 (sq_nonneg _)
  by_cases big : 1 ≤ t
  · right
    refine ⟨v,hv,nv,⟨sv,fun i => ?_⟩,bv⟩
    have bi := b i
    change |t * y i| ≤ _ at bi
    rw [abs_mul,abs_of_nonneg tp] at bi
    exact (le_mul_of_one_le_left (abs_nonneg _) big).trans bi
  let z := x - t • y
  obtain ⟨sz,dec⟩ := shrink (mt (sv j).1 hj) (div_mul_cancel₀ _ hj) b
  have hz : realA A *ᵥ z = 0 := by
    unfold z y
    rw [mulVec_sub,mulVec_smul,hx,(lift_ker A v).mpr hv,smul_zero,sub_zero]
  have add (i) : |z i| + t * |y i| = |x i| := by
    have a := b i
    change |t * y i| ≤ _ at a
    have s : 0 ≤ t * y i * x i := by rw [mul_assoc]; exact mul_nonneg tp (sv i).2
    change |x i - t * y i| + t * |y i| = _
    rw [show t * |y i| = |t * y i| by rw [abs_mul,abs_of_nonneg tp]]
    rcases lt_trichotomy (x i) 0 with p|p|p
    · have q := nonpos_of_mul_nonneg_left s p
      rw [abs_of_nonpos q,abs_of_neg p] at a
      rw [abs_of_nonpos q,abs_of_neg p,abs_of_nonpos (by linarith : x i - t * y i ≤ 0)]
      ring
    · simp [p,show y i = 0 from (sv i).1 p]
    · have q := nonneg_of_mul_nonneg_left s p
      rw [abs_of_nonneg q,abs_of_pos p] at a
      rw [abs_of_nonneg q,abs_of_pos p,abs_of_nonneg (by linarith : 0 ≤ x i - t * y i)]
      ring
  rcases cone_bound hc h z hz with l|⟨w,hw,nw,ww,bw⟩
  · left
    have eq : size z + t * size y = size x := by
      simp only [size,mul_sum,← sum_add_distrib,add]
    have db : ((supp z).card : ℝ) + 1 ≤ (supp x).card := by exact_mod_cast dec
    have p : 0 ≤ rayBound A C := by unfold rayBound; have : 0 ≤ C := zero_le_one.trans hc; positivity
    rw [← eq]
    have bs : t * size y ≤ rayBound A C := (mul_le_of_le_one_left
      (sum_nonneg fun _ _ => abs_nonneg _) (le_of_not_ge big)).trans bv
    linarith [mul_le_mul_of_nonneg_right db p]
  · exact Or.inr ⟨w,hw,nw,within_trans ww ⟨sz,fun i => by
      rw [← add i]; exact le_add_of_nonneg_right (mul_nonneg tp (abs_nonneg _))⟩,bw⟩
termination_by (supp x).card

theorem primitive_bound {C : ℝ} (hc : 1 ≤ C) (h : ∀ j, ∑ i, realA A i j ^ 2 ≤ C ^ 2)
    {g : I → ℤ} (hg : Primitive A g) : (mass g : ℝ) ≤ Fintype.card I * rayBound A C := by
  have pos : 0 ≤ rayBound A C := by unfold rayBound; have : 0 ≤ C := zero_le_one.trans hc; positivity
  rw [show (mass g : ℝ) = size (liftZ g) by simp [mass,size,liftZ]]
  rcases cone_bound A hc h _ ((lift_ker A g).mpr hg.1) with small|⟨v,hv,nv,w,b⟩
  · exact small.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) pos)
  have part : Part v g := by
    intro i
    have a : |v i| ≤ |g i| := by exact_mod_cast (show |(v i : ℝ)| ≤ |(g i : ℝ)| from w.2 i)
    rw [abs_le] at a
    have s : 0 ≤ v i * g i := by exact_mod_cast (show 0 ≤ (v i : ℝ) * (g i : ℝ) from (w.1 i).2)
    rcases lt_trichotomy (g i) 0 with p|p|p
    · have := nonpos_of_mul_nonneg_left s p
      rw [abs_of_neg p] at a
      omega
    · simp [p] at a
      omega
    · have := nonneg_of_mul_nonneg_left s p
      rw [abs_of_pos p] at a
      omega
  have eq := hg.2.2 v hv nv part
  obtain ⟨i,_⟩ := Function.ne_iff.mp hg.2.1
  let _ : Nonempty I := ⟨i⟩
  rw [← eq]
  exact b.trans (le_mul_of_one_le_left pos (by exact_mod_cast Fintype.card_pos (α := I)))

/-- A common bound on the positive degree of moves connecting all nonnegative fibers. -/
theorem bounded {C : ℝ} (hc : 1 ≤ C) (h : ∀ j, ∑ i, realA A i j ^ 2 ≤ C ^ 2)
    {k : ℕ} (hk : Fintype.card I * rayBound A C ≤ (k : ℝ)) :
    Bounded (totals A) k := by
  refine ⟨{g | Primitive A g},connects A,fun g hg => ?_⟩
  have hm : mass g ≤ k := by exact_mod_cast (primitive_bound A hc h hg).trans hk
  exact le_trans (sum_le_sum (fun i _ => show (g i).toNat ≤ (g i).natAbs by omega)) hm

end
end TemporalFiber.Conformal
