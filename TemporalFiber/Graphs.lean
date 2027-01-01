module
public import TemporalFiber.Conformal
public import TemporalFiber.Curvature

@[expose] public section
namespace TemporalFiber.Graphs
noncomputable section
open Moves Conformal Finset Matrix
variable {I J : Type} [Fintype I] (A : Matrix J I ℤ)

def law (x : I ⊕ I → ℕ) :=
  (totals A (x ∘ Sum.inl), fun i => x (.inl i) + x (.inr i))

def lift (g : I → ℤ) : I ⊕ I → ℤ := Sum.elim g (-g)
def pair (g : I → ℤ) : I ⊕ I → ℕ :=
  Sum.elim (fun i => (-g i).toNat) (fun i => (g i).toNat)

theorem lift_degree (g : I → ℤ) : degree (lift g) = mass g := by
  rw [degree,Fintype.sum_sum_type,mass,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [lift]

theorem kernel (x y : I ⊕ I → ℕ) :
    law A x = law A y ↔ ∃ g, A *ᵥ g = 0 ∧ diff x y = lift g := by
  have sub : A *ᵥ diff (x ∘ Sum.inl) (y ∘ Sum.inl) =
      totals A (y ∘ Sum.inl) - totals A (x ∘ Sum.inl) :=
    mulVec_sub A _ _
  constructor
  · intro e
    refine ⟨_,sub.trans (sub_eq_zero.mpr (congrArg Prod.fst e).symm),?_⟩
    funext k
    cases k with
    | inl i => rfl
    | inr i =>
      have h : x (.inl i) + x (.inr i) = y (.inl i) + y (.inr i) :=
        congrFun (congrArg Prod.snd e) i
      simp [diff,lift]; omega
  · rintro ⟨g,hg,e⟩
    have a : diff (x ∘ Sum.inl) (y ∘ Sum.inl) = g := funext fun i => congrFun e (.inl i)
    rw [a,hg] at sub
    refine Prod.ext (sub_eq_zero.mp sub.symm).symm (funext fun i => ?_)
    have u := congrFun e (.inl i)
    have v := congrFun e (.inr i)
    simp [diff,lift] at u v
    change x (.inl i) + x (.inr i) = y (.inl i) + y (.inr i)
    omega

theorem required {g : I → ℤ} (hg : Primitive A g) {M : Set (I ⊕ I → ℤ)}
    (hc : Connects (law A) M) : lift g ∈ M ∨ -lift g ∈ M := by
  have d : diff (pair g) (pair (-g)) = lift g := by
    funext i
    cases i <;> simp [diff,pair,lift]; omega
  have ne : pair g ≠ pair (-g) := by
    intro e
    apply hg.2.1
    funext i
    rw [e] at d
    simpa [diff,lift] using (congrFun d (.inl i)).symm
  have only (z) (e : law A z = law A (pair g)) : z = pair g ∨ z = pair (-g) := by
    obtain ⟨v,hv,ev⟩ := (kernel A _ _).mp e.symm
    have p : Part v g := by
      intro i
      have a := congrFun ev (.inl i)
      have b := congrFun ev (.inr i)
      simp [diff,pair,lift] at a b
      omega
    by_cases h : v = 0
    · left
      funext i
      subst v
      have t := congrFun ev i
      cases i <;> simp [diff,lift] at t <;> omega
    · right
      rw [hg.2.2 v hv h p,← d] at ev
      funext i
      simpa [diff] using congrFun ev i
  have step := (two_point_step ne only (hc _ _ ((kernel A _ _).mpr ⟨g,hg.1,d⟩))).2
  rwa [diff_swap (pair g),d] at step

theorem law_path {M : Set (I ⊕ I → ℤ)}
    (hm : ∀ g, Primitive A g → lift g ∈ M ∨ -lift g ∈ M)
    (x y : I ⊕ I → ℕ) (h : law A x = law A y) : Path (law A) M x y := by
  let d := diff (x ∘ Sum.inl) (y ∘ Sum.inl)
  obtain ⟨v,hv,ev⟩ := (kernel A _ _).mp h
  have ed : d = v := funext fun i => congrFun ev (.inl i)
  subst v
  by_cases e : d = 0
  · have eq : x = y := by
      funext i
      rw [e] at ev
      have z := congrFun ev i
      cases i <;> simp [diff,lift] at z <;> omega
    subst y; exact .refl
  obtain ⟨g,hg,p⟩ := primitive_part A d hv e
  let z := fun i => ((x i : ℤ) + lift g i).toNat
  have a (i) : (z i : ℤ) = x i + lift g i := by
    apply Int.toNat_of_nonneg
    cases i with
    | inl i =>
      have u := p i
      have b := congrFun ev (.inl i)
      simp [lift,diff] at b ⊢
      omega
    | inr i =>
      have u := p i
      have b := congrFun ev (.inr i)
      simp [lift,diff] at b ⊢
      omega
  have eq : diff x z = lift g := by funext i; simp [diff,a]
  have hz := (kernel A x z).mpr ⟨g,hg.1,eq⟩
  have dec : mass (diff (z ∘ Sum.inl) (y ∘ Sum.inl)) < mass d := by
    apply part_strict
    · intro i
      have u := p i
      simp [d,diff,lift,a] at u ⊢
      omega
    · intro he
      apply hg.2.1
      funext i
      have u := congrFun he i
      simp [d,diff,lift,a] at u
      omega
  exact Relation.ReflTransGen.head (b := z) ⟨hz,by rw [diff_swap x,eq]; exact hm g hg⟩
    (law_path hm z y (hz.symm.trans h))
termination_by mass (diff (x ∘ Sum.inl) (y ∘ Sum.inl))

theorem law_iff (M : Set (I ⊕ I → ℤ)) : Connects (law A) M ↔
    ∀ g, Primitive A g → lift g ∈ M ∨ -lift g ∈ M :=
  ⟨fun h _ hg => required A hg h,fun h => law_path A h⟩

open Curvature
variable {Δ m : ℕ}
abbrev Rows (Δ : ℕ) := Fin Δ ⊕ Fin (2*Δ-1)
def pt (a b : ℕ) := if a = b then 1 else 0
def tests (r : Rows Δ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  Sum.elim (fun i => (pt (i.val+1),0)) (fun i => (0,pt (i.val+2))) r

def weight (f g : ℕ → ℕ) (e : Edge Δ) := f (u e) + f (v e) + g (u e + v e)
def B (Δ : ℕ) : Matrix (Rows Δ) (Edge Δ) ℤ :=
  Matrix.of fun r e => (weight (tests r).1 (tests r).2 e : ℤ)
theorem bounds (e : Edge Δ) : 0 < u e ∧ u e ≤ v e ∧ v e ≤ Δ :=
  ⟨e.property.1,e.property.2,Nat.le_of_lt_succ e.val.2.isLt⟩

theorem eval (x : Edge Δ → ℕ) (r : Rows Δ) :
    totals (B Δ) x r = model x (tests r).1 (tests r).2 := by
  simp [totals,mulVec,dotProduct,B,weight,model,mul_comm]

theorem point_sum {d k a : ℕ} (lo : k ≤ a) (hi : a < d + k) (f : ℕ → ℕ) :
    ∑ i : Fin d, f (i.val+k) * pt (i.val+k) a = f a := by
  let j : Fin d := ⟨a-k,by omega⟩
  rw [sum_eq_single j]
  · simp [j,pt,Nat.sub_add_cancel lo]
  · intro i _ ne
    have : i.val+k ≠ a := fun h => ne (Fin.ext (by simp [j,← h]))
    simp [pt,this]
  · simp

def coeff (f g : ℕ → ℕ) : Rows Δ → ℕ :=
  Sum.elim (fun i => f (i.val+1)) (fun i => g (i.val+2))

theorem reconstruct (x : Edge Δ → ℕ) (f g : ℕ → ℕ) :
    ∑ r : Rows Δ, coeff f g r * model x (tests r).1 (tests r).2 = model x f g := by
  simp only [model,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp_rw [mul_left_comm _ (x e),← mul_sum]
  congr 1
  have b := bounds e
  rw [Fintype.sum_sum_type]
  simp only [tests,coeff,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,add_zero,zero_add,
    mul_add,sum_add_distrib]
  rw [point_sum (by omega) (by omega),point_sum (by omega) (by omega),
    point_sum (by omega) (by omega)]

theorem model_iff (x y : Edge Δ → ℕ) : model x = model y ↔ totals (B Δ) x = totals (B Δ) y := by
  constructor
  · intro h; funext r; rw [eval,eval,h]
  · intro h
    funext f g
    rw [← reconstruct x,← reconstruct y]
    apply sum_congr rfl
    intro r _
    have e := congrFun h r
    rw [eval,eval] at e
    rw [Int.ofNat_inj.mp e]

theorem norm_sq (e : Edge Δ) : ∑ r, realA (B Δ) r e ^ 2 ≤ 5 := by
  have b := bounds e
  have one {d k a : ℕ} (lo : k ≤ a) (hi : a < d+k) :
      ∑ i : Fin d, (pt (i.val+k) a : ℝ) = 1 := by
    exact_mod_cast (show ∑ i : Fin d, pt (i.val+k) a = 1 by
      simpa using point_sum lo hi (fun _ => 1))
  rw [Fintype.sum_sum_type]
  simp [realA,B,weight,tests]
  have pair (a : ℕ) : ((pt a (u e) : ℝ) + pt a (v e)) ^ 2 ≤
      2 * (pt a (u e) : ℝ) + 2 * pt a (v e) := by
    unfold pt; split <;> split <;> norm_num
  have sq (a b : ℕ) : (pt a b : ℝ)^2 = pt a b := by unfold pt; split <;> norm_num
  simp_rw [sq]
  refine (add_le_add (sum_le_sum (fun i _ => pair (i.val+1))) le_rfl).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,one (by omega) (by omega),
    one (by omega) (by omega),one (by omega) (by omega)]
  norm_num

theorem balance {g : Edge Δ → ℤ} (hg : B Δ *ᵥ g = 0) : mass g = 2 * degree g := by
  let a := fun i => (g i).toNat
  let b := fun i => (-g i).toNat
  have e : totals (B Δ) a = totals (B Δ) b := by
    apply sub_eq_zero.mp
    unfold totals
    rw [← mulVec_sub, show (fun i => (a i : ℤ)) - (fun i => (b i : ℤ)) = g by
      funext i; simp [a,b],hg]
  have s := congrFun (congrFun ((model_iff a b).mpr e) (fun _ => 0)) (fun _ => 1)
  simp [model] at s
  rw [mass,degree,two_mul]
  change _ = ∑ i, a i + ∑ i, a i
  conv_rhs => lhs; rw [s]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [a,b]; omega

theorem rank_bound (Δ : ℕ) : (realA (B Δ)).rank ≤ 3*Δ-1 := by
  apply le_trans (rank_le_card_height _)
  simp [Rows]; omega

def upper (Δ : ℕ) : ℝ :=
  Fintype.card (Edge Δ) * (3*Δ : ℝ) * Real.sqrt 5 ^ (3*Δ-1)

theorem upper_bound (hd : 0 < Δ) {g : Edge Δ → ℤ} (hg : Conformal.Primitive (B Δ) g) :
    2 * (degree g : ℝ) ≤ upper Δ := by
  have hc : 1 ≤ Real.sqrt 5 := by norm_num
  have h := primitive_bound (B Δ) hc (fun j => by rw [Real.sq_sqrt (by norm_num)]; exact norm_sq j) hg
  rw [balance hg.1,Nat.cast_mul,Nat.cast_ofNat] at h
  refine h.trans ?_
  unfold upper rayBound
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (by exact_mod_cast (show (realA (B Δ)).rank + 1 ≤ 3*Δ by
    have := rank_bound Δ; omega)) (pow_le_pow_right₀ hc (rank_bound Δ)) (by positivity) (by positivity)

theorem primitive_connects : Connects (model (Δ := Δ)) {g | Conformal.Primitive (B Δ) g} := by
  intro x y e
  have p := connects (B Δ) x y ((model_iff x y).mp e)
  clear e
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail ⟨(model_iff _ _).mpr s.1,s.2⟩

theorem markov_upper (hd : 0 < Δ) {k : ℕ} (hk : upper Δ ≤ 2 * (k : ℝ)) :
    Bounded (model (Δ := Δ)) k := by
  refine ⟨_,primitive_connects,fun g hg => ?_⟩
  have t := (upper_bound hd hg).trans hk
  exact_mod_cast (show (degree g : ℝ) ≤ k by linarith)

open Rectangles Witness

theorem edge_count (Δ : ℕ) : Fintype.card (Edge Δ) = Δ*(Δ+1)/2 := by
  let e : Edge Δ ≃ Σ j : Fin Δ, Fin (j.val+1) := {
    toFun := fun x => ⟨⟨v x-1,by have := bounds x; omega⟩,
      ⟨u x-1,by have := bounds x; simp; omega⟩⟩
    invFun := fun x => ⟨(⟨x.2.val+1,by omega⟩,⟨x.1.val+1,by omega⟩),
      by simp [Fin.le_def]; omega⟩
    left_inv := by
      rintro ⟨⟨i,j⟩,a,b⟩
      apply Subtype.ext
      exact Prod.ext (Fin.ext (Nat.sub_add_cancel a)) (Fin.ext (Nat.sub_add_cancel (a.trans_le b)))
    right_inv := by intro x; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_fin,← Finset.sum_range (fun j => j+1)]
  rw [show (∑ i ∈ range Δ, (i+1)) = ∑ i ∈ range (Δ+1), i by
    rw [sum_range_succ',add_zero]]
  rw [sum_range_id]; simp [Nat.mul_comm]

theorem primitive_lower (hm : 0 < m) (h : 88*m+11 ≤ Δ) :
    ∃ g, Conformal.Primitive (B Δ) g ∧ degree g = 14*2^m-12 := by
  have e := Curvature.required hm h primitive_connects
  rcases e with a|a
  · exact ⟨_,a,(Curvature.primitive hm h).2⟩
  · have b := congrFun (congrFun (same hm h) (fun _ => 0)) (fun _ => 1)
    simp [model] at b
    exact ⟨_,a,(degree_balance b).trans (Curvature.primitive hm h).2⟩

def lifted (A : Matrix J I ℤ) := {v | ∃ g, Conformal.Primitive A g ∧ lift g = v}

theorem lifted_connects : Connects (law A) (lifted A) :=
  (law_iff A _).mpr fun g hg => Or.inl ⟨g,hg,rfl⟩

theorem lifted_minimal {M : Set (I ⊕ I → ℤ)} (sym : ∀ v ∈ M, -v ∈ M) :
    Connects (law A) M ↔ lifted A ⊆ M := by
  rw [law_iff]
  constructor
  · rintro h _ ⟨g,hg,rfl⟩
    exact (h g hg).elim id fun a => by simpa using sym _ a
  · exact fun h g hg => Or.inl (h ⟨g,hg,rfl⟩)

theorem lift_twice {g : Edge Δ → ℤ} (hg : Conformal.Primitive (B Δ) g) :
    degree (lift g) = 2 * degree g := (lift_degree g).trans (balance hg.1)

namespace Forest
open Rectangles.Encoding
variable {K V E : Type} [Fintype K] [Fintype V] [Fintype E]

abbrev Graph (E V : Type) := E → V × V

def Simple (G : Graph E V) :=
  (∀ i, (G i).1 ≠ (G i).2) ∧ Function.Injective G ∧
  ∀ i j, G i ≠ (G j).swap

def Incidence (G : Graph E V) (f : V → ℕ) := ∑ i, (f (G i).1 + f (G i).2)
def sums (d : V → ℕ) (G : Graph E V) (g : ℕ → ℕ) := ∑ i, g (d (G i).1 + d (G i).2)

def Valid (d : V → ℕ) (G : Graph E V) :=
  Simple G ∧ ∀ f, Incidence G f = ∑ i, d i * f i

def inside (a b : ℕ) := 1 < a ∧ 1 < b
instance (a b : ℕ) : Decidable (inside a b) := by unfold inside; infer_instance

def Allowed (Δ a : ℕ) := a = 1 ∨ (2 ≤ a ∧ a ≤ 2*Δ ∧ a%2 = 0)

def label (a b : ℕ) (ha : Allowed Δ a) (hb : Allowed Δ b)
    (h : inside a b) : Edge Δ :=
  ⟨(⟨min (a/2) (b/2),by unfold Allowed at *; omega⟩,
    ⟨max (a/2) (b/2),by unfold Allowed at *; omega⟩),
    by unfold inside at h; simp [Fin.le_def]; omega⟩

variable (d : V → ℕ) (hd : ∀ i, Allowed Δ (d i))

def kind (hd : ∀ i, Allowed Δ (d i)) (e : V × V) : Option (Edge Δ) :=
  if h : inside (d e.1) (d e.2) then some (label _ _ (hd _) (hd _) h) else none

omit [Fintype V] in
theorem swap_kind (e : V × V) : kind d hd e.swap = kind d hd e := by
  simp only [kind,Prod.fst_swap,Prod.snd_swap]
  split <;> split
  · congr 1
    apply Subtype.ext
    simp [label,min_comm,max_comm]
  all_goals unfold inside at *; tauto

def table (hd : ∀ i, Allowed Δ (d i)) (G : Graph E V) (e : Edge Δ) :=
  ∑ i, if kind d hd (G i) = some e then 1 else 0

def score (f g : ℕ → ℕ) (a b : ℕ) :=
  if inside a b then f (a/2) + f (b/2) + g ((a+b)/2) else 0

omit [Fintype V] in
theorem table_sum (G : Graph E V) (f g : ℕ → ℕ) :
    model (table d hd G) f g = ∑ i, score f g (d (G i).1) (d (G i).2) := by
  unfold model table
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let a := d (G i).1
  let b := d (G i).2
  have ha : Allowed Δ a := hd _
  have hb : Allowed Δ b := hd _
  by_cases h : inside a b
  · have e : kind d hd (G i) = some (label a b ha hb h) := dite_eq_left h
    simp only [e,Option.some.injEq,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    change f (min (a/2) (b/2)) + f (max (a/2) (b/2)) +
      g (min (a/2) (b/2) + max (a/2) (b/2)) = score f g a b
    rw [score,ite_eq_left h,min_add_max,show a/2+b/2 = (a+b)/2 by
      unfold Allowed at ha hb; unfold inside at h; omega]
    rcases le_total (a/2) (b/2) with l|l
    · rw [min_eq_left l,max_eq_right l]
    · rw [min_eq_right l,max_eq_left l,add_comm (f _)]
  · have e : kind d hd (G i) = none := dite_eq_right h
    simp [e,score,show ¬ inside (d (G i).1) (d (G i).2) from h]

def evenTest (f : ℕ → ℕ) (s : ℕ) := if s%2 = 0 then f (s/2) else 0
def oddTest (f : ℕ → ℕ) (s : ℕ) := if s%2 = 1 then f (s/2) else 0

theorem split_score {a b : ℕ} (ha : Allowed Δ a) (hb : Allowed Δ b) (ne : a+b ≠ 2)
    (f g : ℕ → ℕ) : score f g a b + oddTest f (a+b) =
    evenTest f a + evenTest f b + evenTest g (a+b) := by
  unfold score oddTest evenTest
  unfold inside
  rcases ha with rfl|⟨_,_,pa⟩ <;> rcases hb with rfl|⟨_,_,pb⟩
  · omega
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by decide),ite_eq_left pb,
      ite_eq_right (by omega),show (1+b)/2 = b/2 by omega]; omega
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left pa,ite_eq_right (by decide),
      ite_eq_right (by omega),show (a+1)/2 = a/2 by omega]; omega
  · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left pa,ite_eq_left pb,ite_eq_left (by omega),add_zero]

theorem recover_table (G H : Graph E V) (vg : Valid d G) (vh : Valid d H)
    (eq : sums d G = sums d H) (no : ∀ i, d (H i).1 + d (H i).2 ≠ 2) :
    model (table d hd G) = model (table d hd H) := by
  have zero : sums d G (pt 2) = 0 := by
    rw [eq]; exact sum_eq_zero fun i _ => ite_eq_right (Ne.symm (no i))
  have ng (i) : d (G i).1 + d (G i).2 ≠ 2 := by
    have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero i (mem_univ _)
    simpa [pt,eq_comm] using t
  funext f g
  have iden (X : Graph E V) (vx : Valid d X) (nx : ∀ i, d (X i).1 + d (X i).2 ≠ 2) :
      model (table d hd X) f g + sums d X (oddTest f) =
      (∑ i, d i * evenTest f (d i)) + sums d X (evenTest g) := by
    rw [table_sum,← vx.2 (fun i => evenTest f (d i))]
    unfold sums Incidence
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => split_score (hd _) (hd _) (nx i) f g
  have t := iden G vg ng
  rw [eq,← iden H vh no] at t
  exact Nat.add_right_cancel t

def removed (G H : Graph E V) : ℕ := by
  classical
  exact (univ.filter fun i => ¬ ∃ j, H j = G i ∨ H j = (G i).swap).card

omit [Fintype V] in
theorem deletion (G H : Graph E V) (dis : ∀ w, table d hd G w = 0 ∨ table d hd H w = 0) :
    ∑ w, table d hd G w ≤ removed G H := by
  classical
  unfold removed table
  rw [sum_comm,card_filter]
  apply sum_le_sum
  intro i _
  cases e : kind d hd (G i) with
  | none => simp
  | some w =>
    have nz (X : Graph E V) (j) (hj : kind d hd (X j) = some w) : table d hd X w ≠ 0 :=
      (sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,by simp [hj]⟩).ne'
    have no : ¬ ∃ j, H j = G i ∨ H j = (G i).swap := by
      rintro ⟨j,hj⟩
      apply nz H j _ ((dis w).resolve_left (nz G i e))
      rcases hj with hj|hj
      · rw [hj,e]
      · rw [hj,swap_kind,e]
    rw [ite_eq_left no]
    simp

def PathStep (d : V → ℕ) (k : ℕ) (G H : Graph E V) :=
  Valid d G ∧ Valid d H ∧ sums d G = sums d H ∧ removed G H ≤ k

theorem obstruction (hm : 0 < m) (h : 88*m+11 ≤ Δ) (G H : Graph E V)
    (vg : Valid d G) (no : ∀ i, d (G i).1 + d (G i).2 ≠ 2)
    (tg : table d hd G = tab h neg) (th : table d hd H = tab h pos)
    {k : ℕ} (path : Relation.ReflTransGen (PathStep d k) G H) :
    14*2^m-12 ≤ k := by
  by_contra small
  have aux (X) (p : Relation.ReflTransGen (PathStep d k) G X) :
      sums d X = sums d G ∧ table d hd X = tab h neg := by
    induction p with
    | refl => exact ⟨rfl,tg⟩
    | @tail Y Z _ s ih =>
      have eq := s.2.2.1.symm.trans ih.1
      refine ⟨eq,?_⟩
      have r := recover_table d hd Z G s.2.1 vg eq no
      rw [tg] at r
      rcases only hm h _ r with e|e
      · exact e
      have b := deletion d hd Y Z (by rw [ih.2,e]; exact Curvature.disjoint h)
      rw [ih.2] at b
      have t := congrFun (congrFun (same hm h) (fun _ => 0)) (fun _ => 1)
      simp [model,size_pos hm h] at t
      exact (small (t.trans_le (b.trans s.2.2.2))).elim
  exact distinct hm h ((aux H path).2.symm.trans th)

abbrev Centers (K : Type) := K ⊕ K
abbrev Leaves (a : Centers K → ℕ) := Σ i, Fin (2*a i-1)
abbrev Vert (a : Centers K → ℕ) := Centers K ⊕ Leaves a
abbrev Slots (a : Centers K → ℕ) := K ⊕ Leaves a

variable (a : Centers K → ℕ) (p : Equiv.Perm (Centers K))
def deg : Vert a → ℕ := Sum.elim (fun i => 2*a i) (fun _ => 1)
def forest : Graph (Slots a) (Vert a) :=
  Sum.elim (fun i => (.inl (p (.inl i)),.inl (p (.inr i)))) (fun i => (.inl i.1,.inr i))

omit [Fintype K] in
theorem simple : Simple (forest a p) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i) <;> simp [forest]
  · rintro (i|i) (j|j) <;> simp [forest]
  · rintro (i|i) (j|j) <;> simp [forest]

theorem valid (ha : ∀ i, 0 < a i) : Valid (deg a) (forest a p) := by
  refine ⟨simple a p,fun f => ?_⟩
  rw [Incidence,Fintype.sum_sum_type,Fintype.sum_sum_type (f := fun i => deg a i * f i)]
  simp only [forest,deg,Sum.elim_inl,Sum.elim_inr,one_mul,sum_add_distrib]
  have ep := Equiv.sum_comp p (fun i => f (.inl i))
  rw [Fintype.sum_sum_type] at ep
  rw [ep,← add_assoc]
  congr 1
  rw [Fintype.sum_sigma,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← one_add_mul,show 1+(2*a i-1) = 2*a i by have := ha i; omega]

omit [Fintype K] in
theorem no_two (ha : ∀ i, 0 < a i) (i : Slots a) :
    deg a (forest a p i).1 + deg a (forest a p i).2 ≠ 2 := by
  cases i with
  | inl i =>
    have := ha (p (.inl i))
    have := ha (p (.inr i))
    simp [deg,forest]; omega
  | inr i =>
    have := ha i.1
    simp [deg,forest]

def centers (x : K → Edge Δ) : Centers K → ℕ :=
  Sum.elim (fun i => u (x i)) (fun i => v (x i))

omit [Fintype K] in
theorem centers_pos (x : K → Edge Δ) (i) : 0 < centers x i := by
  cases i with
  | inl i => exact (bounds (x i)).1
  | inr i => exact (bounds (x i)).1.trans_le (bounds (x i)).2.1

omit [Fintype K] in
theorem allowed (x : K → Edge Δ) (i) : Allowed Δ (deg (centers x) i) := by
  rcases i with (j|j)
  · right
    have := centers_pos x j
    have h : centers x j ≤ Δ := by
      cases j with
      | inl i => exact (bounds (x i)).2.1.trans (bounds (x i)).2.2
      | inr i => exact (bounds (x i)).2.2
    change 2 ≤ 2*centers x j ∧ 2*centers x j ≤ 2*Δ ∧ 2*centers x j%2 = 0
    omega
  · exact Or.inl rfl

theorem matching_table (hd' : ∀ i, Allowed Δ (deg a i))
    (x : K → Edge Δ) (e : ∀ i, centers x i = a (p i)) :
    table (deg a) hd' (forest a p) = push x (unit K) := by
  funext w
  rw [table,Fintype.sum_sum_type]
  have core (i : K) : kind (deg a) hd' (forest a p (.inl i)) = some (x i) := by
    have b := bounds (x i)
    have l : a (p (.inl i)) = u (x i) := (e _).symm
    have r : a (p (.inr i)) = v (x i) := (e _).symm
    unfold kind
    split
    · congr 1
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;>
        simp [label,forest,deg,l,r,u,v,(x i).property.2]
    · rename_i hn
      simp [inside,deg,forest,l,r] at hn
      omega
  have leaf (i : Leaves a) : kind (deg a) hd' (forest a p (.inr i)) = none := by
    simp [kind,inside,forest,deg]
  simp [core,leaf,push,unit]

theorem align (x y : K → Edge Δ)
    (h : model (push y (unit K)) = model (push x (unit K))) :
    ∃ p : Equiv.Perm (Centers K), ∀ i, centers y i = centers x (p i) := by
  apply perm_of_counts
  intro k
  have t := congrFun (congrFun h (fun n => if n = k then 1 else 0)) (fun _ => 0)
  unfold model at t
  rw [push_sum,push_sum] at t
  rw [Fintype.card_subtype,Fintype.card_subtype,card_filter,card_filter,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  simpa only [centers,unit,sum_add_distrib,one_mul,add_zero,Sum.elim_inl,Sum.elim_inr] using! t

theorem same_sums (x y : K → Edge Δ) (e : ∀ i, centers y i = centers x (p i))
    (h : model (push y (unit K)) = model (push x (unit K))) :
    sums (deg (centers x)) (forest (centers x) p) =
      sums (deg (centers x)) (forest (centers x) (Equiv.refl _)) := by
  funext g
  have t := congrFun (congrFun h (fun _ => 0)) (fun n => g (2*n))
  unfold model at t
  rw [push_sum,push_sum] at t
  rw [sums,sums,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [forest,Sum.elim_inl,Sum.elim_inr,deg,Equiv.refl_apply,← e,add_left_inj]
  simpa [unit,centers,mul_add] using t

theorem present (z : Edge Δ → ℕ) (e : K ≃ Copies z) :
    push (fun i => (e i).1) (unit K) = z := by
  funext w
  refine Eq.trans ?_ (congrFun (push_self z) w)
  exact Equiv.sum_comp e (fun i => 1 * if i.1 = w then 1 else 0)

theorem forests (hm : 0 < m) (h : 88*m+11 ≤ Δ) :
    ∃ (K : Type) (_ : Fintype K) (a : Centers K → ℕ) (p : Equiv.Perm (Centers K)),
    let G := forest a (Equiv.refl _)
    let H := forest a p
    (∀ i, deg a i ≤ 2*Δ) ∧ Valid (deg a) G ∧ Valid (deg a) H ∧
      sums (deg a) G = sums (deg a) H ∧
      ∀ k, Relation.ReflTransGen (PathStep (deg a) k) G H → 14*2^m-12 ≤ k := by
  let X := tab h neg
  let Y := tab h pos
  have c : Fintype.card (Copies X) = Fintype.card (Copies Y) := by
    have t := congrFun (congrFun (same hm h) (fun _ => 0)) (fun _ => 1)
    simpa [Copies,X,Y,Fintype.card_sigma,model] using t.symm
  let r := Fintype.equivOfCardEq c
  let x : Copies X → Edge Δ := fun i => i.1
  let y : Copies X → Edge Δ := fun i => (r i).1
  have ex : push x (unit _) = X := push_self X
  have ey : push y (unit _) = Y := present Y r
  have he : model (push y (unit _)) = model (push x (unit _)) := by
    rw [ex,ey]; exact same hm h
  obtain ⟨p,ep⟩ := align x y he
  refine ⟨Copies X,inferInstance,centers x,p,fun i => ?_,valid _ _ (centers_pos x),
    valid _ _ (centers_pos x),(same_sums p x y ep he).symm,fun k path => ?_⟩
  · have := allowed x i
    unfold Allowed at this
    omega
  · exact obstruction _ (allowed x) hm h _ _ (valid _ _ (centers_pos x))
      (no_two _ _ (centers_pos x))
      ((matching_table _ _ _ x (fun _ => rfl)).trans ex)
      ((matching_table _ _ _ y ep).trans ey) path

theorem labelled (hm : 0 < m) (h : 176*m+22 ≤ Δ) :
    ∃ (K : Type) (_ : Fintype K) (a : Centers K → ℕ) (p : Equiv.Perm (Centers K)),
    let G := forest a (Equiv.refl _)
    let H := forest a p
    (∀ i, deg a i ≤ Δ) ∧ Valid (deg a) G ∧ Valid (deg a) H ∧
      sums (deg a) G = sums (deg a) H ∧
      ∀ k, Relation.ReflTransGen (PathStep (deg a) k) G H → 14*2^m-12 ≤ k := by
  obtain ⟨K,inst,a,p,b,g,j,s,r⟩ := forests hm (Δ := Δ/2) (by omega)
  exact ⟨K,inst,a,p,fun i => (b i).trans (by omega),g,j,s,r⟩

end Forest

theorem exponential (Δ : ℕ) : upper Δ ≤ (2:ℝ)^(12*Δ) := by
  have e (n : ℕ) : (n : ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have a : Fintype.card (Edge Δ) ≤ Δ * Δ := by
    rw [edge_count]
    cases Δ with
    | zero => decide
    | succ n =>
      have := Nat.mul_le_mul_left (n+1) (show n+1+1 ≤ 2*(n+1) by omega)
      rw [← mul_assoc,mul_comm (n+1) 2,mul_assoc] at this
      omega
  have b : (Fintype.card (Edge Δ) : ℝ) ≤ 2^Δ * 2^Δ :=
    (show (Fintype.card (Edge Δ) : ℝ) ≤ (Δ : ℝ)*Δ by exact_mod_cast a).trans
      (mul_self_le_mul_self (by positivity) (e Δ))
  have c : (3*Δ : ℝ) ≤ 2^(3*Δ) := by simpa using e (3*Δ)
  have d : Real.sqrt 5 ^ (3*Δ-1) ≤ ((2:ℝ)^2)^(3*Δ) := by
    apply le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt 5 ≤ 2^2 by rw [Real.sqrt_le_iff]; norm_num) _)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold upper
  refine (mul_le_mul (mul_le_mul b c (by positivity) (by positivity)) d
    (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem asymptotic (h : 99 ≤ Δ) :
    Bounded (model (Δ := Δ)) (2^(12*Δ)) ∧
    (∀ k, Bounded (model (Δ := Δ)) k → 2^((Δ-11)/88) ≤ k) ∧
    ∃ g, Conformal.Primitive (B Δ) g ∧ 2^((Δ-11)/88) ≤ degree g := by
  have hm : 0 < (Δ-11)/88 := by omega
  have hd : 88*((Δ-11)/88)+11 ≤ Δ := by omega
  have pow : 1 ≤ 2^((Δ-11)/88) := one_le_pow₀ (by decide)
  obtain ⟨g,hg,e⟩ := primitive_lower hm hd
  refine ⟨markov_upper (by omega) ?_,fun k hk => ?_,g,hg,by omega⟩
  · refine (exponential Δ).trans ?_
    push_cast
    linarith [show (0:ℝ) ≤ 2^(12*Δ) by positivity]
  · have := lower hm hd hk
    omega

theorem lifted_symmetric (v) (hv : v ∈ lifted A) : -v ∈ lifted A := by
  obtain ⟨g,hg,rfl⟩ := hv
  refine ⟨-g,⟨by rw [mulVec_neg,hg.1,neg_zero],neg_ne_zero.mpr hg.2.1,?_⟩,?_⟩
  · intro w hw nw part
    have e := hg.2.2 (-w) (by rw [mulVec_neg,hw,neg_zero]) (neg_ne_zero.mpr nw)
      (fun i => by have t := part i; simp only [Pi.neg_apply] at *; omega)
    rw [← e,neg_neg]
  · funext i
    cases i <;> simp [lift]

theorem law_exponential (h : 99 ≤ Δ) :
    (∀ v ∈ lifted (B Δ), degree v ≤ 2^(12*Δ)) ∧
    ∃ v ∈ lifted (B Δ), 2 * 2^((Δ-11)/88) ≤ degree v := by
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    rw [lift_twice hg]
    exact_mod_cast (upper_bound (by omega) hg).trans (exponential Δ)
  · obtain ⟨g,hg,le⟩ := (asymptotic h).2.2
    exact ⟨_,⟨g,hg,rfl⟩,by rw [lift_twice hg]; omega⟩

end
end TemporalFiber.Graphs
