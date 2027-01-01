module
public import TemporalFiber.MinimumBox
public import TemporalFiber.Blocks
public import TemporalFiber.RowDP

@[expose] public section
namespace TemporalFiber.Compressed
noncomputable section
open MinimumBox Blocks Submodule Module
variable {n T q : ℕ} {M : Margins n T} {C : Margins n q}

def affine (l : Fin q → ℕ) : (ℚ × ℚ) →ₗ[ℚ] V q :=
  (featureEquiv q).toLinearMap.comp (show (ℚ × ℚ) →ₗ[ℚ] FeatureCoeffs q from {
    toFun := fun p => (p.1, fun i => p.2 * l i, 0)
    map_add' := by intros; simp [add_mul]; rfl
    map_smul' := by intros; simp [mul_assoc]; rfl })

theorem affine_apply (l : Fin q → ℕ) (p : ℚ × ℚ) (w : Word q) :
    (affine l p).val w = p.1 + p.2 * weighted l w := by
  change features q (p.1,fun i => p.2 * l i,0) w = _
  simp [features, weighted, bitQ, Finset.mul_sum, mul_assoc]

abbrev W (l : Fin q → ℕ) := LinearMap.range (affine l)
abbrev Space (l : Fin q → ℕ) := V q ⧸ W l
def project (l : Fin q → ℕ) (k : Cell q) := (W l).mkQ (cell k)
def chosen (l : Fin q → ℕ) (C : Margins n q) := select (project l) (ordered C)
def GL (l : Fin q → ℕ) (C : Margins n q) := boxProd (cost C) (chosen l C)

theorem dim (hq : 0 < q) {l : Fin q → ℕ} (hl : ∀ i, 0 < l i) :
    finrank ℚ (Space l) = 2*q-2 := by
  have inj : Function.Injective (affine l) := by
    intro p r e
    have E (w) := congrArg (fun f : V q => f.val w) e
    simp only [affine_apply] at E
    have a : p.1 = r.1 := by simpa [weighted,zeroWord] using E (zeroWord q)
    have b := E (singleWord ⟨0,hq⟩)
    rw [a,add_right_inj] at b
    have pos : 0 < weighted l (singleWord ⟨0,hq⟩) := by
      unfold weighted
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨0,hq⟩,Finset.mem_univ _,
        by simp [singleWord,hl]⟩
    exact Prod.ext a (mul_right_cancel₀ (by exact_mod_cast pos.ne') b)
  have hw : finrank ℚ (W l) = 2 := by
    rw [W,LinearMap.finrank_range_of_inj inj]; simp
  have hv : finrank ℚ (V q) = 2*q := by
    rw [V,LinearMap.finrank_range_of_inj (features_injective q)]
    simp [FeatureCoeffs,finrank_prod,Boundary]; omega
  have h := (W l).finrank_quotient_add_finrank
  rw [hw,hv] at h
  unfold Space
  omega

theorem basis_formula (c : FeatureCoeffs T) :
    featureEquiv T c = affineScore T (c.1,0) +
      (∑ i, c.2.1 i • bit i) + ∑ t, c.2.2 t • cell (t,true,true) := by
  apply Subtype.ext
  funext w
  change features T c w = _
  simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply,smul_eq_mul,bit_apply,cell_apply,
    affineScore_apply,zero_mul,add_zero,features,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  cases w (left t) <;> cases w (right t) <;> simp [bitQ,ind]

variable (L : Layout T q) (hm : Matches L M C)
include hm in
theorem restrict_exists (f : V T) :
    ∃ g : V q, (∀ w : Word q, g.val w = f.val (w ∘ L.block)) ∧ D C g = D M f := by
  have edge (t : Boundary T) : ∃ g : V q,
      (∀ w : Word q, g.val w = (cell (t,true,true)).val (w ∘ L.block)) ∧ D C g = M.d t := by
    by_cases e : L.block (left t) = L.block (right t)
    · refine ⟨bit (L.block (left t)), ?_, ?_⟩
      · intro w
        rw [bit_apply,cell_apply,Function.comp_apply,Function.comp_apply,e]
        cases w (L.block (right t)) <;> simp [bitQ,ind]
      · rw [bit,D_features,← (hm.inside t e).1,hm.cols]
        simp [ite_mul]
    obtain ⟨j,a,b,d⟩ := hm.cross t e
    refine ⟨cell (j,true,true),fun w => by simp [cell_apply,a,b],?_⟩
    have eq : cell (j,true,true) = featureEquiv q (0,0,fun i => if i = j then 1 else 0) := by
      apply Subtype.ext
      funext w
      change _ = features q _ w
      simp [features,ite_mul,cell_apply]
      cases w (left j) <;> cases w (right j) <;> simp [bitQ,ind]
    rw [eq,D_features,d]
    simp [ite_mul]
  choose g hg dg using edge
  obtain ⟨c,rfl⟩ := (featureEquiv T).surjective f
  refine ⟨affineScore q (c.1,0) + (∑ i, c.2.1 i • bit (L.block i)) +
    ∑ t, c.2.2 t • g t,?_,?_⟩
  · intro w
    rw [basis_formula]
    simp [Finset.sum_apply,bit_apply,hg,affineScore_apply]
  · have dc : D C (affineScore q (c.1,0)) = c.1 * n := by
      change D C (featureEquiv q (c.1,fun _ => 0,0)) = _
      simp [D_features]
    simp only [map_add,dc,map_sum,map_smul,dg,D_features,smul_eq_mul]
    simp [bit,D_features,ite_mul,hm.cols]

def restrictMap (hm : Matches L M C) : V T →ₗ[ℚ] V q where
  toFun f := (restrict_exists L hm f).choose
  map_add' f g := by
    apply Subtype.ext
    funext w
    rw [(restrict_exists L hm _).choose_spec.1]
    simp [(restrict_exists L hm _).choose_spec.1]
  map_smul' a f := by
    apply Subtype.ext
    funext w
    rw [(restrict_exists L hm _).choose_spec.1]
    simp [(restrict_exists L hm _).choose_spec.1]

theorem restrict_apply (f : V T) (w : Word q) :
    (restrictMap L hm f).val w = f.val (w ∘ L.block) :=
  (restrict_exists L hm f).choose_spec.1 w

theorem restrict_affine (p) : restrictMap L hm (affineScore T p) = affine (len L) p := by
  apply Subtype.ext
  funext w
  rw [restrict_apply,affineScore_apply,affine_apply]
  rw [show weight (w ∘ L.block) = weighted (len L) w from weight_expand L (fun _ : Fin 1 => w) 0]

def down (hm : Matches L M C) : Q T →ₗ[ℚ] Space (len L) :=
  (U T).mapQ (W (len L)) (restrictMap L hm) (by
    rintro _ ⟨p,rfl⟩
    exact ⟨p,(restrict_affine L hm p).symm⟩)

def liftEdge (hm : Matches L M C) (k : Cell q) : Cell T :=
  ((hm.covers k.1).choose,k.2)

theorem lift_spec (k : Cell q) :
    restrictMap L hm (cell (liftEdge L hm k)) = cell k ∧
    cost M (liftEdge L hm k) = cost C k := by
  rcases k with ⟨j,a,b⟩
  obtain ⟨x,y,d⟩ := (hm.covers j).choose_spec
  constructor
  · apply Subtype.ext
    funext w
    simp [restrict_apply,liftEdge,cell_apply,x,y]
  · cases a <;> cases b <;> simp [cost,liftEdge,x,y,d,hm.cols]

theorem down_onto : Function.Surjective (down L hm) := by
  intro y
  obtain ⟨f,rfl⟩ := (W (len L)).mkQ_surjective y
  obtain ⟨c,rfl⟩ := (featureEquiv q).surjective f
  choose r hr using L.onto
  have b (i) : restrictMap L hm (bit (r i)) = bit i := by
    apply Subtype.ext
    funext w
    simp [restrict_apply,bit_apply,hr]
  have a : restrictMap L hm (affineScore T (c.1,0)) = affineScore q (c.1,0) := by
    apply Subtype.ext
    funext w
    simp [restrict_apply,affineScore_apply]
  refine ⟨(U T).mkQ (affineScore T (c.1,0) + (∑ i, c.2.1 i • bit (r i)) +
    ∑ j, c.2.2 j • cell (liftEdge L hm (j,true,true))), ?_⟩
  rw [basis_formula]
  change (W _).mkQ (restrictMap L hm _) = _
  congr 1
  simp only [map_add,map_sum,map_smul,a,b,(lift_spec L hm _).1]

theorem cross_unique {s t : Boundary T}
    (a : L.block (left s) = L.block (left t))
    (b : L.block (right s) = L.block (right t))
    (e : L.block (left s) ≠ L.block (right s)) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (e (le_antisymm (L.mono (show left s ≤ right s by exact Nat.le_succ _))
      ((L.mono (show right s ≤ left t from h)).trans_eq a.symm))).elim
  · exact h
  · exact (e (le_antisymm (L.mono (show left s ≤ right s by exact Nat.le_succ _))
      (b.trans_le (L.mono (show right t ≤ left s from h))))).elim

def internal (L : Layout T q) := (switches T).filter fun k =>
  decide (L.block (left k.1) = L.block (right k.1))

theorem internal_ker (hT : 2 ≤ T) (hq : 0 < q) :
    spanList proj (internal L) = LinearMap.ker (down L hm) := by
  have sub : spanList proj (internal L) ≤ LinearMap.ker (down L hm) := by
    apply span_le.mpr
    rintro _ ⟨⟨t,a,b⟩,hk,rfl⟩
    change (t,a,b) ∈ internal L at hk
    simp [internal,switches] at hk
    have z : restrictMap L hm (cell (t,a,b)) = 0 := by
      apply Subtype.ext
      funext w
      rw [restrict_apply,cell_apply,Function.comp_apply,Function.comp_apply,hk.2]
      rcases hk.1 with ⟨_,⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩⟩ <;> cases w (L.block (right t)) <;> rfl
    change (W _).mkQ (restrictMap L hm (cell (t,a,b))) = 0
    rw [z,map_zero]
  let B := (switches q).map (liftEdge L hm)
  have top : spanList proj (internal L ++ B) = ⊤ := by
    apply switch_span hT
    intro t
    by_cases e : L.block (left t) = L.block (right t)
    · simp [internal,switches,e]
    obtain ⟨j,x,y,_⟩ := hm.cross t e
    obtain ⟨u,v,_⟩ := (hm.covers j).choose_spec
    have eq := cross_unique L (x.trans u.symm) (y.trans v.symm) e
    constructor
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(j,false,true),by simp [switches],
        by simp [liftEdge,← eq]⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(j,true,false),by simp [switches],
        by simp [liftEdge,← eq]⟩)
  have bl : B.length = 2*q-2 := by
    simp [B,switches,List.length_flatMap,Boundary]
    omega
  have bound := (select_sublist proj B).length_le
  rw [← finrank_select,bl] at bound
  have sup : spanList proj (internal L) ⊔ spanList proj B = ⊤ := by
    rw [← top]
    unfold spanList
    rw [← span_union, ← Set.image_union]
    congr 2
    ext; simp
  have d := Submodule.finrank_sup_add_finrank_inf_eq (spanList proj (internal L)) (spanList proj B)
  rw [sup,finrank_top] at d
  have r := (down L hm).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (down_onto L hm),finrank_top,dim hq (positive L)] at r
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

theorem ker_low (hT : 2 ≤ T) (hq : 0 < q) (u : ℕ) :
    LinearMap.ker (down L hm) ≤ spanList proj (low (cost M) u (ordered M)) := by
  rw [← internal_ker L hm hT hq]
  apply span_mono
  apply Set.image_mono
  rintro ⟨t,a,b⟩ hk
  change (t,a,b) ∈ internal L at hk
  simp [internal,switches] at hk
  obtain ⟨x,y⟩ := hm.inside t hk.2
  rcases hk.1 with ⟨_,⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩⟩ <;>
    simp [low,ordered_all,cost,x,y]

include hm in
theorem localC (h : Local M) : Local C := by
  intro j
  obtain ⟨t,x,y,d⟩ := hm.covers j
  simpa only [hm.cols,x,y,d] using h t

theorem threshold_map (hq : 2 ≤ q) (h : Local M) (u : ℕ) :
    (spanList proj (low (cost M) u (ordered M))).map (down L hm) =
    spanList (project (len L)) (low (cost C) u (ordered C)) := by
  unfold spanList
  rw [Submodule.map_span]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
    change k ∈ low (cost M) u (ordered M) at hk
    simp [low,ordered_all] at hk
    let g := restrictMap L hm (cell k)
    have hg : Admissible g := fun w => by
      unfold g
      rw [restrict_apply]
      exact cell_admissible k _
    obtain ⟨r,e⟩ := decompose hq g hg
    have ht : D C g = cost M k :=
      ((restrict_exists L hm (cell k)).choose_spec.2).trans (target M h k)
    rw [e,target_sum C (localC L hm h)] at ht
    have H : ∑ j, r j * cost C j ≤ u := (Nat.cast_injective (R := ℚ) ht).trans_le hk
    change (W _).mkQ g ∈ _
    rw [e,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    by_cases z : r j = 0
    · simp [z]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨j,?_,rfl⟩
    have hj : cost C j ≤ u := calc
      _ ≤ r j * cost C j := by simpa using Nat.mul_le_mul_right (cost C j) (Nat.one_le_iff_ne_zero.mpr z)
      _ ≤ ∑ i, r i * cost C i := Finset.single_le_sum (f := fun i => r i * cost C i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ _ := H
    simp [low,ordered_all,hj]
  · apply span_mono
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨_,⟨liftEdge L hm k,?_,rfl⟩,?_⟩
    · simpa [low,ordered_all,(lift_spec L hm k).2] using hk
    · exact congrArg (W (len L)).mkQ (lift_spec L hm k).1

theorem threshold_rank (hT : 2 ≤ T) (hq : 2 ≤ q) (h : Local M) (u : ℕ) :
    (low (cost M) u (greedy M)).length =
    (low (cost C) u (chosen (len L) C)).length + finrank ℚ (LinearMap.ker (down L hm)) := by
  let S := spanList proj (low (cost M) u (ordered M))
  let f := down L hm
  have e : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun hx =>
      ⟨⟨x,ker_low L hm hT (by omega) u hx⟩,hx,rfl⟩⟩
  rw [greedy,chosen,length_low_select _ _ _ (ordered_sorted M),
    length_low_select _ _ _ (ordered_sorted C), ← threshold_map L hm hq h u]
  have d := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq S,e] at d
  exact d.symm

theorem full (l : Fin q → ℕ) (hl : ∀ i, 0 < l i) (hq : 0 < q) (C : Margins n q) :
    spanList (project l) (chosen l C) = ⊤ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [chosen,span_select]
  let S := spanList (project l) (ordered C)
  let F := S.mkQ.comp (W l).mkQ
  have mem (k : Cell (m+1)) : F (cell k) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨k,ordered_all C k,rfl⟩)
  have aff (p) : F (affine l p) = 0 := by
    have e : (W l).mkQ (affine l p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
    exact (congrArg S.mkQ e).trans (map_zero _)
  have hb (i : Fin (m+1)) : F (bit i) = 0 := by
    have eq (j : Fin (m+1)) : F (bit j) = F (bit ⟨0,hq⟩) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have e := congrArg F (step_bit (T := (m+1)) j)
        rw [map_sub,map_sub,mem,mem,sub_zero] at e
        exact (sub_eq_zero.mp e).trans ih
    have score : affine l (0,1) = ∑ j, (l j : ℚ) • bit j := by
      apply Subtype.ext
      funext w
      simp [affine_apply,weighted,Finset.sum_apply,bit_apply,bitQ]
    have a := aff (0,1)
    rw [score,map_sum] at a
    simp only [map_smul,eq,← Finset.sum_smul] at a
    have pos : 0 < ∑ j, l j := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨⟨0,hq⟩,Finset.mem_univ _,hl _⟩
    rw [eq]
    exact (smul_eq_zero.mp a).resolve_left (by exact_mod_cast pos.ne')
  apply top_unique
  intro y _
  obtain ⟨f,rfl⟩ := (W l).mkQ_surjective y
  obtain ⟨c,rfl⟩ := (featureEquiv (m+1)).surjective f
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change F _ = 0
  have a : affineScore (m+1) (c.1,0) = affine l (c.1,0) := by
    apply Subtype.ext
    funext w
    simp [affine_apply,affineScore_apply]
  rw [basis_formula,a]
  simp [map_sum,aff,hb,mem]

private theorem padded {α : Type} (w : α → ℕ) (B : List α) (d : ℕ) :
    boxProd id (List.replicate d 0 ++ B.map w) = boxProd w B ∧
    ∀ u, (low id u (List.replicate d 0 ++ B.map w)).length = (low w u B).length + d := by
  constructor
  · simp [boxProd,List.map_replicate,Function.comp_def]
  · intro u
    simp [low,List.filter_map,Function.comp_def,Nat.add_comm]

private theorem pad_sorted {α : Type} (w : α → ℕ) {B : List α} (hs : WeightSorted w B)
    (d : ℕ) : WeightSorted id (List.replicate d 0 ++ B.map w) := by
  simp [WeightSorted,List.pairwise_append,List.pairwise_map,List.pairwise_replicate]
  exact hs

include hm in
theorem volume (hT : 2 ≤ T) (hq : 2 ≤ q) (h : Local M) : GL (len L) C = Gstar M := by
  let d := finrank ℚ (LinearMap.ker (down L hm))
  let B := List.replicate d 0 ++ (chosen (len L) C).map (cost C)
  have hs : WeightSorted id B := pad_sorted _ ((ordered_sorted C).sublist
    (select_sublist (project (len L)) _)) d
  have ht : WeightSorted (cost M) (greedy M) :=
    (ordered_sorted M).sublist (select_sublist proj _)
  have eq (u) : (low id u B).length = (low (cost M) u (greedy M)).length :=
    ((padded (cost C) (chosen (len L) C) d).2 u).trans (threshold_rank L hm hT hq h u).symm
  have le : B.length = (greedy M).length := by
    let D := B ++ (greedy M).map (cost M)
    have bd (x : ℕ) (hx : x ∈ D) : x ≤ D.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx
    have e := eq D.sum
    rw [low_all id (fun x hx => bd x (List.mem_append_left _ hx)),
        low_all (cost M) (fun x hx => bd _ (List.mem_append_right _ (List.mem_map_of_mem hx)))] at e
    exact e
  unfold GL Gstar
  rw [← (padded (cost C) (chosen (len L) C) d).1]
  exact le_antisymm
    (boxProd_mono _ _ (weights_of_threshold _ _ hs ht le (fun u => (eq u).ge)))
    (boxProd_mono _ _ (weights_of_threshold _ _ ht hs le.symm (fun u => (eq u).le)))

theorem single (l : Fin 1 → ℕ) (A : Margins n 1) :
    chosen l A = [] ∧ GL l A = 1 := by
  have e : ordered A = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun k _ => Fin.elim0 k.1)
  simp [GL,chosen,e,select,boxProd]

theorem one_block (l : Fin 1 → ℕ) (hl : 0 < l 0) (A : Margins n 1) (X : Panel n 1)
    (hr : ∀ i, weighted l (X i) = A.r i) :
    (∀ j, ∑ i, (X i j).toNat = A.c j) ↔
    (Finset.univ.filter fun i => A.r i = l 0).card = A.c 0 := by
  have b (i) : (X i 0).toNat = if A.r i = l 0 then 1 else 0 := by
    rw [← hr]
    simp [weighted]
    cases X i 0 <;> simp [Ne.symm hl.ne']
  simp [b]

include hm in
theorem volume_all (hq : 0 < q) (h : Local M) : GL (len L) C = Gstar M := by
  by_cases big : 2 ≤ q
  · have le := Fintype.card_le_of_surjective _ L.onto
    simp at le
    exact volume L hm (by omega) big h
  have eq : q = 1 := by omega
  subst q
  rw [(single _ _).2]
  by_cases ht : 2 ≤ T
  · have hs : Gsw M = 1 := by
      apply Finset.prod_eq_one
      intro t _
      obtain ⟨a,b⟩ := hm.inside t (Subsingleton.elim _ _)
      simp [cost,a,b]
    apply le_antisymm
    · unfold Gstar boxProd
      exact Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by simp))
    · exact (theorem_one M ht h).2.2.1.trans_eq hs
  · have e : ordered M = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro k _
      have := k.1.isLt
      omega)
    simp [Gstar,greedy,e,select,boxProd]

include hm in
theorem bound (hq : 0 < q) (hT : 2 ≤ T) (h : Local M) : GL (len L) C ≤ 2 ^ H M := by
  rw [volume_all L hm hq h]
  exact (theorem_one M hT h).2.2.1.trans (switch_bound M)

theorem decode (l : Fin q → ℕ) (hl : ∀ i, 0 < l i) (hq : 0 < q)
    (h : Local C) (ht : ∑ i, C.r i = ∑ j, l j * C.c j)
    (Y : Panel n q) (hr : ∀ i, weighted l (Y i) = C.r i) :
    ((∀ j, ∑ i, (Y i j).toNat = C.c j) ∧
      ∀ j : Boundary q, ∑ i, (Y i (left j) && Y i (right j)).toNat = C.d j) ↔
    ∀ k ∈ chosen l C, rowAggregate Y (cell k) = cost C k := by
  let A : Margins n q := { C with r := fun i => weight (Y i) }
  have eq : D A = D C := rfl
  have agg : realizes Y A ↔ rowAggregate Y = D C :=
    (realizes_iff_aggregate (M := A) (X := Y) (fun _ => rfl)).trans (by rw [eq])
  constructor
  · intro hy k _
    rw [agg.mp ⟨fun _ => rfl,hy⟩,target C h]
  intro hy
  let S := cell '' {k | k ∈ chosen l C}
  have hs : span ℚ ((W l).mkQ '' S) = ⊤ := by
    unfold S
    rw [Set.image_image]
    exact full l hl hq C
  have E := congrArg (Submodule.comap (W l).mkQ) hs
  rw [← Submodule.map_span,Submodule.comap_map_eq,Submodule.ker_mkQ,Submodule.comap_top] at E
  have hk : span ℚ S ⊔ W l ≤ LinearMap.ker (rowAggregate Y - D C) := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((hy k hk).trans (target C h k).symm))
    · rintro _ ⟨p,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      change (∑ i, (affine l p).val (Y i)) =
        D C (featureEquiv q (p.1,fun j => p.2 * l j,0))
      rw [D_features]
      simp [affine_apply,hr,Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum,ht,
        mul_assoc,mul_comm (n : ℚ)]
      exact Or.inl (by simp)
  rw [E] at hk
  exact (agg.mpr (sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk)))).2

theorem single_scores (l : Fin 1 → ℕ) (r : ℕ) :
    (∃ w : Word 1, weighted l w = r) ↔ r = 0 ∨ r = l 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    simp [weighted]
    cases w 0 <;> simp
  · rintro (rfl|rfl)
    · exact ⟨fun _ => false,by simp [weighted]⟩
    · exact ⟨fun _ => true,by simp [weighted]⟩

include hm in
theorem expand_decode (hq : 0 < q) (h : Local M)
    (ht : ∑ i, C.r i = ∑ j, len L j * C.c j) (Y : Panel n q) :
    realizes (expand L Y) M ↔ (∀ i, weighted (len L) (Y i) = C.r i) ∧
      ∀ k ∈ chosen (len L) C, rowAggregate Y (cell k) = cost C k := by
  rw [expand_iff L hm,compressed]
  exact and_congr_right (decode _ (positive L) hq (localC L hm h) ht Y)

end
end TemporalFiber.Compressed
