module
public import TemporalFiber.Functional
public import TemporalFiber.Potential
public import TemporalFiber.GreedyRank
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TemporalFiber.MinimumBox
noncomputable section
open Submodule
variable {T n : ℕ}

abbrev Cell (T : ℕ) := Boundary T × Bool × Bool

def ind (a b x y : Bool) : ℚ := if x = a ∧ y = b then 1 else 0

def cell (k : Cell T) : V T :=
  ⟨_, edge_mem_V k.1 (ind k.2.1 k.2.2)⟩

def proj (k : Cell T) : Q T := (U T).mkQ (cell k)

def bit (i : Fin T) : V T :=
  featureEquiv T (0,fun j => if j = i then 1 else 0,0)

theorem bit_apply (i : Fin T) (w : Word T) : (bit i).val w = bitQ (w i) := by
  change features T _ w = _
  simp [features]

theorem cell_apply (t : Boundary T) (a b : Bool) (w : Word T) :
    (cell (t,a,b)).val w = ind a b (w (left t)) (w (right t)) := rfl

variable (M : Margins n T)

def cost (k : Cell T) : ℕ :=
  let t := k.1
  match k.2 with
  | (false,false) => n + M.d t - (M.c (left t) + M.c (right t))
  | (false,true) => M.c (right t) - M.d t
  | (true,false) => M.c (left t) - M.d t
  | (true,true) => M.d t

def Local : Prop := ∀ t, M.d t ≤ M.c (left t) ∧ M.d t ≤ M.c (right t) ∧
    M.c (left t) + M.c (right t) ≤ n + M.d t

private theorem target_edge (t : Boundary T) (q : Bool → Bool → ℚ) :
    D M ⟨_,edge_mem_V t q⟩ =
    q false false * n + ((q true false - q false false)*M.c (left t) +
      (q false true - q false false)*M.c (right t)) +
      (q true true - q true false - q false true + q false false)*M.d t := by
  let c : FeatureCoeffs T := (q false false, fun i =>
    (if i = left t then q true false - q false false else 0) +
    (if i = right t then q false true - q false false else 0),
    fun u => if u = t then q true true - q true false - q false true + q false false else 0)
  have e : (⟨_,edge_mem_V t q⟩ : V T) = featureEquiv T c := by
    apply Subtype.ext
    change _ = features T c
    funext w
    simp [c, features, add_mul, ite_mul, Finset.sum_add_distrib]
    cases w (left t) <;> cases w (right t) <;> simp [bitQ]; ring
  rw [e,D_features]
  simp [c, add_mul, ite_mul, Finset.sum_add_distrib]

theorem target (h : Local M) (k : Cell T) : D M (cell k) = cost M k := by
  rcases k with ⟨t,a,b⟩
  obtain ⟨hl,hr,hz⟩ := h t
  unfold cell
  rw [target_edge]
  cases a <;> cases b <;> simp [ind,cost,Nat.cast_sub hl,Nat.cast_sub hr,Nat.cast_sub hz] <;> ring

def Admissible (f : V T) := ∀ w, ∃ z : ℕ, f.val w = z

theorem integer_edges (hT : 2 ≤ T) (f : V T) (hf : Admissible f) :
    ∃ r : Boundary T → Bool → Bool → ℤ, (∀ t a b, 0 ≤ r t a b) ∧
      ∀ w, f.val w = ∑ t, (r t (w (left t)) (w (right t)) : ℚ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hT
  obtain ⟨c,rfl⟩ := (featureEquiv _).surjective f
  choose z hz using hf
  have he (w) : features (m+2) c w = ((z w : ℤ) : ℚ) := by
    rw [Int.cast_natCast]; exact hz w
  obtain ⟨⟨a,ha⟩,hb,hd⟩ := integral_features c _ he
  choose b hb using hb
  choose d hd using hd
  let t₀ : Boundary (m+2) := ⟨0,by omega⟩
  let q := fun (t : Boundary (m+2)) (x y : Bool) =>
    (if t = t₀ then a + b (left t) * (x.toNat : ℤ) else 0) +
      b (right t) * y.toNat + d t * ((x.toNat : ℤ) * y.toNat)
  have eq (w : Word (m+2)) : features (m+2) c w =
      ∑ t, (q t (w (left t)) (w (right t)) : ℚ) := by
    simp only [features, LinearMap.coe_mk, AddHom.coe_mk,q,bitQ,ha,hb,hd,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,apply_ite (Int.cast : ℤ → ℚ),
      Int.cast_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Fin.sum_univ_succ (fun i : Fin (m+2) => (b i : ℚ) * (w i).toNat), ← add_assoc]
    rfl
  have hn (w : Word (m+2)) : 0 ≤ ∑ t, q t (w (left t)) (w (right t)) := by
    have H := (eq w).symm.trans (he w)
    have e : ∑ t, q t (w (left t)) (w (right t)) = (z w : ℤ) := by exact_mod_cast H
    rw [e]; omega
  obtain ⟨r,hr,er⟩ := reweightEdges hT q hn
  refine ⟨r,hr,fun w => ?_⟩
  change features (m+2) c w = _
  rw [eq, ← Int.cast_sum, er, Int.cast_sum]


theorem decompose (hT : 2 ≤ T) (f : V T) (hf : Admissible f) :
    ∃ r : Cell T → ℕ, f = ∑ k, (r k : ℚ) • cell k := by
  obtain ⟨r,hr,he⟩ := integer_edges hT f hf
  refine ⟨fun k => (r k.1 k.2.1 k.2.2).toNat, ?_⟩
  apply Subtype.ext
  funext w
  rw [he, Fintype.sum_prod_type]
  simp only [Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, cell_apply]
  cases w (left t) <;> cases w (right t) <;> simp [ind, ← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg (hr _ _ _)]

theorem target_sum (h : Local M) (r : Cell T → ℕ) :
    D M (∑ k, (r k : ℚ) • cell k) = (↑(∑ k, r k * cost M k) : ℚ) := by
  simp [map_sum, target M h]

theorem threshold (hT : 2 ≤ T) (h : Local M) (L : List (Cell T)) (all : ∀ k, k ∈ L)
    (u : ℕ) (f : V T) (hf : Admissible f) (hu : D M f ≤ u) :
    (U T).mkQ f ∈ spanList proj (low (cost M) u L) := by
  obtain ⟨r,e⟩ := decompose hT f hf
  rw [e,target_sum M h] at hu
  have H : ∑ k, r k * cost M k ≤ u := by exact_mod_cast hu
  rw [e,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  by_cases z : r k = 0
  · simp [z]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨k,?_,rfl⟩
  have hk : cost M k ≤ u := calc
    _ ≤ r k * cost M k := by simpa using Nat.mul_le_mul_right (cost M k) (Nat.one_le_iff_ne_zero.mpr z)
    _ ≤ ∑ i, r i * cost M i := Finset.single_le_sum (f := fun i => r i * cost M i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ ≤ _ := H
  simp [low,all,hk]


theorem cell_admissible (k : Cell T) : Admissible (cell k) := by
  intro w
  refine ⟨if w (left k.1) = k.2.1 ∧ w (right k.1) = k.2.2 then 1 else 0, ?_⟩
  change ind _ _ _ _ = _
  unfold ind
  split <;> simp

theorem step_bit (t : Boundary T) :
    bit (right t) - bit (left t) = cell (t,false,true) - cell (t,true,false) := by
  apply Subtype.ext
  funext w
  change (bit _).val w - (bit _).val w = (cell _).val w - (cell _).val w
  rw [bit_apply,bit_apply,cell_apply,cell_apply]
  cases w (left t) <;> cases w (right t) <;> simp [bitQ,ind]

theorem score_sum : (∑ i : Fin T, bit i) = affineScore T (0,1) := by
  apply Subtype.ext
  funext w
  simp [Finset.sum_apply,bit_apply,affineScore_apply,weight,bitQ]

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

theorem kill_bits (hT : 2 ≤ T) (F : V T →ₗ[ℚ] E)
    (h : ∀ t : Boundary T, F (cell (t,false,true)) = 0 ∧ F (cell (t,true,false)) = 0)
    (hs : F (affineScore T (0,1)) = 0) (i : Fin T) : F (bit i) = 0 := by
  cases T with
  | zero => omega
  | succ n =>
    have e (j : Fin (n+1)) : F (bit j) = F (bit 0) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have a := congrArg F (step_bit (T := n+1) j)
        rw [map_sub,map_sub,(h j).1,(h j).2,sub_zero] at a
        exact (sub_eq_zero.mp a).trans ih
    rw [← score_sum,map_sum] at hs
    simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hs
    rw [e]
    have z : ((n+1 : ℕ) : ℚ) • F (bit 0) = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using hs
    exact (smul_eq_zero.mp z).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem kill_all (hT : 2 ≤ T) (F : V T →ₗ[ℚ] E)
    (h : ∀ t : Boundary T, F (cell (t,false,true)) = 0 ∧ F (cell (t,true,false)) = 0)
    (ha : ∀ p, F (affineScore T p) = 0) (f : V T) : F f = 0 := by
  have hb := kill_bits hT F h (ha (0,1))
  have hh (t : Boundary T) : F (cell (t,true,true)) = 0 := by
    have e : cell (t,true,true) = bit (left t) - cell (t,true,false) := by
      apply Subtype.ext
      funext w
      change (cell _).val w = (bit _).val w - (cell _).val w
      rw [cell_apply,bit_apply,cell_apply]
      cases w (left t) <;> cases w (right t) <;> simp [bitQ,ind]
    rw [e,map_sub,hb,(h t).2,sub_zero]
  obtain ⟨c,rfl⟩ := (featureEquiv T).surjective f
  have e : featureEquiv T c = affineScore T (c.1,0) +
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
  rw [e]
  simp [map_sum,ha,hb,hh]

theorem switch_span (hT : 2 ≤ T) (L : List (Cell T))
    (hm : ∀ t : Boundary T, (t,false,true) ∈ L ∧ (t,true,false) ∈ L) :
    spanList proj L = ⊤ := by
  let S := spanList proj L
  let F := S.mkQ.comp (U T).mkQ
  have mem (k : Cell T) (hk : k ∈ L) : F (cell k) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨k,hk,rfl⟩)
  have aff (p) : F (affineScore T p) = 0 := by
    have e : (U T).mkQ (affineScore T p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
    exact (congrArg S.mkQ e).trans (map_zero _)
  apply top_unique
  intro y _
  obtain ⟨f,rfl⟩ := (U T).mkQ_surjective y
  exact (Submodule.Quotient.mk_eq_zero S).mp (kill_all hT F
    (fun t => ⟨mem _ (hm t).1,mem _ (hm t).2⟩) aff f)


theorem threshold_eq (hT : 2 ≤ T) (h : Local M) (L : List (Cell T)) (all : ∀ k, k ∈ L)
    (u : ℕ) :
    span ℚ ((U T).mkQ '' {f | Admissible f ∧ D M f ≤ u}) =
      spanList proj (low (cost M) u L) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨f,⟨hf,hu⟩,rfl⟩
    exact threshold M hT h L all u f hf hu
  · apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    have a : cost M k ≤ u := of_decide_eq_true (List.mem_filter.mp hk).2
    apply subset_span
    exact ⟨cell k, ⟨cell_admissible k, by rw [target M h]; exact_mod_cast a⟩, rfl⟩

theorem optimal {β : Type*} (hT : 2 ≤ T) (h : Local M)
    {L : List (Cell T)} (all : ∀ k, k ∈ L) (hs : WeightSorted (cost M) L)
    (f : β → V T) (c : β → ℕ) (B : List β)
    (hf : ∀ b ∈ B, Admissible (f b)) (hc : ∀ b ∈ B, D M (f b) = c b)
    (hb : spanList (fun b => (U T).mkQ (f b)) B = ⊤) :
    boxProd (cost M) (select proj L) ≤ boxProd c B := by
  apply prod_le_of_threshold_span proj (cost M) c (fun b => (U T).mkQ (f b)) hs
    (switch_span hT L (fun _ => ⟨all _,all _⟩)) hb
  intro u
  apply span_le.mpr
  rintro _ ⟨b,hb',rfl⟩
  obtain ⟨hm,hle⟩ := List.mem_filter.mp hb'
  apply threshold M hT h L all u _ (hf b hm)
  rw [hc b hm]
  exact_mod_cast of_decide_eq_true hle

def switches (T : ℕ) : List (Cell T) :=
  (Finset.univ : Finset (Boundary T)).toList.flatMap fun t => [(t,false,true),(t,true,false)]

def H := ∑ t : Boundary T, (cost M (t,false,true) + cost M (t,true,false))

def Gsw := ∏ t : Boundary T, (1 + cost M (t,false,true)) * (1 + cost M (t,true,false))

theorem switch_product : boxProd (cost M) (switches T) = Gsw M := by
  unfold boxProd switches Gsw
  rw [← Finset.prod_map_toList]
  generalize (Finset.univ : Finset (Boundary T)).toList = l
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.prod_cons,List.cons_append,List.nil_append]
    rw [ih, mul_assoc]

theorem switch_bound : Gsw M ≤ 2 ^ H M := by
  unfold Gsw H
  rw [← Finset.prod_map_toList, ← Finset.sum_map_toList]
  generalize (Finset.univ : Finset (Boundary T)).toList = l
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ih
    all_goals rw [Nat.add_comm]; exact Nat.lt_two_pow_self

theorem minimum_box (hT : 2 ≤ T) (h : Local M) {L : List (Cell T)}
    (all : ∀ k, k ∈ L) (hs : WeightSorted (cost M) L) :
    spanList proj (select proj L) = ⊤ ∧
    (select proj L).length = 2*T-2 ∧
    boxProd (cost M) (select proj L) ≤ Gsw M ∧ Gsw M ≤ 2 ^ H M := by
  have ht := switch_span hT L (fun _ => ⟨all _,all _⟩)
  refine ⟨(span_select proj L).trans ht, ?_, ?_, switch_bound M⟩
  · rw [← finrank_select, ht, finrank_top, finrank_Q hT]
  · rw [← switch_product]
    apply optimal M hT h all hs cell (cost M) (switches T)
      (fun k _ => cell_admissible k) (fun k _ => target M h k)
    apply switch_span hT
    intro t
    simp [switches]

/- Targets are read on the original feature, before taking its class. -/
open Classical in
def counter (f : V T) : ℕ :=
  if h : ∃ z : ℕ, D M f = z then h.choose else 0

theorem counter_spec (hT : 2 ≤ T) (h : Local M) {f : V T} (hf : Admissible f) :
    D M f = counter M f := by
  have ex : ∃ z : ℕ, D M f = z := by
    obtain ⟨r,e⟩ := decompose hT f hf
    rw [e]
    exact ⟨_,target_sum M h r⟩
  unfold counter
  rw [dite_eq_left ex]
  exact ex.choose_spec

def ordered : List (Cell T) :=
  Finset.univ.toList.mergeSort (fun i j => decide (cost M i ≤ cost M j))

theorem ordered_all (k : Cell T) : k ∈ ordered M := by
  simp [ordered]

theorem ordered_sorted : WeightSorted (cost M) (ordered M) := by
  have t := List.pairwise_mergeSort (le := fun i j => decide (cost M i ≤ cost M j))
    (fun i j k => by simp; omega)
    (fun i j => by simp; omega) Finset.univ.toList
  simpa [WeightSorted,ordered] using t

def greedy := select proj (ordered M)
def Gstar := boxProd (cost M) (greedy M)

/-- Theorem 1, with no realization assumption or supplied comparison costs. -/
theorem theorem_one (hT : 2 ≤ T) (h : Local M) :
    spanList proj (greedy M) = ⊤ ∧ (greedy M).length = 2*T-2 ∧
    Gstar M ≤ Gsw M ∧ Gsw M ≤ 2 ^ H M ∧
    ∀ B : List (V T), (∀ f ∈ B, Admissible f) →
      spanList (U T).mkQ B = ⊤ → Gstar M ≤ boxProd (counter M) B := by
  obtain ⟨hs,hl,hg,hw⟩ := minimum_box M hT h (ordered_all M) (ordered_sorted M)
  refine ⟨hs,hl,hg,hw,?_⟩
  intro B hf hb
  exact optimal M hT h (ordered_all M) (ordered_sorted M) id (counter M) B hf
    (fun f hm => counter_spec M hT h (hf f hm)) hb

theorem local_of_realizes {X : Panel n T} (h : realizes X M) : Local M :=
  h.local_bounds

end
end TemporalFiber.MinimumBox
