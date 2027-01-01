module
public import TemporalFiber.Lower
public import TemporalFiber.Conformal
public import TemporalFiber.LiftCount

@[expose] public section
namespace TemporalFiber.LabelMoves
noncomputable section
open Moves Lower PanelFrequency LiftCount Frequency Finset Relation
open scoped Classical
variable {n T k : ℕ} {X Y Z : Panel n T} {M : Margins n T} {x y : Frequency T}

def changed (X Y : Panel n T) := univ.filter fun i => X i ≠ Y i
def dist (X Y : Panel n T) := (changed X Y).card
def Edge (M : Margins n T) (k : ℕ) (X Y : Panel n T) :=
  realizes X M ∧ realizes Y M ∧ dist X Y ≤ k
def Connected (T k : ℕ) := ∀ {n} (M : Margins n T) (X Y : Panel n T),
  realizes X M → realizes Y M → ReflTransGen (Edge M k) X Y

theorem matched (h : realizes X M) : Matches M (occ X) := by
  refine ⟨fun j => ?_,funext fun t => (col_occ X t).trans (h.2.1 t),
    funext fun t => (overlap_occ X t).trans (h.2.2 t)⟩
  simp only [score_occ, mult, h.1]

theorem same (a : realizes X M) (b : realizes Y M) : Full T (occ X) = Full T (occ Y) := by
  have u := matched a
  have v := matched b
  simp [Full,summary,funext u.scores,funext v.scores,u.cols,v.cols,u.overlaps,v.overlaps]

theorem lift (a : realizes X M) (h : Full T (occ X) = Full T y) :
    ∃ Y, realizes Y M ∧ occ Y = y := by
  simp only [Full,summary,Prod.mk.injEq] at h
  have u := matched a
  have v : Matches M y := ⟨by rw [← h.1]; exact u.scores,
    h.2.1.symm.trans u.cols,h.2.2.symm.trans u.overlaps⟩
  obtain ⟨Y⟩ := Fintype.card_pos_iff.mp (LiftCount.positive v)
  exact ⟨Y.val,Y.property⟩

theorem reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → Word T) :
    occ (f ∘ e) = occ f := by
  funext w
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem present (x : Frequency T) : ∃ (n : ℕ) (M : Margins n T) (X : Panel n T),
    realizes X M ∧ occ X = x := by
  let X := word x ∘ (Fintype.equivFin (Copies x)).symm
  refine ⟨_,⟨fun i => weight (X i),col id (occ X),overlap id (occ X)⟩,X,
    (realizes_iff rfl rfl rfl).mpr (fun _ => rfl), ?_⟩
  exact (reindex _ _).trans (copies_occ x)

def part (s : Finset (Fin n)) (X : Panel n T) := occ (fun i : s => X i)

theorem split_occ (s : Finset (Fin n)) (X : Panel n T) (w : Word T) :
    occ X w = part s X w + part sᶜ X w := by
  have aux (u : Finset (Fin n)) : part u X w = ∑ i ∈ u, if X i = w then 1 else 0 := by
    rw [← Finset.sum_attach]
    simp [part,occ,Fintype.card_subtype,Finset.univ_eq_attach]
  rw [aux,aux,sum_add_sum_compl]
  simp [occ,Fintype.card_subtype]

theorem restrict_diff (X Y : Panel n T) :
    diff (occ X) (occ Y) = diff (part (changed X Y) X) (part (changed X Y) Y) := by
  let s := changed X Y
  have e : part sᶜ X = part sᶜ Y := by
    unfold part
    congr 1
    funext i
    have hi := i.property
    simpa [s,changed] using hi
  funext w
  unfold diff
  rw [split_occ s X,split_occ s Y,e]
  unfold s
  omega

theorem total {I : Type} [Fintype I] (X : I → Word T) :
    ∑ w, occ X w = Fintype.card I := by simpa using regroup X (fun _ => 1)

theorem project (X Y : Panel n T) :
    degree (diff (occ X) (occ Y)) ≤ dist X Y := by
  rw [restrict_diff]
  apply le_trans (b := ∑ w, part (changed X Y) Y w)
  · exact sum_le_sum fun w _ => by unfold diff; omega
  · simp [part,total,dist]


theorem swap_rows (a : realizes X M) (i j : Fin n) (he : M.r i = M.r j) :
    realizes (X ∘ Equiv.swap i j) M ∧ occ (X ∘ Equiv.swap i j) = occ X ∧
      dist (X ∘ Equiv.swap i j) X ≤ 2 := by
  have e := reindex (Equiv.swap i j) X
  refine ⟨(realizes_iff e (matched a).cols (matched a).overlaps).mpr ?_,e,?_⟩
  · intro l
    simp only [Function.comp_apply,a.1,Equiv.swap_apply_def]
    split_ifs <;> grind
  · apply le_trans (b := ({i,j} : Finset (Fin n)).card)
    · apply card_le_card
      intro l
      simp [changed,Equiv.swap_apply_def]
      grind
    · exact (card_insert_le _ _).trans (by simp)

theorem align {Y : Panel n T} (a : realizes X M) (b : realizes Y M) (hk : 2 ≤ k) :
    ∃ Z, realizes Z M ∧ occ Z = occ Y ∧ dist X Z = degree (diff (occ X) (occ Y)) ∧
      ReflTransGen (Edge M k) Z Y := by
  by_cases h : ∀ w, part (changed X Y) X w = 0 ∨ part (changed X Y) Y w = 0
  · refine ⟨Y,b,rfl,?_,.refl⟩
    rw [restrict_diff,degree_disjoint h]
    simp [part,total,dist]
  push Not at h
  obtain ⟨w,hx,hy⟩ := h
  unfold part occ at hx hy
  obtain ⟨⟨i,hi⟩,ei⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hx)
  obtain ⟨⟨j,hj⟩,ej⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hy)
  change X i = w at ei
  change Y j = w at ej
  have hr : M.r i = M.r j := by rw [← a.1,← b.1,ei,ej]
  obtain ⟨c,e,d⟩ := swap_rows b i j hr
  let U := Y ∘ Equiv.swap i j
  have lt : dist X U < dist X Y := by
    apply card_lt_card
    refine ⟨?_, fun hh => ?_⟩
    · intro l hl
      by_cases li : l = i
      · exact li.symm ▸ hi
      by_cases lj : l = j
      · exact lj.symm ▸ hj
      change l ∈ changed X U at hl
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa [U,Equiv.swap_apply_def,li,lj] using (mem_filter.mp hl).2⟩
    · have := hh hi
      simp [changed,U,ei,ej] at this
  obtain ⟨Z,z,oz,dz,p⟩ := align a c hk
  rw [e] at oz dz
  exact ⟨Z,z,oz,dz,p.tail ⟨c,b,d.trans hk⟩⟩
termination_by dist X Y


theorem forward (hc : Connected T k) : Bounded (Full T) k := by
  refine ⟨{v | degree v ≤ k}, ?_, fun _ h => h⟩
  intro x y h
  obtain ⟨n,M,X,a,rfl⟩ := present x
  obtain ⟨Y,b,rfl⟩ := lift a h
  have aux (U V : Panel n T) (p : ReflTransGen (Edge M k) U V) :
      Moves.Path (Full T) {v | degree v ≤ k} (occ U) (occ V) := by
    induction p with
    | refl => exact .refl
    | @tail A B _ g ih =>
      exact ih.tail ⟨same g.1 g.2.1, Or.inl ((project A B).trans g.2.2)⟩
  exact aux X Y (hc M X Y a b)

theorem backward (hk : 2 ≤ k) (hb : Bounded (Full T) k) : Connected T k := by
  obtain ⟨S,hc,hd⟩ := hb
  intro n M X Y a b
  have aux (y : Frequency T) (p : Moves.Path (Full T) S (occ X) y) :
      ∃ U, realizes U M ∧ occ U = y ∧ ReflTransGen (Edge M k) X U := by
    induction p with
    | refl => exact ⟨X,a,rfl,.refl⟩
    | @tail x y _ g ih =>
      obtain ⟨U,u,rfl,p⟩ := ih
      obtain ⟨V,v,rfl⟩ := lift u g.1
      obtain ⟨Z,z,e,d,_⟩ := align u v hk
      refine ⟨Z,z,e,p.tail ⟨u,z,?_⟩⟩
      rw [d]
      rcases g.2 with l|r
      · exact hd _ l
      rw [degree_balance ((total U).trans (total V).symm)]
      exact hd _ r
  obtain ⟨U,u,e,p⟩ := aux _ (hc _ _ (same a b))
  obtain ⟨Z,z,_,d,q⟩ := align u b hk
  rw [e] at d
  have eq : U = Z := by
    simp [degree,diff,dist] at d
    funext i
    by_contra ne
    have hi : i ∈ changed U Z := by simp [changed,ne]
    simp [d] at hi
  exact p.trans (eq.symm ▸ q : ReflTransGen (Edge M k) U Y)


theorem rigid (h : Edge M k X Y) (hk : k < 2) : X = Y := by
  funext i
  by_contra hi
  have m : i ∈ changed X Y := by simp [changed,hi]
  have l : (changed X Y).card ≤ 1 := h.2.2.trans (by omega)
  have he (j : Fin n) (hj : j ≠ i) : X j = Y j := by
    by_contra ne
    exact hj (card_le_one.mp l j (by simp [changed,ne]) i m)
  apply hi
  funext t
  have s := (h.1.2.1 t).trans (h.2.1.2.1 t).symm
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => (Y j t).toNat)
    (mem_univ i)] at s
  have e : ∑ j ∈ univ.erase i, (X j t).toNat = ∑ j ∈ univ.erase i, (Y j t).toNat :=
    sum_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
  rw [e] at s
  have := Nat.add_right_cancel s
  cases hx : X i t <;> cases hy : Y i t <;> simp_all

theorem two (ht : 2 ≤ T) (hc : Connected T k) : 2 ≤ k := by
  by_contra! hk
  let j : Fin 2 → Fin T := Fin.castLE ht
  let A : Panel 2 T := fun i t => decide (t = j i)
  let N : Margins 2 T := ⟨fun i => weight (A i),col id (occ A),overlap id (occ A)⟩
  have a : realizes A N := (realizes_iff rfl rfl rfl).mpr (fun _ => rfl)
  have e : N.r 0 = N.r 1 := by
    have f (i : Fin 2) (t : Fin T) : (A i t).toNat = if t = j i then 1 else 0 := by
      simp [A]; split <;> simp_all
    simp [N,weight,f]
  have b := (swap_rows a 0 1 e).1
  have aux (B : Panel 2 T) (p : ReflTransGen (Edge N k) A B) : A = B := by
    induction p with
    | refl => rfl
    | tail _ g ih => exact ih.trans (rigid g hk)
  have bad := congrFun (congrFun (aux _ (hc N _ _ a b)) 0) (j 0)
  have ne : j 0 ≠ j 1 := fun h => by have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
  simp [A,ne] at bad

theorem iff_bounded (ht : 2 ≤ T) : Connected T k ↔ 2 ≤ k ∧ Bounded (Full T) k :=
  ⟨fun h => ⟨two ht h, forward h⟩,fun h => backward h.1 h.2⟩



open Conformal

abbrev Rows (T : ℕ) := Fin (T+1) ⊕ Fin T ⊕ Boundary T

def matrix (T : ℕ) : Matrix (Rows T) (Word T) ℤ :=
  Matrix.of fun j w => match j with
  | .inl i => if weight w = i.val then 1 else 0
  | .inr (.inl i) => (w i).toNat
  | .inr (.inr i) => (w (left i) && w (right i)).toNat

theorem fibers (x y : Frequency T) :
    Full T x = Full T y ↔ totals (matrix T) x = totals (matrix T) y := by
  have s (z : Frequency T) (j : Fin (T+1)) :
      totals (matrix T) z (.inl j) = (score id z j : ℤ) := by
    simp [totals,Matrix.mulVec,dotProduct,score,matrix,mul_comm]
  have c (z : Frequency T) (j : Fin T) :
      totals (matrix T) z (.inr (.inl j)) = (col id z j : ℤ) := by
    simp [totals,Matrix.mulVec,dotProduct,col,matrix,mul_comm]
  have d (z : Frequency T) (j : Boundary T) :
      totals (matrix T) z (.inr (.inr j)) = (overlap id z j : ℤ) := by
    simp [totals,Matrix.mulVec,dotProduct,overlap,matrix,mul_comm]
  simp only [Full,summary,Prod.mk.injEq]
  constructor
  · rintro ⟨hs,hc,hd⟩
    funext i
    rcases i with i | i | i <;> simp [s,c,d,hs,hc,hd]
  · intro h
    refine ⟨funext fun j => ?_,funext fun j => ?_,funext fun j => ?_⟩
    · by_cases hj : T < j
      · rw [score_outside _ hj,score_outside _ hj]
      simpa only [s,Int.ofNat_inj] using congrFun h (.inl ⟨j,by omega⟩)
    · simpa only [c,Int.ofNat_inj] using congrFun h (.inr (.inl j))
    · simpa only [d,Int.ofNat_inj] using congrFun h (.inr (.inr j))

theorem exists_bound (T : ℕ) : ∃ k, Bounded (Full T) k := by
  let f (w : Word T) := ∑ i, realA (matrix T) i w ^ 2
  let C := 1 + ∑ w, f w
  have hf (w) : 0 ≤ f w := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun w _ => hf w)
  have he (w) : f w ≤ C^2 := by
    have a := single_le_sum (f := f) (fun w _ => hf w) (mem_univ w)
    exact a.trans ((le_add_of_nonneg_left zero_le_one).trans (by
      change C ≤ C^2
      nlinarith))
  obtain ⟨k,hk⟩ := exists_nat_gt (Fintype.card (Word T) * rayBound (matrix T) C)
  obtain ⟨S,hS,hb⟩ := Conformal.bounded (matrix T) hc he hk.le
  refine ⟨k,S,fun a b e => ?_,hb⟩
  have hs : Step (Full T) S = Step (totals (matrix T)) S := by
    funext u v
    simp only [Step,fibers]
  unfold Moves.Path
  rw [hs]
  exact hS a b ((fibers a b).mp e)

def Basis (T k : ℕ) := {v : Word T → ℤ | (matrix T).mulVec v = 0 ∧
  degree v ≤ k ∧ degree (-v) ≤ k}

theorem finite_basis (T k : ℕ) : (Basis T k).Finite := by
  let f (u : Word T → Fin (2*k+1)) (w : Word T) := ((u w).val : ℤ) - k
  apply (Set.finite_range f).subset
  intro v hv
  have b (u : Word T → ℤ) (h : degree u ≤ k) (w) : u w ≤ k := by
    have := (single_le_sum (f := fun i => (u i).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ w)).trans h
    omega
  have l (w) : -(k : ℤ) ≤ v w := by
    have h := b (-v) hv.2.2 w
    simp only [Pi.neg_apply] at h
    omega
  refine ⟨fun w => ⟨(v w + k).toNat, by have := b v hv.2.1 w; omega⟩, ?_⟩
  funext w
  simp only [f]
  have := l w
  omega


theorem balanced (h : Full T x = Full T y) : degree (diff x y) = degree (diff y x) := by
  obtain ⟨n,M,X,a,rfl⟩ := present x
  obtain ⟨Y,_,rfl⟩ := lift a h
  exact degree_balance ((total X).trans (total Y).symm)

theorem finite_iff : Bounded (Full T) k ↔ Connects (Full T) (Basis T k) := by
  refine ⟨?_,fun c => ⟨_,c,fun _ h => h.2.1⟩⟩
  rintro ⟨S,c,b⟩ u v h
  have p := c u v h
  clear h
  induction p with
  | refl => exact .refl
  | @tail a d _ g ih =>
    refine ih.tail ⟨g.1,Or.inl ?_⟩
    have e := (fibers a d).mp g.1
    have l : degree (diff a d) ≤ k := g.2.elim (b _) (fun r => (balanced g.1).trans_le (b _ r))
    exact ⟨(Matrix.mulVec_sub (matrix T) (fun i => (d i : ℤ)) (fun i => (a i : ℤ))).trans
      (sub_eq_zero.mpr e.symm),l,by rw [← diff_swap,← balanced g.1]; exact l⟩

def μ (T : ℕ) := Nat.find (exists_bound T)

theorem minimum (ht : 2 ≤ T) :
    IsLeast {k | Bounded (Full T) k} (μ T) ∧
    IsLeast {k | Connected T k} (max 2 (μ T)) := by
  have b : Bounded (Full T) (μ T) := Nat.find_spec (exists_bound T)
  have m (j) (h : Bounded (Full T) j) : μ T ≤ j := Nat.find_min' (exists_bound T) h
  refine ⟨⟨b,fun j h => m j h⟩,backward (le_max_left _ _) ?_,
    fun j h => max_le (two ht h) (m j (forward h))⟩
  obtain ⟨S,c,d⟩ := b
  exact ⟨S,c,fun v hv => (d v hv).trans (le_max_right _ _)⟩


/-- Two different classes with disjoint supports disagree at every label. -/
theorem all_rows (h : ∀ w, occ X w = 0 ∨ occ Y w = 0) : dist X Y = n := by
  have e : changed X Y = univ := by
    ext i
    simp only [changed,mem_filter,mem_univ,true_and,iff_true]
    intro hi
    have a : 0 < occ X (X i) := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
    have b : 0 < occ Y (X i) := Fintype.card_pos_iff.mpr ⟨⟨i,hi.symm⟩⟩
    exact (h (X i)).elim a.ne' b.ne'
  simp [dist,e]

/-- Retain a prefix and suffix of a witnessing path around a full change. -/
theorem crossing (a : realizes X M)
    (only : ∀ z, Full T z = Full T (occ X) → z = occ X ∨ z = y)
    (hd : ∀ w, occ X w = 0 ∨ y w = 0)
    (p : ReflTransGen (Edge M k) X Y) (ne : occ Y ≠ occ X) :
    ∃ A B, ReflTransGen (Edge M k) X A ∧ Edge M k A B ∧
      ReflTransGen (Edge M k) B Y ∧ occ A = occ X ∧ occ B = y ∧ dist A B = n := by
  induction p with
  | refl => exact (ne rfl).elim
  | @tail A B p g ih =>
    by_cases ha : occ A = occ X
    · have hb := (only _ (same g.2.1 a)).resolve_left ne
      exact ⟨A,B,p,g,.refl,ha,hb,all_rows (by rw [ha,hb]; exact hd)⟩
    obtain ⟨U,V,q,e,r,h⟩ := ih ha
    exact ⟨U,V,q,e,r.tail g,h⟩

open Witness Rectangles

theorem two_point {m t : ℕ} (hm : 0 < m) (h : 64*m+7 ≤ t+1) :
    ∃ (n : ℕ) (M : Margins n (t+1)) (X Y : Panel n (t+1)),
      n = 14 * 2^m - 12 ∧ realizes X M ∧ realizes Y M ∧
      occ X = Witness.image h neg ∧ occ Y = Witness.image h pos ∧ dist X Y = n ∧
      ∀ k, ReflTransGen (Edge M k) X Y → n ≤ k := by
  obtain ⟨n,M,X,a,hx⟩ := present (Witness.image h neg)
  obtain ⟨Y,b,hy⟩ := lift a (by rw [hx]; exact (same_image hm h).symm :
    Full (t+1) (occ X) = Full (t+1) (Witness.image h pos))
  have massEq : ((∑ w, Witness.image h neg w : ℕ) : ℤ) = 14 * 2^m - 12 :=
    (image_mass h neg (fun _ _ _ => le_max_right _ _)).trans (mass_neg hm)
  rw [← hx,total,Fintype.card_fin] at massEq
  have hp : (1 : ℤ) ≤ 2^m := one_le_pow₀ (by decide)
  have eq : n + 12 = 14 * 2^m := by
    exact_mod_cast (show (n : ℤ) + 12 = 14 * 2^m by omega)
  have hd : ∀ w, occ X w = 0 ∨ occ Y w = 0 := by
    rw [hx,hy]; exact Witness.disjoint h
  refine ⟨n,M,X,Y,by omega,a,b,hx,hy,all_rows hd,?_⟩
  intro k p
  have ne : occ Y ≠ occ X := by
    intro e
    rw [e] at hd
    have z := all_rows (X := X) (Y := X) hd
    simp [dist,changed] at z
    omega
  obtain ⟨A,B,_,g,_,_,_,d⟩ := crossing a (by rw [hx,hy]; exact full_only hm h) hd p ne
  exact d ▸ g.2.2

end
end TemporalFiber.LabelMoves
