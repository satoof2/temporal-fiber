module
public import TemporalFiber.Costs

@[expose] public section
noncomputable section
namespace TemporalFiber.SparseReach
open Blocks MinimumBox Finset
open scoped Classical
variable {n T q : ℕ} {M : Margins n T}

/-- A maximal contraction leaves no flat boundary between blocks. -/
def Maximal (L : Layout T q) (M : Margins n T) :=
  ∀ t : Boundary T, flat M t → L.block (left t) = L.block (right t)

theorem blocks_bound {L : Layout T q} {C : Margins n q}
    (hm : Matches L M C) (h : Local M) (maximal : Maximal L M) : q ≤ H M + 1 := by
  let cuts := univ.filter fun t : Boundary T => ¬flat M t
  have low : q - 1 ≤ cuts.card := by
    choose f hf using hm.covers
    have inj : Function.Injective f := by
      intro i j e
      have eq := (hf i).1.symm.trans ((congrArg (fun t => L.block (left t)) e).trans (hf j).1)
      exact Fin.ext (congrArg (fun j : Fin q => j.val) eq)
    have sub : univ.image f ⊆ cuts := by
      intro t ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
      have e := maximal _ he
      rw [(hf j).1,(hf j).2.1] at e
      exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val e)
    simpa [card_image_of_injective _ inj,Boundary] using card_le_card sub
  have high : cuts.card ≤ H M := by
    unfold cuts H
    rw [card_filter]
    apply sum_le_sum
    intro t _
    have bounds := h t
    by_cases hf : flat M t
    · simp [hf]
    · simp only [hf,not_false_eq_true,ite_true,cost]
      unfold flat at hf
      omega
  omega

def switchesAt (w : Word T) (t : Boundary T) : ℕ :=
  if w (left t) = w (right t) then 0 else 1

theorem switch_sum {X : Panel n T} (h : realizes X M) :
    (∑ i, ∑ t, switchesAt (X i) t) = H M := by
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  obtain ⟨_,a,b,_⟩ := h.transition_cells t
  simp only [cost,← a,← b,transitionCount,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold switchesAt
  cases X i (left t) <;> cases X i (right t) <;> decide

theorem switch_exists (w : Word T) (h : weight w ≠ 0 ∧ weight w ≠ T) :
    ∃ t, w (left t) ≠ w (right t) := by
  by_contra! he
  cases T with
  | zero => simp [weight] at h
  | succ k =>
    have same (i : Fin (k+1)) : w i = w 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => exact (he j).symm.trans ih
    have e : w = fun _ => w 0 := funext same
    have hw : weight w = (k+1) * (w 0).toNat := by
      conv => lhs; rw [e]
      simp [weight]
    cases hb : w 0 <;> simp [hb] at hw <;> omega

theorem nonconstant_bound {X : Panel n T} (h : realizes X M) :
    Preprocess.m M ≤ H M := by
  rw [← switch_sum h,Preprocess.m,Fintype.card_subtype,card_filter]
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    unfold Preprocess.keep at hi
    rw [← h.1 i] at hi
    obtain ⟨t,ht⟩ := switch_exists _ hi
    exact le_trans (by simp [switchesAt,ht] : 1 ≤ switchesAt (X i) t)
      (single_le_sum (f := switchesAt (X i)) (fun _ _ => Nat.zero_le _) (mem_univ t))
  · exact Nat.zero_le _


open Compressed
variable (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q)

abbrev Index := Fin (chosen L C).length
def target (j : Index C L) := cost C ((chosen L C).get j)

structure Key where
  used : Index C L → ℕ
  last : Bool
  score : ℕ

def root : Key C L := ⟨fun _ => 0,false,0⟩

def pos (i : Fin n) (j : Fin q) := i.val*q + j.val

theorem pos_inj {i r : Fin n} {j t : Fin q} (he : pos i j = pos r t) :
    i = r ∧ j = t := by
  have h (a : Fin n) (b : Fin q) : (finProdFinEquiv (a,b)).val = pos a b := by
    simp [finProdFinEquiv,pos,Nat.mul_comm,Nat.add_comm]
  exact Prod.mk.inj (finProdFinEquiv.injective (Fin.ext ((h i j).trans (he.trans (h r t).symm))))

theorem pos_lt (i : Fin n) (j : Fin q) : pos i j < n*q := by
  have := Nat.mul_le_mul_right q i.isLt
  rw [Nat.succ_mul] at this
  unfold pos
  omega

def delta (j : Fin q) (a b : Bool) (e : Cell q) : ℕ :=
  if j = right e.1 ∧ a = e.2.1 ∧ b = e.2.2 then 1 else 0

def advance (j : Fin q) (s : Key C L) (b : Bool) : Key C L :=
  ⟨fun f => s.used f + delta j s.last b ((chosen L C).get f),
    b,if j.val+1 = q then 0 else s.score + L j * b.toNat⟩

def remaining (j : Fin q) := ∑ t : Fin q, if j < t then L t else 0

def allowed (i : Fin n) (j : Fin q) (s : Key C L) (b : Bool) : Prop :=
  let u := s.score + L j * b.toNat
  p i j b ∧ u ≤ C.r i ∧ C.r i ≤ u + remaining L j ∧
    ∀ f, (advance C L j s b).used f ≤ target C L f

inductive Path (X : Panel n q) : ℕ → Key C L → Prop
  | start : Path X 0 (root C L)
  | next {s : Key C L} (i : Fin n) (j : Fin q) :
    Path X (pos i j) s → allowed C L p i j s (X i j) →
    Path X (pos i j + 1) (advance C L j s (X i j))

def paid (X : Panel n q) (k : ℕ) (e : Cell q) :=
  ∑ i, if pos i (right e.1) < k ∧ X i (left e.1) = e.2.1 ∧ X i (right e.1) = e.2.2
       then 1 else 0

def partialScore (X : Panel n q) (k : ℕ) (i : Fin n) :=
  ∑ j, if pos i j < k then L j * (X i j).toNat else 0

variable {C L p} {X : Panel n q} {k : ℕ} {s : Key C L}

theorem Path.last_eq (h : Path C L p X k s) (i : Fin n) (j : Fin q)
    (he : pos i j + 1 = k) : s.last = X i j := by
  cases h with
  | start => omega
  | next r t _ _ =>
    obtain ⟨rfl,rfl⟩ := pos_inj (Nat.succ.inj he)
    rfl

theorem paid_step {i : Fin n} {j : Fin q} (h : Path C L p X (pos i j) s) (e : Cell q) :
    paid X (pos i j + 1) e = paid X (pos i j) e + delta j s.last (X i j) e := by
  have aux (r : Fin n) :
      (if pos r (right e.1) < pos i j + 1 ∧ X r (left e.1) = e.2.1 ∧ X r (right e.1) = e.2.2
       then 1 else 0) =
      (if pos r (right e.1) < pos i j ∧ X r (left e.1) = e.2.1 ∧ X r (right e.1) = e.2.2
       then 1 else 0) + if r = i then delta j s.last (X i j) e else 0 := by
    by_cases he : pos r (right e.1) = pos i j
    · obtain ⟨rfl,rfl⟩ := pos_inj he
      have hl := h.last_eq r (left e.1) (by simp [pos,left,right,Nat.add_assoc])
      simp [delta,hl]
    · have hz : (if r = i then delta j s.last (X i j) e else 0) = 0 := by
        split
        · subst r
          have hj : j ≠ right e.1 := by rintro rfl; contradiction
          simp [delta,hj]
        · rfl
      simp only [hz,add_zero,show pos r (right e.1) < pos i j + 1 ↔ pos r (right e.1) < pos i j by omega]
  simpa only [paid,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_congr (s₁ := univ) rfl (fun r _ => aux r)

theorem Path.paid_eq (h : Path C L p X k s) (f : Index C L) :
    s.used f = paid X k ((chosen L C).get f) := by
  induction h with
  | start => simp [root,paid]
  | next i j h _ ih => rw [paid_step h,← ih]; rfl

theorem Path.bound (h : Path C L p X k s) (f : Index C L) : s.used f ≤ target C L f := by
  cases h with
  | start => exact Nat.zero_le _
  | next _ _ _ a => exact a.2.2.2 f


variable {i r : Fin n} {j : Fin q}

theorem before (h : r < i) : r.val*q + q ≤ i.val*q := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right q (show r.val+1 ≤ i.val from h)

theorem part_step (L : Fin q → ℕ) (X : Panel n q) (i r : Fin n) (j : Fin q) :
    partialScore L X (pos i j + 1) r = partialScore L X (pos i j) r +
      if r = i then L j * (X i j).toNat else 0 := by
  have aux (t : Fin q) :
      (if pos r t < pos i j + 1 then L t * (X r t).toNat else 0) =
      (if pos r t < pos i j then L t * (X r t).toNat else 0) +
        if t = j then (if r = i then L j * (X i j).toNat else 0) else 0 := by
    by_cases he : pos r t = pos i j
    · obtain ⟨rfl,rfl⟩ := pos_inj he
      simp
    · have hz : t = j → r ≠ i := by rintro rfl rfl; contradiction
      by_cases ht : t = j
      · simp only [ht,hz ht,ite_true,ite_false,add_zero]
        subst t
        split_ifs <;> omega
      · simp only [ht,ite_false,add_zero]
        split_ifs <;> omega
  simpa only [partialScore,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_congr (s₁ := univ) rfl (fun t _ => aux t)

theorem last_remaining (L : Fin q → ℕ) (h : j.val+1 = q) : remaining L j = 0 := by
  apply sum_eq_zero
  intro t _
  exact ite_eq_right (by omega)

theorem Path.scores (hq : 0 < q) (h : Path C L p X k s) (r : Fin n) :
    partialScore L X k r = (if r.val*q+q ≤ k then C.r r else 0) +
      (if r.val*q ≤ k ∧ k < r.val*q+q then s.score else 0) := by
  induction h with
  | start =>
    simp [partialScore,root,show ¬ r.val*q+q ≤ 0 by omega]
  | @next s i j _ a ih =>
    rw [part_step,ih]
    have endScore : j.val+1 = q → s.score + L j * (X i j).toNat = C.r i := by
      intro e
      have hu := a.2.2.1
      rw [last_remaining L e,add_zero] at hu
      exact le_antisymm a.2.1 hu
    simp only [advance,pos]
    rcases lt_trichotomy r i with hr|hr|hr
    · have hb := before (q := q) hr
      simp [hr.ne, show r.val*q+q ≤ i.val*q+j.val by omega,
        show r.val*q+q ≤ i.val*q+j.val+1 by omega,
        show ¬ i.val*q+j.val < r.val*q+q by omega,
        show ¬ i.val*q+j.val+1 < r.val*q+q by omega]
    · subst r
      by_cases he : j.val+1 = q
      · simp [Nat.add_assoc,he,j.isLt,not_le.mpr j.isLt,endScore he]
      · have hj : j.val+1 < q := by omega
        simp [Nat.add_assoc,he,j.isLt,hj,not_le.mpr j.isLt,not_le.mpr hj]
    · have hb := before (q := q) hr
      by_cases he : j.val+1 = q
      · simp [Ne.symm hr.ne,he,show ¬r.val*q+q ≤ i.val*q+j.val by omega,
          show ¬r.val*q+q ≤ i.val*q+j.val+1 by omega,show ¬r.val*q ≤ i.val*q+j.val by omega]
      · simp [Ne.symm hr.ne,show ¬r.val*q+q ≤ i.val*q+j.val by omega,
          show ¬r.val*q+q ≤ i.val*q+j.val+1 by omega,show ¬r.val*q ≤ i.val*q+j.val by omega,
          show ¬r.val*q ≤ i.val*q+j.val+1 by omega]


theorem Path.change {Y : Panel n q} (h : Path C L p X k s)
    (eq : ∀ i j, pos i j < k → Y i j = X i j) : Path C L p Y k s := by
  induction h with
  | start => exact .start
  | next i j _ a ih =>
    rw [← eq i j (Nat.lt_succ_self _)] at a ⊢
    exact .next i j (ih fun r t ht => eq _ _ (Nat.lt_succ_of_lt ht)) a

def children (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q)
    (i : Fin n) (j : Fin q) (s : Key C L) : Finset (Key C L) :=
  (univ.filter (allowed C L p i j s)).image (advance C L j s)

def layer (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) :
    ℕ → Finset (Key C L)
  | 0 => {root C L}
  | k+1 => if h : k < n*q then
      let ij := finProdFinEquiv.symm (⟨k,h⟩ : Fin (n*q))
      (layer C L p k).biUnion (children C L p ij.1 ij.2)
    else ∅

theorem layer_next (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q)
    (i : Fin n) (j : Fin q) :
    layer C L p (pos i j+1) = (layer C L p (pos i j)).biUnion (children C L p i j) := by
  have e : (⟨pos i j,pos_lt i j⟩ : Fin (n*q)) = finProdFinEquiv (i,j) := by
    ext
    simp [finProdFinEquiv,pos,Nat.mul_comm,Nat.add_comm]
  rw [layer,dite_eq_left (pos_lt i j),e,Equiv.symm_apply_apply]

theorem Path.mem (h : Path C L p X k s) : s ∈ layer C L p k := by
  induction h with
  | start => simp [layer]
  | next i j _ a ih =>
    rw [layer_next]
    exact mem_biUnion.mpr ⟨_,ih,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩⟩

theorem layer_path (hs : s ∈ layer C L p k) : ∃ X, Path C L p X k s := by
  induction k generalizing s with
  | zero =>
    simp [layer] at hs
    subst s
    exact ⟨fun _ _ => false,.start⟩
  | succ k ih =>
    by_cases hk : k < n*q
    · obtain ⟨⟨i,j⟩,e⟩ := finProdFinEquiv.surjective (⟨k,hk⟩ : Fin (n*q))
      have he : pos i j = k := by
        simpa [pos,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using congrArg Fin.val e
      subst k
      rw [layer_next] at hs
      obtain ⟨z,hz,ht⟩ := mem_biUnion.mp hs
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      obtain ⟨X,hX⟩ := ih hz
      let Y : Panel n q := fun r t => if pos r t = pos i j then b else X r t
      have hy : Path C L p Y (pos i j) z :=
        hX.change (by intro r t h; simp [Y,h.ne])
      have eq : Y i j = b := by simp [Y]
      refine ⟨Y,?_⟩
      rw [← eq]
      exact .next i j hy (by rw [eq]; exact (mem_filter.mp hb).2)
    · simp [layer,hk] at hs

def pad (X : Panel n q) (k : ℕ) : Panel n q :=
  fun i j => if pos i j < k then X i j else false

def correction (n k : ℕ) (b : Bool) (e : Cell q) : ℚ :=
  ∑ i : Fin n, if pos i (right e.1) < k then 0 else
    ind e.2.1 e.2.2 (if pos i (right e.1) = k then b else false) false

theorem Path.aggregate (h : Path C L p X k s) (f : Index C L) :
    ∑ r, (Costs.retained C L f).val (pad X k r) =
      (s.used f : ℚ) + correction n k s.last ((chosen L C).get f) := by
  rw [h.paid_eq]
  unfold Costs.retained paid correction
  generalize (chosen L C).get f = e
  obtain ⟨t,a,b⟩ := e
  rw [Nat.cast_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  have hp : pos r (left t) + 1 = pos r (right t) := by simp [pos,left,right,Nat.add_assoc]
  rw [cell_apply]
  rcases lt_trichotomy (pos r (right t)) k with lt|eq|gt
  · simp [pad,lt,show pos r (left t) < k by omega,ind]
  · have e := h.last_eq r (left t) (hp.trans eq)
    simp [pad,eq,show pos r (left t) < k by omega,e]
  · simp [pad,gt.ne',not_lt.mpr gt.le,show ¬pos r (left t) < k by omega]


def done (C : Margins n q) (k : ℕ) :=
  ∑ r, if r.val*q+q ≤ k then C.r r else 0

theorem Path.score_sum (hq : 0 < q) (h : Path C L p X k s) :
    ∑ r, weighted L (pad X k r) = done C k + s.score := by
  have eq (r : Fin n) : weighted L (pad X k r) = partialScore L X k r := by
    unfold weighted partialScore
    apply sum_congr rfl
    intro j _
    unfold pad
    split <;> simp
  simp only [eq,h.scores hq,sum_add_distrib,done]
  congr 1
  cases h with
  | start => simp [root]
  | next i j _ _ =>
    by_cases e : j.val+1 = q
    · simp [advance,e]
    · rw [sum_eq_single i]
      · simp [pos,Nat.add_assoc,show j.val+1 < q by omega]
      · intro r _ hr
        apply ite_eq_right
        unfold pos
        rcases lt_or_gt_of_ne hr with h|h <;> have := before (q := q) h <;> omega
      · simp

abbrev Digits (C : Margins n q) (L : Fin q → ℕ) :=
  ∀ j : Index C L, Fin (1 + target C L j)

theorem digits_card (C : Margins n q) (L : Fin q → ℕ) :
    Fintype.card (Digits C L) = GL L C := by
  unfold Digits
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  simp only [target,GL,boxProd]
  rw [← Fin.prod_ofFn]
  have e := congrArg (List.map (fun x => 1 + cost C x)) (List.ofFn_get (chosen L C))
  rw [List.map_ofFn] at e
  exact congrArg List.prod e

def radix (C : Margins n q) (L : Fin q → ℕ) : Digits C L ≃ Fin (GL L C) :=
  (Fintype.equivFin _).trans (finCongr (digits_card C L))

def encode (s : Key C L) : SparseCost.State (GL L C) :=
  (radix C L (fun f => ⟨min (s.used f) (target C L f),by omega⟩),s.last,s.score)

theorem decode_used (h : s ∈ layer C L p k) (f : Index C L) :
    ((radix C L).symm (encode s).1 f).val = s.used f := by
  obtain ⟨_,h⟩ := layer_path h
  simp [encode,min_eq_left (h.bound f)]

theorem encode_inj (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (k : ℕ) :
    Set.InjOn encode (layer C L p k : Set (Key C L)) := by
  intro a ha b hb e
  have hu : a.used = b.used := by
    funext f
    rw [← decode_used ha,← decode_used hb,e]
  have hl : a.last = b.last := congrArg (fun t => t.2.1) e
  have hs : a.score = b.score := congrArg (fun t => t.2.2) e
  cases a
  cases b
  congr

def packed (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (k : ℕ) :=
  (layer C L p k).image encode

def fixed (C : Margins n q) (L : Fin q → ℕ) (k : ℕ) (x : Fin (GL L C)) (b : Bool)
    (j : Index C L) : ℚ :=
  (((radix C L).symm x j).val : ℚ) + correction n k b ((chosen L C).get j)

theorem witness (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (k : ℕ)
    (hq : 0 < q) :
    ∃ rows : SparseCost.State (GL L C) → Panel n q,
      (∀ x ∈ packed C L p k, ∀ j,
        ∑ i, (Costs.retained C L j).val (rows x i) = fixed C L k x.1 x.2.1 j) ∧
      (∀ x ∈ packed C L p k, ∑ i, weighted L (rows x i) = done C k + x.2.2) := by
  have aux (x : SparseCost.State (GL L C)) : ∃ Y : Panel n q, x ∈ packed C L p k →
      (∀ j, ∑ i, (Costs.retained C L j).val (Y i) = fixed C L k x.1 x.2.1 j) ∧
      ∑ i, weighted L (Y i) = done C k + x.2.2 := by
    by_cases hx : x ∈ packed C L p k
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨X,h⟩ := layer_path hz
      refine ⟨pad X k,fun _ => ⟨fun j => ?_,h.score_sum hq⟩⟩
      rw [h.aggregate,fixed,decode_used hz]
      rfl
    · exact ⟨fun _ _ => false,fun h => (hx h).elim⟩
  choose rows hr using aux
  exact ⟨rows,fun x hx => (hr x hx).1,fun x hx => (hr x hx).2⟩

theorem layer_card (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q)
    (hl : ∀ j, 0 < L j) (hq : 0 < q) (k : ℕ) :
    (layer C L p k).card ≤ 2*(n+1)*GL L C := by
  obtain ⟨rows,ha,hs⟩ := witness C L p k hq
  obtain ⟨a,c,b,z,h⟩ := Costs.completion C L hl hq
  rw [← card_image_of_injOn (encode_inj C L p k)]
  exact SparseCost.layer_card (packed C L p k) le_rfl rows L a
    (fun j => (Costs.retained C L j).val) c b z h (fixed C L k) ha _ hs


theorem paid_full (X : Panel n q) (e : Cell q) :
    rowAggregate X (cell e) = (paid X (n*q) e : ℚ) := by
  unfold paid
  rw [Nat.cast_sum]
  change ∑ i, (cell e).val (X i) = _
  apply sum_congr rfl
  intro i _
  obtain ⟨t,a,b⟩ := e
  simp [cell_apply,ind,pos_lt]

theorem paid_le (X : Panel n q) (k : ℕ) (e : Cell q) :
    paid X k e ≤ paid X (n*q) e := by
  apply sum_le_sum
  intro i _
  simp only [pos_lt,true_and]
  split_ifs <;> simp_all

theorem paid_target :
    (∀ f, paid X (n*q) ((chosen L C).get f) = target C L f) ↔
      ∀ e ∈ chosen L C, rowAggregate X (cell e) = cost C e := by
  simp only [paid_full,Nat.cast_inj,target]
  constructor
  · intro h e he
    obtain ⟨f,rfl⟩ := List.mem_iff_get.mp he
    exact h f
  · exact fun h f => h _ (List.get_mem _ f)

theorem Path.pins (h : Path C L p X k s) (r : Fin n) (t : Fin q) (ht : pos r t < k) :
    p r t (X r t) := by
  induction h with
  | start => omega
  | next i j _ a ih =>
    by_cases he : pos r t = pos i j
    · obtain ⟨rfl,rfl⟩ := pos_inj he
      exact a.1
    · exact ih (by omega)

theorem Path.full_scores (hq : 0 < q) (h : Path C L p X (n*q) s) (i : Fin n) :
    weighted L (X i) = C.r i := by
  have hi : i.val*q+q ≤ n*q := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right q i.isLt
  simpa [partialScore,weighted,pos_lt,hi,not_lt.mpr hi] using h.scores hq i

theorem score_interval (L : Fin q → ℕ) (X : Panel n q) (i : Fin n) (j : Fin q) :
    partialScore L X (pos i j+1) i ≤ weighted L (X i) ∧
    weighted L (X i) ≤ partialScore L X (pos i j+1) i + remaining L j := by
  constructor
  · apply sum_le_sum
    intro t _
    split <;> simp
  · unfold remaining partialScore weighted
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases h : j < t
    · have he : ¬pos i t < pos i j+1 := by unfold pos; omega
      cases X i t <;> simp [he,h]
    · have he : pos i t < pos i j+1 := by unfold pos; omega
      simp [he,h]

theorem Path.can_step (h : Path C L p X (pos i j) s)
    (ok : Costs.weightedPinned C L p X) : allowed C L p i j s (X i j) := by
  have score : partialScore L X (pos i j) i = s.score := by
    simpa [pos,j.isLt,not_le.mpr j.isLt] using h.scores (Nat.zero_lt_of_lt j.isLt) i
  have hs := score_interval L X i j
  rw [part_step,score,ok.1 i,ite_eq_left (Eq.refl i)] at hs
  refine ⟨ok.2.1 i j,hs.1,hs.2,fun f => ?_⟩
  have hfull := paid_target.mpr ok.2.2 f
  rw [← hfull]
  have hb := paid_le X (pos i j+1) ((chosen L C).get f)
  rw [paid_step h,← h.paid_eq] at hb
  exact hb

theorem path_of_solution (ok : Costs.weightedPinned C L p X) (hk : k ≤ n*q) :
    ∃ s, Path C L p X k s := by
  induction k with
  | zero => exact ⟨_,.start⟩
  | succ k ih =>
    obtain ⟨⟨i,j⟩,e⟩ := finProdFinEquiv.surjective (⟨k,hk⟩ : Fin (n*q))
    have he : pos i j = k := by
      simpa [pos,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using congrArg Fin.val e
    subst k
    obtain ⟨s,h⟩ := ih (by omega)
    exact ⟨_,.next i j h (h.can_step ok)⟩

def terminal (s : Key C L) := ∀ f, s.used f = target C L f

def accepts (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (X : Panel n q) :=
  ∃ s, Path C L p X (n*q) s ∧ terminal s

theorem accepts_iff (hq : 0 < q) :
    accepts C L p X ↔ Costs.weightedPinned C L p X := by
  constructor
  · rintro ⟨s,h,he⟩
    exact ⟨h.full_scores hq,fun i j => h.pins i j (pos_lt i j),
      paid_target.mp fun f => (h.paid_eq f).symm.trans (he f)⟩
  · intro ok
    obtain ⟨s,h⟩ := path_of_solution ok le_rfl
    exact ⟨s,h,fun f => (h.paid_eq f).trans (paid_target.mpr ok.2.2 f)⟩


theorem terminal_iff (hq : 0 < q) :
    (∃ s ∈ layer C L p (n*q), terminal s) ↔ ∃ X, Costs.weightedPinned C L p X := by
  constructor
  · rintro ⟨s,hs,ht⟩
    obtain ⟨X,h⟩ := layer_path hs
    exact ⟨X,(accepts_iff hq).mp ⟨s,h,ht⟩⟩
  · rintro ⟨X,hX⟩
    obtain ⟨s,h,ht⟩ := (accepts_iff hq).mpr hX
    exact ⟨s,h.mem,ht⟩

theorem compressed_iff {layout : Layout T q} (hm : Matches layout M C)
    (hq : 0 < q) (h : Local M)
    (total : ∑ i, C.r i = ∑ j, len layout j * C.c j) :
    accepts C (len layout) p X ↔
      realizes (expand layout X) M ∧ ∀ i j, p i j (X i j) := by
  rw [accepts_iff hq, (Costs.compressed_spec M layout C hm hq h total p).2 X,
    expand_iff layout hm]

theorem single_iff (C : Margins n 1) (L : Fin 1 → ℕ)
    (p : Costs.Pins n 1) (X : Panel n 1) :
    accepts C L p X ↔ (∀ i, L 0 * (X i 0).toNat = C.r i) ∧ ∀ i, p i 0 (X i 0) := by
  rw [accepts_iff (by decide)]
  simp [Costs.weightedPinned,weighted,(Compressed.single L C).1]

/-- For one block the row targets determine the only possible bits.
The weighted total condition supplies the column check in the general decoder. -/
theorem single_terminal (C : Margins n 1) (L : Fin 1 → ℕ) (hl : 0 < L 0)
    (p : Costs.Pins n 1) (total : ∑ i, C.r i = ∑ j, L j * C.c j) :
    (∃ s ∈ layer C L p (n*1), terminal s) ↔
      (∀ i, C.r i = 0 ∨ C.r i = L 0) ∧
      (∑ i, if C.r i = L 0 then 1 else 0) = C.c 0 ∧
      ∀ i, p i 0 (decide (C.r i = L 0)) := by
  rw [terminal_iff (by decide)]
  constructor
  · rintro ⟨X,h⟩
    obtain ⟨hr,hp⟩ := (single_iff C L p X).mp ((accepts_iff (by decide)).mpr h)
    have hc : ∑ i, (X i 0).toNat = C.c 0 := by
      apply Nat.eq_of_mul_eq_mul_left hl
      rw [Finset.mul_sum]
      simpa [hr] using total
    obtain ⟨ha,hb⟩ := (SparseCost.single_block (L 0) (C.c 0) hl C.r).mp
      ⟨fun i => X i 0,hr,hc⟩
    refine ⟨ha,hb,fun i => ?_⟩
    have e : decide (C.r i = L 0) = X i 0 := by
      rw [← hr i]
      cases X i 0 <;> simp [Ne.symm hl.ne']
    rw [e]
    exact hp i
  · rintro ⟨hr,_,hp⟩
    let X : Panel n 1 := fun i _ => decide (C.r i = L 0)
    refine ⟨X,(accepts_iff (by decide)).mp ((single_iff C L p X).mpr ⟨?_,hp⟩)⟩
    intro i
    rcases hr i with h|h <;> simp [X,h,Ne.symm hl.ne']

open SparseCost in
theorem sparse (hl : ∀ j, 0 < L j) (hq : 0 < q) (h : Local C) (B : ℕ)
    (height : Fin (n*q+1) → ℕ)
    (hh : ∀ k, height k ≤ 2*(layer C L p k.val).card.size+2) :
    (∑ k : Fin (n*q+1), (layer C L p k.val).card * visit n q B (height k)) ≤
      GL L C * (factor n q * visit n q B (heightBound n q)) ∧
    (∑ k : Fin (n*q+1), (layer C L p k.val).card * (2 * record n q B)) ≤
      GL L C * (factor n q * (2 * record n q B)) := by
  have he (k : ℕ) : (packed C L p k).card = (layer C L p k).card :=
    card_image_of_injOn (encode_inj C L p k)
  have hs := Costs.sparse C L hl hq h B (fun k => packed C L p k.val) height
    (by simpa only [he] using hh) (by
      intro k
      obtain ⟨rows,ha,hb⟩ := witness C L p k.val hq
      exact ⟨n,le_rfl,rows,fixed C L k.val,done C k.val,ha,hb⟩)
  simpa only [he] using hs


/-- Checking the two margin conditions before traversal also handles
inconsistent compressed inputs, without expanding any block. -/
def checked (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (X : Panel n q) :=
  Local C ∧ (∑ i, C.r i = ∑ j, L j * C.c j) ∧ accepts C L p X

theorem checked_iff (hl : ∀ j, 0 < L j) (hq : 0 < q) :
    checked C L p X ↔
      (∀ i, weighted L (X i) = C.r i) ∧ (∀ i j, p i j (X i j)) ∧
      (∀ j, ∑ i, (X i j).toNat = C.c j) ∧
      (∀ j : Boundary q, ∑ i, (X i (left j) && X i (right j)).toNat = C.d j) := by
  constructor
  · rintro ⟨h,ht,hx⟩
    obtain ⟨hr,hp,ha⟩ := (accepts_iff hq).mp hx
    exact ⟨hr,hp,(Compressed.decode L hl hq h ht X hr).mpr ha⟩
  · rintro ⟨hr,hp,hc,hd⟩
    let A : Margins n q := {C with r := fun i => weight (X i)}
    have hx : realizes X A := ⟨fun _ => rfl,hc,hd⟩
    have h : Local C := hx.local_bounds
    have ht : ∑ i, C.r i = ∑ j, L j * C.c j := by
      simp only [← hr,← hc,weighted,Finset.mul_sum]
      rw [sum_comm]
    exact ⟨h,ht,(accepts_iff hq).mpr ⟨hr,hp,(Compressed.decode L hl hq h ht X hr).mp ⟨hc,hd⟩⟩⟩

theorem checked_expand {layout : Layout T q} (hm : Matches layout M C) (hq : 0 < q) :
    checked C (len layout) p X ↔
      realizes (expand layout X) M ∧ ∀ i j, p i j (X i j) := by
  rw [checked_iff (positive layout) hq,expand_iff layout hm,compressed]
  tauto

end TemporalFiber.SparseReach
