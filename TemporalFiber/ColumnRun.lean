module
public import TemporalFiber.ColumnBounds
public import TemporalFiber.Matching
public import TemporalFiber.Costs
public import Mathlib.Data.Sym.Card

@[expose] public section
namespace TemporalFiber.ColumnRun
open Finset Groups ColumnBounds
open scoped Classical
noncomputable section
variable {n A T : ℕ}

def bag (s : State n A) : Sym (Group A) n :=
  ⟨univ.val.map s, by simp⟩

theorem bag_hist (s : State n A) (g : Group A) :
    (bag s).val.count g = hist s g := by
  simp [bag, hist, members]

theorem stars (layer : Finset (State n A)) :
    (layer.image hist).card ≤ (n + 2*(A+1) - 1).choose (2*(A+1)-1) := by
  let f : Sym (Group A) n → Counts A := fun x g => x.val.count g
  have e : layer.image hist = (layer.image bag).image f := by
    rw [image_image]
    exact image_congr fun s _ => funext fun g => (bag_hist s g).symm
  rw [e]
  apply card_image_le.trans
  apply (card_le_univ _).trans
  rw [Sym.card_sym_eq_choose, group_card, Nat.add_comm _ n,
    ← Nat.choose_symm (show n ≤ n+2*(A+1)-1 by omega)]
  rw [show n+2*(A+1)-1-n = 2*(A+1)-1 by omega]

def Side (h : Fin (A+1) → ℕ) (q L R : ℕ) :=
  {k : (a : Fin (A+1)) → Fin (h a + 1) //
    (∑ a, (k a).val) = q ∧
    (∀ a, 0 < (k a).val → L ≤ a.val ∧ a.val - L ≤ R) ∧
    (∀ a, (k a).val < h a → a.val ≤ R)}

def split (h : Counts A) (b : Block) (R : ℕ) (hd : b.D ≤ b.C) :
    Alloc h b R ≃
      Side (fun a => h (a,false)) (b.C-b.D) b.L R ×
      Side (fun a => h (a,true)) b.D b.L R where
  toFun k :=
    let v := k.property
    (⟨fun a => k.val (a,false), v.2.2.2.1,
      fun a => v.2.2.2.2.1 (a,false), fun a => v.2.2.2.2.2 (a,false)⟩,
     ⟨fun a => k.val (a,true), v.2.2.1,
      fun a => v.2.2.2.2.1 (a,true), fun a => v.2.2.2.2.2 (a,true)⟩)
  invFun x := by
    refine ⟨fun | (a,false) => x.1.val a | (a,true) => x.2.val a,
      hd, fun g => Nat.le_of_lt_succ (Fin.isLt _), x.2.property.1, x.1.property.1, ?_, ?_⟩
    · rintro ⟨a,_|_⟩
      · exact x.1.property.2.1 a
      · exact x.2.property.2.1 a
    · rintro ⟨a,_|_⟩
      · exact x.1.property.2.2 a
      · exact x.2.property.2.2 a
  left_inv k := by apply Subtype.ext; funext ⟨a,y⟩; cases y <;> rfl
  right_inv _ := rfl

theorem reject {h : Counts A} {b : Block} {R : ℕ} (hd : b.C < b.D) :
    IsEmpty (Alloc h b R) := ⟨fun k => hd.not_ge k.property.1⟩

section Binary
open Matching.Data
variable {q : ℕ} (w : Fin q → ℕ)

def stop (i : Fin q) := startAt w i + w i

theorem stop_le (i j : Fin q) (h : i < j) : stop w i ≤ startAt w j := by
  unfold stop startAt
  rw [Nat.add_comm, ← sum_insert (by simp : i ∉ univ.filter (fun k => k < i))]
  apply sum_le_sum_of_subset
  intro k hk
  simp at hk ⊢
  rcases hk with rfl | hk
  · exact h
  · exact hk.trans h

theorem stops_strict (hw : ∀ i, 0 < w i) : StrictMono (stop w) := by
  intro i j h
  exact lt_of_le_of_lt (stop_le w i j h) (Nat.lt_add_of_pos_right (hw j))

def lowerBound (table : List ℕ) (key : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, low, _ => low
  | fuel+1, low, high =>
    let pivot := (low + high) / 2
    if h : pivot < table.length then
      if table[pivot] < key then lowerBound table key fuel (pivot+1) high
      else lowerBound table key fuel low pivot
    else low

def lookup {n : ℕ} (r : ℕ) := lowerBound (List.ofFn (stop w)) (r+1) n.succ 0 q

theorem locate_rank (i : Fin q) (r : ℕ) (hl : startAt w i ≤ r) (hr : r < stop w i)
    (fuel lo hi : ℕ) (ha : lo ≤ i.val) (hb : i.val ≤ hi) (hc : hi ≤ q)
    (hf : hi-lo < 2^fuel) :
    lowerBound (List.ofFn (stop w)) (r+1) fuel lo hi = i.val := by
  induction fuel generalizing lo hi with
  | zero => simp only [pow_zero] at hf; rw [lowerBound]; omega
  | succ fuel ih =>
    rw [pow_succ] at hf
    let m := (lo+hi)/2
    have hm : m < q := by unfold m; omega
    have hx : m < (List.ofFn (stop w)).length := by simpa using hm
    have iff : stop w ⟨m,hm⟩ < r+1 ↔ m < i.val := by
      constructor
      · intro h
        by_contra! he
        rcases lt_or_eq_of_le (show i ≤ (⟨m,hm⟩ : Fin q) from he) with lt | eq
        · have hle := stop_le w i _ lt
          unfold stop at h
          omega
        · rw [← eq] at h
          omega
      · intro h
        exact Nat.lt_succ_of_le ((stop_le w _ i h).trans hl)
    rw [lowerBound, dite_eq_left hx, List.getElem_ofFn, if_congr iff rfl rfl]
    unfold m at *
    split
    · apply ih <;> omega
    · apply ih <;> omega

/-- The inverse image of each branch is precisely its interval of integer ranks. -/
theorem lookup_rank (x : (i : Fin q) × Fin (w i)) (hq : q ≤ 2^n) :
    lookup (n := n) w (finSigmaFinEquiv x).val = x.1.val := by
  unfold lookup
  rw [finSigmaFinEquiv_apply, ← start_eq]
  apply locate_rank
  · omega
  · unfold stop; have := x.2.isLt; omega
  · omega
  · omega
  · omega
  · rw [pow_succ]; have : 0 < 2^n := (by positivity); omega
end Binary

variable (s : State n A) (b : Block) (bs : List Block)
abbrev Branch := Alloc (hist s) b (remaining bs)
def mass (k : Branch s b bs) := Groups.multiplicity (hist s) (digits k) *
  completions bs (nextHist (hist s) (digits k) b.L)
abbrev Live := {k : Branch s b bs // 0 < mass s b bs k}
abbrev size := Fintype.card (Live s b bs)
def entries := (Fintype.equivFin (Live s b bs)).symm
def weights (i : Fin (size s b bs)) := mass s b bs (entries s b bs i).val

theorem length_bound : size s b bs ≤ 2^n :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    (alloc_subsets s b (remaining bs))

theorem mass_total : ∑ i, weights s b bs i = completions (b::bs) (hist s) := by
  unfold weights
  rw [Equiv.sum_comp (entries s b bs) (fun k => mass s b bs k.val)]
  change (∑ k : {x // 0 < mass s b bs x}, mass s b bs k.val) = ∑ k, mass s b bs k
  rw [Fintype.sum_subtype_add_sum_subtype (fun x => 0 < mass s b bs x) (mass s b bs) |>.symm]
  simp [sum_eq_zero (s := univ) (f := fun k : {x // ¬0 < mass s b bs x} =>
    mass s b bs k.val) (fun k _ => Nat.eq_zero_of_not_pos k.property)]

theorem ordered : StrictMono (stop (weights s b bs)) :=
  stops_strict _ fun i => (entries s b bs i).property

theorem hits (i : Fin (size s b bs)) :
    #{r : Fin (∑ j, weights s b bs j) |
      lookup (n := n) (weights s b bs) r.val = i.val} = weights s b bs i := by
  rw [← Fintype.card_fin (weights s b bs i), ← card_univ]
  symm
  apply card_bij (fun j _ => finSigmaFinEquiv (n := weights s b bs) ⟨i,j⟩)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,lookup_rank _ _ (length_bound s b bs)⟩
  · intro u _ v _ he
    exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective he)).2
  · intro r hr
    obtain ⟨⟨k,j⟩,rfl⟩ := (finSigmaFinEquiv (n := weights s b bs)).surjective r
    have he := (mem_filter.mp hr).2
    rw [lookup_rank _ _ (length_bound s b bs)] at he
    cases Fin.ext (show k.val = i.val from he)
    exact ⟨j,mem_univ _,rfl⟩

theorem count_bound : completions bs (hist s) ≤ 2^(n*bs.length) := by
  rw [← card_suffix]
  induction bs generalizing s with
  | nil =>
    rw [card_suffix, completions]
    simp [terminal]; split <;> omega
  | cons c cs ih =>
    let f (v : StepSet s c (remaining cs)) := Suffix cs (advance s v.val c.L)
    rw [Fintype.card_congr (show Suffix (c::cs) s ≃ Σ v, f v from Equiv.refl _),
      Fintype.card_sigma]
    apply le_trans (sum_le_sum (fun v _ => ih (advance s v.val c.L)))
    rw [sum_const, smul_eq_mul, card_univ, List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    simpa using Fintype.card_le_of_injective (fun v : StepSet s c (remaining cs) => v.val)
      Subtype.val_injective


/-- Unrank a subset using one Pascal split per member, scanning the group once. -/
def pick : List (Fin n) → ℕ → ℕ → Finset (Fin n)
  | [], _, _ => ∅
  | _::_, 0, _ => ∅
  | i::is, k+1, r =>
    let skip := is.length.choose (k+1)
    if r < skip then pick is (k+1) r else insert i (pick is k (r-skip))

theorem pick_spec (is : List (Fin n)) (hd : is.Nodup) (k : ℕ) :
    (∀ r < is.length.choose k, pick is k r ∈ is.toFinset.powersetCard k) ∧
    (∀ r t, r < is.length.choose k → t < is.length.choose k →
      pick is k r = pick is k t → r = t) := by
  induction is generalizing k with
  | nil =>
    cases k <;> simp [pick]
  | cons i is ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hd
    have hn : i ∉ is.toFinset := by simpa
    cases k with
    | zero => simp [pick]
    | succ k =>
      obtain ⟨sk,si⟩ := ih hd (k+1)
      obtain ⟨tk,ti⟩ := ih hd k
      simp only [List.length_cons, Nat.choose_succ_succ, List.toFinset_cons,
        powersetCard_succ_insert hn, Nat.succ_eq_add_one]
      constructor
      · intro r hr
        rw [pick]
        dsimp
        split
        · exact mem_union_left _ (sk r ‹_›)
        · exact mem_union_right _ (mem_image_of_mem _ (tk _ (by omega)))
      · intro r t hr ht he
        have miss (u j : ℕ) (h : pick is j u ∈ is.toFinset.powersetCard j) :
            i ∉ pick is j u := fun hx => hn ((mem_powersetCard.mp h).1 hx)
        simp only [pick] at he
        split at he <;> split at he
        · exact si _ _ (by omega) (by omega) he
        · exact (miss r _ (sk r (by omega)) (he.symm ▸ mem_insert_self _ _)).elim
        · exact (miss t _ (sk t (by omega)) (he ▸ mem_insert_self _ _)).elim
        · have e := congrArg (fun S : Finset (Fin n) => S.erase i) he
          simp only [erase_insert (miss _ _ (tk (r-is.length.choose (k+1)) (by omega))),
            erase_insert (miss _ _ (tk (t-is.length.choose (k+1)) (by omega)))] at e
          have := ti _ _ (by omega) (by omega) e
          omega


def subsetRank (S : Finset (Fin n)) (k : ℕ) :
    Fin (S.card.choose k) ≃ ↥(S.powersetCard k) := by
  let f : Fin (S.card.choose k) → ↥(S.powersetCard k) :=
    fun r => ⟨pick S.toList k r.val, by
      simpa using (pick_spec S.toList (nodup_toList _) k).1 r.val (by simp)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,by rw [Fintype.card_fin, Fintype.card_coe, card_powersetCard]⟩)
  intro r t he
  apply Fin.ext
  exact (pick_spec S.toList (nodup_toList _) k).2 _ _ (by simp)
    (by simp) (congrArg Subtype.val he)

def labelRanks (k : Counts A) :
    ((g : Group A) → Fin ((hist s g).choose (k g))) ≃ Realizations s k :=
  (Equiv.piCongrRight fun g => subsetRank (members s g) (k g)).trans (choiceEquiv s k).symm


section Symmetry
variable (M : Margins n T)
def absent : Margins n T where
  r i := T - M.r i
  c t := n - M.c t
  d j := MinimumBox.cost M (j,false,false)

def backwards : Margins n T where
  r := M.r
  c t := M.c t.rev
  d j := M.d j.rev

theorem neg_sum {m : ℕ} (x : Fin m → Bool) :
    (∑ i, (!x i).toNat) + (∑ i, (x i).toNat) = m := by
  rw [← sum_add_distrib]
  have h (i : Fin m) : (!x i).toNat + (x i).toNat = 1 := by cases x i <;> rfl
  simp [h]

def absenceEquiv (hr : ∀ i, M.r i ≤ T) (hc : ∀ t, M.c t ≤ n)
    (hl : MinimumBox.Local M) :
    {X // realizes X M} ≃ {X // realizes X (absent M)} := by
  have iff (X : Panel n T) : realizes X M ↔ realizes (fun i t => !X i t) (absent M) := by
    unfold realizes absent weight
    simp only
    have rows : (∀ i, ∑ t, (X i t).toNat = M.r i) ↔
        (∀ i, ∑ t, (!X i t).toNat = T - M.r i) := by
      apply forall_congr'
      intro i
      have := neg_sum (X i)
      have := hr i
      omega
    have cols (t : Fin T) : (∑ i, (X i t).toNat) = M.c t ↔
        (∑ i, (!X i t).toNat) = n - M.c t := by
      have := neg_sum (fun i => X i t)
      have := hc t
      omega
    rw [rows, ← forall_congr' cols]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro h
    apply forall_congr'
    intro j
    have e (x y : Bool) : (!x && !y).toNat + (x.toNat + y.toNat) =
        1 + (x && y).toNat := by cases x <;> cases y <;> rfl
    have he := sum_congr (s₁ := univ) (s₂ := univ) rfl
      (fun i _ => e (X i (left j)) (X i (right j)))
    simp only [sum_add_distrib, h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at he
    have := (hl j).2.2
    simp only [MinimumBox.cost]
    omega
  refine ⟨fun X => ⟨_,(iff X.val).mp X.property⟩,
    fun Y => ⟨fun i t => !Y.val i t, (iff _).mpr (by simpa using Y.property)⟩, ?_, ?_⟩
  all_goals intro x; apply Subtype.ext; funext i t; exact Bool.not_not _

def reverseEquiv : {X // realizes X M} ≃ {X // realizes X (backwards M)} := by
  have go (N : Margins n T) (X : Panel n T) (h : realizes X N) :
      realizes (fun i t => X i t.rev) (backwards N) := by
    refine ⟨fun i => ?_, fun t => h.2.1 t.rev, fun j => ?_⟩
    · exact (Equiv.sum_comp (Fin.revPerm (n := T)) (fun t => (X i t).toNat)).trans (h.1 i)
    · have e : (left j).rev = right j.rev := by
        apply Fin.ext; simp [left,right,Fin.val_rev]; omega
      have f : (right j).rev = left j.rev := by
        apply Fin.ext; simp [left,right,Fin.val_rev]; omega
      simp only [e,f]
      simpa only [Bool.and_comm, backwards] using h.2.2 j.rev
  refine ⟨fun X => ⟨_,go _ _ X.property⟩, fun Y => ⟨fun i t => Y.val i t.rev,?_⟩, ?_, ?_⟩
  · have eq : backwards (backwards M) = M := by simp [backwards]
    have hh := go _ _ Y.property; rw [eq] at hh; exact hh
  all_goals intro x; apply Subtype.ext; funext i t; simp

end Symmetry

/-- Each row contributes to exactly one digit. This bounds even rejected
    candidates in a full mixed-radix scan of both sides. -/
theorem hist_sum : ∑ g, hist s g = n := by
  have he := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := s)
    (fun i _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at he
  exact he.symm

def candidates (h : Counts A) := ∏ g, (h g+1)

theorem raw_bounds :
    candidates (hist s) ≤ (n+1)^(2*(A+1)) ∧ candidates (hist s) ≤ 2^n := by
  constructor
  · calc
      _ ≤ ∏ _ : Group A, (n+1) := prod_le_prod fun g _ =>
        Nat.add_le_add_right (card_finset_fin_le _) _
      _ = _ := by rw [prod_const,card_univ,group_card]
  · calc
      _ ≤ ∏ g, 2^hist s g := prod_le_prod fun g _ => (hist s g).lt_two_pow_self
      _ = _ := by rw [prod_pow_eq_pow_sum, hist_sum]

theorem hist_box (layer : Finset (State n A)) :
    (layer.image hist).card ≤ (n+1)^(2*(A+1)) := by
  let f : (Group A → Fin (n+1)) → Counts A := fun v g => (v g).val
  have sub : layer.image hist ⊆ univ.image f := by
    intro h hh
    obtain ⟨t,_,rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨fun g => ⟨hist t g, Nat.lt_succ_of_le (card_finset_fin_le _)⟩,
      mem_univ _,rfl⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, group_card] using
    (card_le_card sub).trans card_image_le

theorem choose_bound (g : Group A) (k : ℕ) : (hist s g).choose k ≤ 2^n := by
  rw [hist, ← card_powersetCard]
  apply le_trans (card_le_card (show (members s g).powersetCard k ⊆
      (univ : Finset (Fin n)).powerset from fun _ h =>
        mem_powerset.mpr (subset_univ _)))
  simp

def stepCost (k : Counts A) : ℝ :=
  Costs.rankTime (completions (b::bs) (hist s)) +
  (∑ g, Costs.rankTime ((hist s g).choose (k g))) +
  ((n+1 + 2*(A+1)*(n+1)*12 + 16 : ℕ) : ℝ) *
    StreamCost.unitCost (n*(bs.length+1)+n+A+bs.length+8)

def stepCap (n A t : ℕ) : ℕ :=
  Costs.retryBound (n*t) + 2*(A+1)*Costs.retryBound n +
  (n+1 + 2*(A+1)*(n+1)*12 + 16) * StreamCost.unitCost (n*t+n+A+t+8)

theorem step_bound (k : Counts A) :
    stepCost s b bs k ≤ (stepCap n A (bs.length+1) : ℝ) := by
  have h := (Costs.rank_bound (count_bound s (b::bs))).1
  have e := sum_le_sum (s := univ) (fun g _ => (Costs.rank_bound (choose_bound s g (k g))).1)
  rw [sum_const, card_univ, group_card, nsmul_eq_mul] at e
  simp only [List.length_cons] at h
  unfold stepCost stepCap
  push_cast
  apply add_le_add
  · push_cast at e
    exact add_le_add h e
  · gcongr
    unfold StreamCost.unitCost; gcongr <;> omega

/-- Conditional expected charge along a labelled sample path. The rank
    retries are independent of the accepted rank. -/
def sample : (cs : List Block) → (t : State n A) → Suffix cs t → ℝ
  | [], _, _ => 0
  | c::cs, t, v => stepCost t c cs (allocation t v.1.val) +
      sample cs (advance t v.1.val c.L) v.2

theorem sample_bound (v : Suffix bs s) :
    probability bs s v = 1 / (completions bs (hist s) : ℚ) ∧
    sample bs s v ≤ (bs.length : ℝ) * stepCap n A bs.length := by
  refine ⟨uniform bs s v, ?_⟩
  induction bs generalizing s with
  | nil => simp [sample]
  | cons c cs ih =>
    have hm : stepCap n A cs.length ≤ stepCap n A (cs.length+1) := by
      unfold stepCap Costs.retryBound StreamCost.unitCost
      gcongr <;> omega
    rw [sample, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add ((ih _ v.2).trans (by gcongr)) (step_bound _ _ _ _)

/-- All lists are charged even if a state is never visited by the sample.
    The key is the histogram, with the block and remaining length fixed
    by the layer. Side keys are the residual frequencies, quota, L and R. -/
def lists (layer : Finset (State n A)) :=
  ∑ h ∈ layer.image hist, candidates h

def listCap (n A : ℕ) := min ((n+1)^(2*(A+1))) ((2*(A+1))^n) *
    min ((n+1)^(2*(A+1))) (2^n)

theorem lists_bound (layer : Finset (State n A)) : lists layer ≤ listCap n A := by
  unfold lists listCap
  apply le_trans (b := ∑ _ ∈ layer.image hist, min ((n+1)^(2*(A+1))) (2^n))
  · apply sum_le_sum
    intro h hh
    obtain ⟨t,_,rfl⟩ := mem_image.mp hh
    exact le_min (raw_bounds t).1 (raw_bounds t).2
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_min (hist_box layer) (hist_card layer))

def cells (n A : ℕ) (cs : List Block) (layers : Fin (cs.length+1) → Finset (State n A)) :=
  ∑ j, lists (layers j)

theorem preprocess_bound (layers : Fin (bs.length+1) → Finset (State n A)) :
    cells n A bs layers ≤ (bs.length+1) * listCap n A ∧
    (bs.length+1) * listCap n A ≤ (bs.length+1) * ((n+1)^(2*(A+1)) * (n+1)^(2*(A+1))) ∧
    (bs.length+1) * listCap n A ≤ (bs.length+1) * ((2*(A+1))^n * 2^n) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [cells] using sum_le_sum (s := univ) (fun j _ => lists_bound (layers j))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _))


/-- For the live branch table the binary lookup and the independent
    within-group ranks implement exactly the two factors in probability. -/
theorem draw_mass (i : Fin (size s b bs)) :
    let k := digits (entries s b bs i).val
    let N := completions (b::bs) (hist s)
    let f := weights s b bs
    let ranks := ((g : Group A) → Fin ((hist s g).choose (k g)))
    (↑(#{r : Fin (∑ j, f j) | lookup (n := n) f r.val = i.val}) : ℚ) / N *
      (1 / (Fintype.card ranks : ℚ)) =
      branch (Groups.multiplicity (hist s) k)
        (completions bs (nextHist (hist s) k b.L)) N *
      (1 / (Fintype.card (Choices s k) : ℚ)) := by
  dsimp only
  rw [hits, Fintype.card_congr (labelRanks s _), card_realizations, card_choices]
  simp only [weights, mass, branch, Nat.cast_mul]

theorem cumulative_width (i : Fin (size s b bs)) :
    (stop (weights s b bs) i).size ≤ n * (bs.length+1) + 1 := by
  apply BitBounds.count_width
  apply le_trans _ (count_bound s (b::bs))
  rw [← mass_total, stop, Matching.Data.startAt, Nat.add_comm,
    ← sum_insert (by simp : i ∉ univ.filter (fun k => k < i))]
  exact sum_le_sum_of_subset (subset_univ _)

/-- A frequency vector is a canonical cache key for the residual multiset.
    Lists may be shared only with equal quota, block length and time left. -/
def residuals (y : Bool) : Multiset (Fin (A+1)) :=
  (univ.filter fun i => (s i).2 = y).val.map fun i => (s i).1

theorem residual_count (y : Bool) (a : Fin (A+1)) :
    (residuals s y).count a = hist s (a,y) := by
  unfold residuals hist members; rw [Multiset.count_map]; simp [Finset.card, Multiset.filter_filter, Prod.ext_iff, eq_comm, and_comm]

theorem reuse (t : State n A) (y : Bool) (e : residuals s y = residuals t y)
    (q L R : ℕ) :
    Side (fun a => hist s (a,y)) q L R = Side (fun a => hist t (a,y)) q L R := by
  have eq : (fun a => hist s (a,y)) = (fun a => hist t (a,y)) := by
    funext a
    rw [← residual_count, e, residual_count]
  rw [eq]

/-- Enumerate a rectangular digit box in the bounded-residual regime,
    or individual row states in the bounded-row regime. Duplicates are
    discarded before expansion. Both routes cover every histogram. -/
def boxes (n A : ℕ) := min ((n+1)^(2*(A+1))) ((2*(A+1))^n)
def keys (n A : ℕ) : Finset (Counts A) :=
  if (n+1)^(2*(A+1)) ≤ (2*(A+1))^n then
    (univ.image (fun v : Group A → Fin (n+1) => fun g => (v g).val)).filter
      (fun h => ∑ g, h g = n)
  else (univ : Finset (State n A)).image hist

theorem covers : hist s ∈ keys n A := by
  unfold keys
  split
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨fun g => ⟨hist s g,
      Nat.lt_succ_of_le (card_finset_fin_le _)⟩,mem_univ _,rfl⟩, hist_sum s⟩
  · exact mem_image_of_mem _ (mem_univ s)

theorem key_count : (keys n A).card ≤ boxes n A := by
  unfold keys boxes
  split
  · rename_i h
    rw [min_eq_left h]
    apply (card_filter_le _ _).trans
    apply card_image_le.trans
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, group_card, le_refl]
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    exact hist_card _

theorem raw_key {h : Counts A} (hh : h ∈ keys n A) :
    candidates h ≤ min ((n+1)^(2*(A+1))) (2^n) := by
  unfold keys at hh
  split at hh
  · have he := (mem_filter.mp hh).2
    apply le_min
    · calc
        _ ≤ ∏ _ : Group A, (n+1) := by
          apply prod_le_prod
          intro g _
          exact Nat.add_le_add_right ((single_le_sum (f := h)
            (fun _ _ => Nat.zero_le _) (mem_univ g)).trans he.le) _
        _ = _ := by rw [prod_const,card_univ,group_card]
    · calc
        _ ≤ ∏ g, 2^h g := prod_le_prod fun g _ => (h g).lt_two_pow_self
        _ = _ := by rw [prod_pow_eq_pow_sum, he]
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hh
    exact le_min (raw_bounds t).1 (raw_bounds t).2


/-- One padded scan over raw digits suffices for each side and one for
    their product. Each side has at most as many raw choices as the pair.
    A linear scan of the next table suffices for child lookup. -/
def stage (n A t H : ℕ) :=
  let p := 2*(A+1)
  let width := n*(t+1) + p*(n+1) + n + t + 8
  (3*(p+1)*(p+1)*16 + (H+1)*(p+1)*8 + (n+1)*(n+1)*8) * StreamCost.unitCost width

def buildCost (n A t : ℕ) :=
  let H := boxes n A
  (t+1) * ((H + ∑ h ∈ keys n A, candidates h) * stage n A t H)

def buildCap (n A t H B : ℕ) := (t+1)*((H+H*B)*stage n A t H)

theorem build_bound {H B t : ℕ} (hh : boxes n A ≤ H)
    (hb : min ((n+1)^(2*(A+1))) (2^n) ≤ B) :
    buildCost n A t ≤ buildCap n A t H B := by
  have he : (∑ h ∈ keys n A, candidates h) ≤ H*B := by
    apply le_trans (sum_le_sum (s := keys n A) (fun _ h => (raw_key h).trans hb))
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right B (key_count.trans hh)
  unfold buildCost buildCap
  dsimp
  have hm : stage n A t (boxes n A) ≤ stage n A t H := by
    unfold stage
    dsimp
    gcongr
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add hh he) hm)

theorem fixed_residual (n A t : ℕ) :
    buildCost n A t ≤ buildCap n A t ((n+1)^(2*(A+1))) ((n+1)^(2*(A+1))) :=
  build_bound (min_le_left _ _) (min_le_left _ _)

theorem fixed_rows (n A t : ℕ) :
    buildCost n A t ≤ buildCap n A t ((2*(A+1))^n) (2^n) :=
  build_bound (min_le_right _ _) (min_le_right _ _)

theorem fixed_absences (M : Margins n T) (hr : ∀ i, M.r i ≤ T)
    (hc : ∀ t, M.c t ≤ n) (hl : MinimumBox.Local M) (h : ∀ i, T-M.r i ≤ A) :
    Nonempty ({X // realizes X M} ≃ {X // realizes X (absent M)}) ∧
    (∀ i, (absent M).r i ≤ A) ∧
    buildCost n A T ≤ buildCap n A T ((n+1)^(2*(A+1))) ((n+1)^(2*(A+1))) :=
  ⟨⟨absenceEquiv M hr hc hl⟩, h, fixed_residual n A T⟩


theorem child_cached (k : Branch s b bs) :
    nextHist (hist s) (digits k) b.L ∈ keys n A := by
  obtain ⟨S,hS⟩ := exists_choice s (digits k) k.property.2.1
  rw [← hS, ← hist_advance]
  exact covers _

/-- Each side may be enumerated separately, even if the other side has
    no survivors. The comparison here is with the raw product. -/
theorem side_work (h : Counts A) (y : Bool) :
    (∏ a, (h (a,y)+1)) ≤ candidates h := by
  unfold candidates
  rw [Fintype.prod_prod_type]
  apply prod_le_prod
  intro a _
  simp only [Fintype.prod_bool]
  cases y
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem all_ranks (r : Fin (completions (b::bs) (hist s))) :
    ∃ i : Fin (size s b bs), lookup (n := n) (weights s b bs) r.val = i.val := by
  let rank : Fin (∑ j, weights s b bs j) := ⟨r.val, by rw [mass_total]; exact r.isLt⟩
  obtain ⟨x,hx⟩ := (finSigmaFinEquiv (n := weights s b bs)).surjective rank
  have h := lookup_rank _ x (length_bound s b bs)
  rw [hx] at h
  exact ⟨x.1,h⟩

/-- Average over completed labelled outcomes after conditioning on
    successful ranks. Empty instances contribute zero. -/
theorem expected_sample :
    (∑ v : Suffix bs s, (probability bs s v : ℝ) * sample bs s v) ≤
      (bs.length : ℝ) * stepCap n A bs.length := by
  let N := completions bs (hist s)
  let B : ℝ := (bs.length : ℝ) * stepCap n A bs.length
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ _ : Suffix bs s, (1 / (N : ℝ)) * B := by
      apply sum_le_sum
      intro v _
      rw [(sample_bound s bs v).1, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      exact mul_le_mul_of_nonneg_left (sample_bound s bs v).2 (by positivity)
    _ ≤ B := by
      rw [sum_const, card_univ, card_suffix, nsmul_eq_mul, ← mul_assoc]
      change (N : ℝ) * (1 / (N : ℝ)) * B ≤ B
      by_cases h : N = 0
      · simpa [h] using hb
      · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast h
        rw [one_div, mul_inv_cancel₀ hn, one_mul]

end
end TemporalFiber.ColumnRun
