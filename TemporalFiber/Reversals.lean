module
public import TemporalFiber.GroupDP
public import TemporalFiber.Windows
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace TemporalFiber.Reversals
open Finset Polynomial Groups Windows
open scoped Classical
variable {n A : ℕ}

def gen {ι : Type*} [Fintype ι] (r : ι → ℕ) : ℕ[X] := ∑ i, X ^ r i

theorem coeff_gen {ι : Type*} [Fintype ι] (r : ι → ℕ) (j : ℕ) :
    (gen r).coeff j = #{i | r i = j} := by
  simp [gen,coeff_X_pow,eq_comm]

theorem local_gen {S U : Finset (Fin n)} (hu : U ⊆ S) (v : ℕ) :
    gen (fun t : ↥(S.powersetCard v) => #(t.val ∩ U)) = B #S #U v := by
  ext j
  rw [coeff_gen,coeff_B,← Windows.count hu]
  refine card_bij' (fun t _ => t.val)
    (fun t ht => ⟨t,(mem_filter.mp ht).1⟩) ?_ ?_ ?_ ?_
  · intro t ht; exact mem_filter.mpr ⟨t.property,(mem_filter.mp ht).2⟩
  · intro t ht; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  · intros; rfl
  · intros; rfl

def complement (S : Finset (Fin n)) (v : ℕ) (hv : v ≤ #S) :
    ↥(S.powersetCard v) ≃ ↥(S.powersetCard (#S-v)) where
  toFun t := ⟨S \ t.val,mem_powersetCard.mpr ⟨sdiff_subset, by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp t.property
    rw [card_sdiff_of_subset hs,hc]⟩⟩
  invFun t := ⟨S \ t.val,mem_powersetCard.mpr ⟨sdiff_subset, by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp t.property
    rw [card_sdiff_of_subset hs,hc,Nat.sub_sub_self hv]⟩⟩
  left_inv t := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp t.property).1)
  right_inv t := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp t.property).1)

def out (h k : Counts A) (g : Group A) := if g.2 then h g - k g else k g
def flips (s : State n A) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (s i).2 ≠ decide (i ∈ S)

def change (s : State n A) (g : Group A) (V : Finset (Fin n)) :=
  if g.2 then members s g \ V else V

theorem local_switch (s : State n A) (g : Group A) (U : Finset (Fin n))
    (v : ℕ) (hv : v ≤ hist s g) :
    gen (fun t : ↥((members s g).powersetCard v) =>
      #(change s g t.val ∩ chosen s U g)) =
    B (hist s g) (allocation s U g) (if g.2 then hist s g - v else v) := by
  unfold change
  cases hg : g.2
  · exact local_gen (chosen_sub s U g) v
  · let e := complement (members s g) v hv
    exact (Equiv.sum_comp e (fun t => (X : ℕ[X]) ^ #(t.val ∩ chosen s U g))).trans
      (local_gen (chosen_sub s U g) _)

theorem partition (s : State n A) (V : Finset (Fin n)) :
    ∑ g, #(chosen s V g) = #V := by
  simp only [chosen,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp

theorem intersection (s : State n A) (S U : Finset (Fin n)) :
    #(flips s S ∩ U) = ∑ g, #(change s g (chosen s S g) ∩ chosen s U g) := by
  rw [← partition s]
  apply sum_congr rfl
  intro g _
  congr 1
  ext i
  by_cases hi : s i = g
  · cases hg : g.2 <;> simp [chosen,flips,change,members,hi,hg]
  · simp [chosen,hi]

def factor (h k u : Counts A) : ℕ[X] :=
  ∏ g, B (h g) (u g) (out h k g)

theorem extension (s : State n A) (U : Finset (Fin n)) (k : Counts A)
    (hk : ∀ g, k g ≤ hist s g) :
    gen (fun v : Realizations s k => #(flips s v.val ∩ U)) =
      factor (hist s) k (allocation s U) := by
  let f := fun g (t : ↥((members s g).powersetCard (k g))) =>
    (X : ℕ[X]) ^ #(change s g t.val ∩ chosen s U g)
  have he (g) : B (hist s g) (allocation s U g) (out (hist s) k g) =
      ∑ t, f g t := (local_switch s g U (k g) (hk g)).symm
  unfold factor
  simp_rw [he]
  rw [Fintype.prod_sum f,← Equiv.sum_comp (choiceEquiv s k)]
  unfold gen
  apply sum_congr rfl
  intro v _
  dsimp only
  rw [intersection,← prod_pow_eq_pow_sum]
  rfl

/-- Each source group has just one destination for switching rows. Summing
over sources also handles missing indices without truncated subtraction. -/
def incoming (h k : Counts A) (L : ℕ) (t : Group A) :=
  ∑ g, if destination L g (!g.2) = t then out h k g else 0

theorem incoming_eq (s : State n A) (S : Finset (Fin n)) (L : ℕ) :
    allocation (advance s S L) (flips s S) = incoming (hist s) (allocation s S) L := by
  funext t
  unfold allocation incoming
  rw [← partition s]
  apply sum_congr rfl
  intro g _
  have he : chosen s (chosen (advance s S L) (flips s S) t) g =
      if destination L g (!g.2) = t then change s g (chosen s S g) else ∅ := by
    ext i
    by_cases hi : s i = g
    · cases hg : g.2 <;> by_cases h : i ∈ S <;>
        simp [chosen,flips,advance,change,members,h,hi,hg] <;> split <;> simp_all
    · split <;> simp [chosen,hi,change,members]; split <;> simp_all
  rw [he]
  split
  · unfold change out
    split
    · rw [card_sdiff_of_subset (chosen_sub s S g)]
      rfl
    · rfl
  · rfl

def remember (past : Bool) (L : ℕ) (V : Finset (Fin n)) :=
  if past = true ∧ L = 1 then V else ∅

def history (past : Bool) (L : ℕ) (h k : Counts A) : Counts A :=
  if past = true ∧ L = 1 then incoming h k L else fun _ => 0

theorem history_eq (past : Bool) (s : State n A) (S : Finset (Fin n)) (L : ℕ) :
    allocation (advance s S L) (remember past L (flips s S)) =
      history past L (hist s) (allocation s S) := by
  unfold remember history
  split
  · exact incoming_eq s S L
  · funext g; simp [allocation,chosen]

/-- Count the intersection before resetting the history on a long block. -/
def reversals : (bs : List Block) → (s : State n A) → Bool → Finset (Fin n) →
    Suffix bs s → ℕ
  | [], _, _, _, _ => 0
  | b::bs, s, past, U, v =>
    let V := flips s v.1.val
    #(V ∩ U) + reversals bs (advance s v.1.val b.L) true (remember past b.L V) v.2

/-- Backward evaluation of the arc-pair products. Zero-completion branches
may be included because their entire suffix polynomial is zero. -/
def dp : List Block → Bool → Counts A → Counts A → ℕ[X]
  | [], _, h, _ => C (terminal h)
  | b::bs, past, h, u =>
    ∑ k : Alloc h b (remaining bs), factor h (digits k) u *
      dp bs true (nextHist h (digits k) b.L) (history past b.L h (digits k))

theorem factor_first (s : State n A) (k : Counts A) (hk : ∀ g, k g ≤ hist s g) :
    factor (hist s) k (allocation s ∅) = C (multiplicity (hist s) k) := by
  rw [← extension s ∅ k hk]
  simp [gen,card_realizations]

theorem gen_step (b : Block) (bs : List Block) (s : State n A)
    (past : Bool) (U : Finset (Fin n)) :
    gen (reversals (b::bs) s past U) =
    ∑ v : StepSet s b (remaining bs), X ^ #(flips s v.val ∩ U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val))) := by
  let f (v : StepSet s b (remaining bs)) := Suffix bs (advance s v.val b.L)
  let e : (Σ v, f v) ≃ Suffix (b::bs) s := Equiv.refl _
  unfold gen
  rw [← Equiv.sum_comp e,Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← pow_add]
  rfl

theorem dp_correct (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n)) :
    dp bs past (hist s) (allocation s U) = gen (reversals bs s past U) := by
  induction bs generalizing s past U with
  | nil =>
    simp [dp,gen,reversals,card_suffix,completions]
  | cons b bs ih =>
    rw [gen_step,dp]
    let e := splitStep s b (remaining bs)
    let f (v : StepSet s b (remaining bs)) := (X : ℕ[X]) ^ #(flips s v.val ∩ U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val)))
    conv_rhs => rw [← Equiv.sum_comp e.symm f,Fintype.sum_sigma]
    apply sum_congr rfl
    intro k _
    rw [← extension s U (digits k) k.property.2.1,gen,sum_mul]
    apply sum_congr rfl
    intro v _
    change _ = X ^ #(flips s v.val ∩ U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val)))
    rw [← ih,history_eq,hist_advance,v.property]

theorem coefficient (bs : List Block) (s : State n A) (j : ℕ) :
    (dp bs false (hist s) (allocation s ∅)).coeff j =
      #{v : Suffix bs s | reversals bs s false ∅ v = j} := by
  rw [dp_correct,coeff_gen]

/-- The actual change sets, with one empty set for every internal boundary.
The fictitious boundary before the first column is represented by an empty set. -/
def boundaries : (bs : List Block) → (s : State n A) → Bool → Suffix bs s →
    List (Finset (Fin n))
  | [], _, _, _ => []
  | b::bs, s, past, v =>
    (if past then flips s v.1.val else ∅) ::
      (List.replicate (b.L-1) ∅ ++ boundaries bs (advance s v.1.val b.L) true v.2)

def windows (U : Finset (Fin n)) : List (Finset (Fin n)) → ℕ
  | [] => 0
  | V::vs => #(V ∩ U) + windows V vs

theorem blanks (U : Finset (Fin n)) (r : ℕ) (vs : List (Finset (Fin n))) :
    windows U (List.replicate (r+1) ∅ ++ vs) = windows ∅ vs := by
  induction r generalizing U with
  | zero => simp [windows]
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,windows,ih]
    simp

theorem windows_eq (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n))
    (v : Suffix bs s) (hl : ∀ b ∈ bs, 0 < b.L) (h : past = false → U = ∅) :
    windows U (boundaries bs s past v) = reversals bs s past U v := by
  induction bs generalizing s past U with
  | nil => rfl
  | cons b bs ih =>
    have hb := hl b (by simp)
    have ht := ih (advance s v.1.val b.L) true (remember past b.L (flips s v.1.val))
      v.2 (fun c hc => hl c (by simp [hc])) (by simp)
    rw [boundaries,windows,reversals]
    by_cases he : b.L = 1
    · cases past <;> simp_all [remember]
    · have hr : b.L-1 = b.L-2+1 := by omega
      rw [hr,blanks]
      clear hr
      cases past <;> simp_all [remember]

theorem distribution (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) (j : ℕ) :
    (dp bs false (hist s) (allocation s ∅)).coeff j =
      #{v : Suffix bs s | windows ∅ (boundaries bs s false v) = j} := by
  rw [coefficient]
  congr 1
  ext v
  simp only [mem_filter,windows_eq bs s false ∅ v hl (by simp)]

/-- Forward join into one fixed outgoing allocation. E indexes incoming
arcs and P e indexes labelled prefixes ending on that arc. -/
theorem forward {E : Type*} [Fintype E] (P : E → Type*) [∀ e, Fintype (P e)]
    (s : ∀ e, P e → State n A) (U : ∀ e, P e → Finset (Fin n))
    (r : ∀ e, P e → ℕ) (h k : Counts A) (u : E → Counts A)
    (hs : ∀ e p, hist (s e p) = h) (hu : ∀ e p, allocation (s e p) (U e p) = u e)
    (hk : ∀ g, k g ≤ h g) :
    (∑ e, ∑ p : P e, ∑ v : Realizations (s e p) k,
      (X : ℕ[X]) ^ (r e p + #(flips (s e p) v.val ∩ U e p))) =
    ∑ e, gen (r e) * factor h k (u e) := by
  apply sum_congr rfl
  intro e _
  unfold gen
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  have he := extension (s e p) (U e p) k (by rw [hs]; exact hk)
  rw [hs,hu] at he
  rw [← he,gen,mul_sum]
  simp only [pow_add]

theorem first_arc (b : Block) (bs : List Block) (s : State n A) :
    dp (b::bs) false (hist s) (allocation s ∅) =
      ∑ k : Alloc (hist s) b (remaining bs), C (multiplicity (hist s) (digits k)) *
        dp bs true (nextHist (hist s) (digits k) b.L) (fun _ => 0) := by
  rw [dp]
  apply sum_congr rfl
  intro k _
  rw [factor_first s (digits k) k.property.2.1]
  simp [history]

theorem total (bs : List Block) (s : State n A) :
    (dp bs false (hist s) (allocation s ∅)).eval 1 = completions bs (hist s) := by
  rw [dp_correct]
  simp [gen,eval_finsetSum,card_suffix]

end TemporalFiber.Reversals
