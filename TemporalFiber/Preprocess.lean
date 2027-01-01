module
public import TemporalFiber.Transitions
public import TemporalFiber.RowDP
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace TemporalFiber.Preprocess
noncomputable section
open scoped Classical
open RowDP

variable {n T : ℕ} (M : Margins n T) (p : Fin n → Fin T → Bool → Prop)

def keep (i : Fin n) := M.r i ≠ 0 ∧ M.r i ≠ T
def m := Fintype.card {i // keep M i}
def index : Fin (m M) ≃ {i // keep M i} := (Fintype.equivFin _).symm
def bit (i : Fin n) := decide (M.r i = T)
def u := ∑ i : {i // ¬ keep M i}, (bit M i).toNat

def restrict {α : Type} (f : Fin n → α) (j : Fin (m M)) := f (index M j).val
def reduced : Margins (m M) T :=
  ⟨restrict M M.r, fun t => M.c t - u M, fun t => M.d t - u M⟩

def restore (Y : Panel (m M) T) : Panel n T :=
  fun i => if h : keep M i then Y ((index M).symm ⟨i,h⟩) else fun _ => bit M i

theorem restrict_restore (Y : Panel (m M) T) : restrict M (restore M Y) = Y := by
  funext j
  simp [restrict, restore, (index M j).property]

def Fixed (X : Panel n T) := ∀ i, ¬ keep M i → ∀ t, X i t = bit M i

theorem forced {X : Panel n T} (h : realizes X M) : Fixed M X := by
  intro i hi t
  have hw := h.1 i
  unfold weight at hw
  by_cases he : M.r i = T
  · have hs : ∑ j, (!X i j).toNat = 0 := by
      have e : ∑ j, ((X i j).toNat + (!X i j).toNat) = T := by
        trans ∑ _ : Fin T, (1 : ℕ)
        · apply Finset.sum_congr rfl
          intro j _
          cases X i j <;> rfl
        simp
      rw [Finset.sum_add_distrib] at e
      omega
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs t
      (Finset.mem_univ _)
    cases ht : X i t <;> simp [bit, he, ht] at hz ⊢
  · have hz : M.r i = 0 := by by_contra hn; exact hi ⟨hn, he⟩
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (hw.trans hz) t (Finset.mem_univ _)
    cases e : X i t <;> simp [bit, he, e] at ht ⊢

theorem restore_restrict {X : Panel n T} (h : realizes X M) :
    restore M (restrict M X) = X := by
  funext i
  by_cases hi : keep M i
  · simp [restore, hi, restrict]
  · simp only [restore, dite_eq_right hi]
    exact funext fun t => (forced M h i hi t).symm

theorem endpoint_total (b : Fin n → Bool) (hb : ∀ i, ¬ keep M i → b i = bit M i) :
    ∑ i, (b i).toNat = (∑ j, (restrict M b j).toNat) + u M := by
  rw [← Fintype.sum_subtype_add_sum_subtype (keep M) (fun i => (b i).toNat)]
  congr 1
  · exact ((index M).sum_comp (fun i => (b i.val).toNat)).symm
  · apply Finset.sum_congr rfl
    intro i _
    rw [hb i i.property]

def Checks : Prop :=
  ((∀ i, M.r i ≤ T) ∧ (∀ t, M.c t ≤ n)) ∧ (∑ i, M.r i = ∑ t, M.c t) ∧
  ∀ t, M.d t ≤ M.c (left t) ∧ M.d t ≤ M.c (right t) ∧
    M.c (left t) + M.c (right t) ≤ n + M.d t

theorem checks {X : Panel n T} (h : realizes X M) : Checks M :=
  ⟨h.margin_bounds, h.total_eq, h.local_bounds⟩

def Safe : Prop := (∀ i, ¬ keep M i → ∀ t, p i t (bit M i)) ∧
  (∀ t, u M ≤ M.c t) ∧ (∀ t, u M ≤ M.d t)

variable {X : Panel n T}

theorem overlap (h : Fixed M X) (t : Boundary T) :
    ∑ i, (X i (left t) && X i (right t)).toNat =
    (∑ j, (restrict M X j (left t) && restrict M X j (right t)).toNat) + u M :=
  endpoint_total M (fun i => X i (left t) && X i (right t)) (by
    intro i hi
    simp [h i hi])

theorem necessary (h : pinned M p X) :
    Safe M p ∧ pinned (reduced M) (restrict M p) (restrict M X) := by
  have f := forced M h.1
  have c (t : Fin T) : (∑ j, (restrict M X j t).toNat) + u M = M.c t :=
    (endpoint_total M (fun i => X i t) (fun i hi => f i hi t)).symm.trans (h.1.2.1 t)
  have d (t : Boundary T) := (overlap M f t).symm.trans (h.1.2.2 t)
  refine ⟨⟨fun i hi t => ?_, fun t => ?_, fun t => ?_⟩,
    ⟨fun j => h.1.1 (index M j), fun t => ?_, fun t => ?_⟩, fun j => h.2 (index M j)⟩
  · rw [← f i hi t]; exact h.2 i t
  · exact (c t) ▸ Nat.le_add_left _ _
  · exact (d t) ▸ Nat.le_add_left _ _
  · simp only [reduced, ← c t, Nat.add_sub_cancel]
  · simp only [reduced, ← d t, Nat.add_sub_cancel]

theorem restored (hs : Safe M p) {Y : Panel (m M) T}
    (h : pinned (reduced M) (restrict M p) Y) : pinned M p (restore M Y) := by
  have f : Fixed M (restore M Y) := by
    intro i hi t
    simp [restore, hi]
  have row (j : Fin (m M)) :
      weight (restore M Y (index M j)) = M.r (index M j) ∧
      valid (p (index M j)) (restore M Y (index M j)) := by
    change weight (restrict M (restore M Y) j) = _ ∧
      valid _ (restrict M (restore M Y) j)
    rw [restrict_restore]
    exact ⟨h.1.1 j, h.2 j⟩
  have allRows (i : Fin n) :
      weight (restore M Y i) = M.r i ∧ valid (p i) (restore M Y i) := by
    by_cases hi : keep M i
    · obtain ⟨j,hj⟩ := (index M).surjective ⟨i,hi⟩
      simpa only [hj] using row j
    refine ⟨?_, fun t => by rw [f i hi t]; exact hs.1 i hi t⟩
    by_cases he : M.r i = T
    · simp [weight, f i hi, bit, he]
    · have hz : M.r i = 0 := by by_contra hn; exact hi ⟨hn, he⟩
      have hb : bit M i = false := decide_eq_false he
      simp [weight, f i hi, hb, hz]
  refine ⟨⟨fun i => (allRows i).1, fun t => ?_, fun t => ?_⟩, fun i => (allRows i).2⟩
  · have e : ∑ i, (restore M Y i t).toNat =
        (∑ j, (restrict M (restore M Y) j t).toNat) + u M :=
      endpoint_total M (fun i => restore M Y i t) (fun i hi => f i hi t)
    rw [e, restrict_restore, h.1.2.1 t]
    exact Nat.sub_add_cancel (hs.2.1 t)
  · rw [overlap M f t, restrict_restore, h.1.2.2 t]
    exact Nat.sub_add_cancel (hs.2.2 t)

def fiberEquiv (hs : Safe M p) :
    {X // pinned M p X} ≃ {Y // pinned (reduced M) (restrict M p) Y} where
  toFun x := ⟨restrict M x.val, (necessary M p x.property).2⟩
  invFun y := ⟨restore M y.val, restored M p hs y.property⟩
  left_inv x := Subtype.ext (restore_restrict M x.property.1)
  right_inv y := Subtype.ext (restrict_restore M y.val)

def count := Fintype.card {X // pinned M p X}

theorem count_eq (hs : Safe M p) :
    count M p = count (reduced M) (restrict M p) :=
  Fintype.card_congr (fiberEquiv M p hs)

theorem remaining_bounds (hc : Checks M) (j : Fin (m M)) :
    0 < (reduced M).r j ∧ (reduced M).r j < T := by
  obtain ⟨hz,ht⟩ := (index M j).property
  exact ⟨Nat.pos_of_ne_zero hz, lt_of_le_of_ne (hc.1.1 _) ht⟩

def Pass := Checks M ∧ Safe M p ∧ Checks (reduced M)

theorem reject (hf : ¬ Pass M p) : count M p = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  intro x
  obtain ⟨hs,hr⟩ := necessary M p x.property
  exact hf ⟨checks M x.property.1, hs, checks _ hr.1⟩

theorem candidate (A : Panel n T) (ha : ∀ X, pinned M p X → X = A) :
    count M p = if pinned M p A then 1 else 0 := by
  split
  next h =>
    let : Unique {X // pinned M p X} :=
      ⟨⟨⟨A,h⟩⟩, fun x => Subtype.ext (ha x.val x.property)⟩
    exact Fintype.card_unique
  next h =>
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (ha x.val x.property ▸ x.property)⟩

theorem no_rows (hm : m M = 0) :
    count M p = if pinned M p (fun i _ => bit M i) then 1 else 0 := by
  apply candidate
  intro X h
  funext i t
  apply forced M h.1 i _ t
  intro hi
  have j := (index M).symm ⟨i,hi⟩
  exact (Nat.not_lt_zero j.val) (hm ▸ j.isLt)

theorem one_column (M₁ : Margins n 1) (p₁ : Fin n → Fin 1 → Bool → Prop) :
    count M₁ p₁ = if pinned M₁ p₁ (fun i _ => bit M₁ i) then 1 else 0 := by
  apply candidate
  intro X h
  funext i t
  apply forced M₁ h.1 i _ t
  have hb := h.1.margin_bounds.1 i
  unfold keep
  omega

end
end TemporalFiber.Preprocess
