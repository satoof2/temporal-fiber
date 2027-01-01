module
public import TemporalFiber.Transitions
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace TemporalFiber.Groups
open Finset
variable {n A : ℕ}

abbrev Group (A : ℕ) := Fin (A+1) × Bool
abbrev State (n A : ℕ) := Fin n → Group A
abbrev Counts (A : ℕ) := Group A → ℕ

variable (s : State n A) (S : Finset (Fin n)) (k : Counts A)

def members (g : Group A) := univ.filter fun i => s i = g
def hist : Counts A := fun g => (members s g).card
def chosen (g : Group A) := S.filter fun i => s i = g
def allocation : Counts A := fun g => (chosen s S g).card

def Valid (h k : Counts A) (C D L R : ℕ) : Prop :=
  D ≤ C ∧ (∀ g, k g ≤ h g) ∧
  (∑ a, k (a,true)) = D ∧ (∑ a, k (a,false)) = C-D ∧
  (∀ g, 0 < k g → L ≤ g.1.val ∧ g.1.val - L ≤ R) ∧
  (∀ g, k g < h g → g.1.val ≤ R)

def multiplicity (h k : Counts A) := ∏ g, Nat.choose (h g) (k g)

abbrev Choices := (g : Group A) → ↥((members s g).powersetCard (k g))
abbrev Realizations := {S : Finset (Fin n) // allocation s S = k}

theorem chosen_sub (g : Group A) : chosen s S g ⊆ members s g := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

theorem allocation_le (g : Group A) : allocation s S g ≤ hist s g :=
  card_le_card (chosen_sub s S g)

def collect (f : Choices s k) := univ.filter fun i => i ∈ (f (s i)).val

theorem chosen_collect (f : Choices s k) (g : Group A) :
    chosen s (collect s k f) g = (f g).val := by
  ext i
  simp only [chosen, collect, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hi, e⟩
    subst g; exact hi
  · intro hi
    have e := (mem_filter.mp ((mem_powersetCard.mp (f g).property).1 hi)).2
    exact ⟨by subst g; exact hi, e⟩

def choiceEquiv : Realizations s k ≃ Choices s k where
  toFun x g := ⟨chosen s x.val g, mem_powersetCard.mpr
    ⟨chosen_sub s _ g, congrFun x.property g⟩⟩
  invFun f := ⟨collect s k f, by
    funext g
    rw [allocation, chosen_collect]
    exact (mem_powersetCard.mp (f g).property).2⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    simp [collect, chosen]
  right_inv f := by
    funext g
    exact Subtype.ext (chosen_collect s k f g)

theorem card_choices : Fintype.card (Choices s k) = multiplicity (hist s) k := by
  simp only [Choices, Fintype.card_pi, Fintype.card_coe, multiplicity, hist, card_powersetCard]

theorem card_realizations : Fintype.card (Realizations s k) = multiplicity (hist s) k := by
  rw [Fintype.card_congr (choiceEquiv s k), card_choices]

theorem exists_choice (h : ∀ g, k g ≤ hist s g) : ∃ S, allocation s S = k := by
  have aux (g : Group A) : ∃ t, t ∈ (members s g).powersetCard (k g) := by
    obtain ⟨t, ht⟩ := exists_subset_card_eq (show k g ≤ (members s g).card from h g)
    exact ⟨t, mem_powersetCard.mpr ht⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice aux
  let x := (choiceEquiv s k).symm (fun g => ⟨f g, hf g⟩)
  exact ⟨x.val, x.property⟩

theorem sum_allocation (b : Bool) :
    (∑ a, allocation s S (a,b)) = (S.filter fun i => (s i).2 = b).card := by
  simp only [allocation, chosen, card_eq_sum_ones, sum_filter, Prod.ext_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases e : (s i).2 = b <;> simp [e]

def Legal (C D L R : ℕ) : Prop :=
  S.card = C ∧ (S.filter fun i => (s i).2 = true).card = D ∧
  (∀ i ∈ S, L ≤ (s i).1.val ∧ (s i).1.val - L ≤ R) ∧
  (∀ i ∉ S, (s i).1.val ≤ R)

theorem unchosen_card (g : Group A) :
    (members s g \ S).card = hist s g - allocation s S g := by
  have e : members s g \ S = members s g \ chosen s S g := by
    ext i
    simp [members, chosen]
    tauto
  rw [e, card_sdiff_of_subset (chosen_sub s S g)]
  rfl

theorem legal_iff_valid {C D L R : ℕ} :
    Legal s S C D L R ↔ Valid (hist s) (allocation s S) C D L R := by
  have total : (S.filter fun i => (s i).2 = true).card +
      (S.filter fun i => (s i).2 = false).card = S.card := by
    simpa using card_filter_add_card_filter_not (s := S) (fun i => (s i).2 = true)
  rw [Legal, Valid, sum_allocation, sum_allocation]
  constructor
  · rintro ⟨hc, hd, h1, h0⟩
    refine ⟨by omega, allocation_le s S, hd, by omega, ?_, ?_⟩
    · intro g hg
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (chosen s S g).card from hg)
      obtain ⟨hin, e⟩ := mem_filter.mp hi
      subst g
      exact h1 i hin
    · intro g hg
      obtain ⟨i, hi⟩ := card_pos.mp ((unchosen_card s S g).symm ▸ Nat.sub_pos_of_lt hg :
        0 < (members s g \ S).card)
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      have e := (mem_filter.mp hi).2
      subst g
      exact h0 i hn
  · rintro ⟨hle, _, hd, hf, h1, h0⟩
    refine ⟨by omega, hd, ?_, ?_⟩
    · intro i hi
      exact h1 (s i) (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩)
    · intro i hi
      have hp : 0 < (members s (s i) \ S).card :=
        card_pos.mpr ⟨i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hi⟩⟩
      rw [unchosen_card] at hp
      exact h0 (s i) (by omega)

def destination (L : ℕ) (g : Group A) (b : Bool) : Group A :=
  (⟨if b then g.1.val - L else g.1.val, by split <;> omega⟩, b)

def advance (L : ℕ) : State n A := fun i => destination L (s i) (decide (i ∈ S))

def nextHist (h k : Counts A) (L : ℕ) : Counts A := fun t =>
  ∑ g, ((if destination L g true = t then k g else 0) +
    (if destination L g false = t then h g - k g else 0))

theorem hist_advance (L : ℕ) :
    hist (advance s S L) = nextHist (hist s) (allocation s S) L := by
  funext t
  have aux (g : Group A) :
      (if destination L g true = t then allocation s S g else 0) +
      (if destination L g false = t then hist s g - allocation s S g else 0) =
      ∑ i : Fin n, if s i = g then (if advance s S L i = t then 1 else 0) else 0 := by
    have e : chosen s S g = univ.filter (fun i => s i = g ∧ i ∈ S) := by
      ext; simp [chosen, and_comm]
    have f : members s g \ S = univ.filter (fun i => s i = g ∧ i ∉ S) := by
      ext; simp [members]
    rw [← unchosen_card, f, allocation, e]
    simp only [card_eq_sum_ones, sum_filter, ite_sum_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : s i = g
    · by_cases m : i ∈ S <;> simp [advance, h, m]
    · simp [h]
  unfold nextHist
  simp_rw [aux]
  rw [sum_comm]
  simp only [hist, members, card_eq_sum_ones, sum_filter]
  simp

theorem legal_advance {C D L R : ℕ} (h : Legal s S C D L R) (i : Fin n) :
    (advance s S L i).1.val ≤ R ∧
    (advance s S L i).1.val + (if i ∈ S then L else 0) = (s i).1.val := by
  by_cases hi : i ∈ S
  · obtain ⟨hl, hu⟩ := h.2.2.1 i hi
    simp [advance, destination, hi, hu, Nat.sub_add_cancel hl]
  · simpa [advance, destination, hi] using h.2.2.2 i hi


/-- Fix a feasible allocation. Every realization is a legal labelled step. -/
def legalChoiceEquiv {C D L R : ℕ} (h : Valid (hist s) k C D L R) :
    {S : Finset (Fin n) // allocation s S = k ∧ Legal s S C D L R} ≃ Choices s k :=
  Equiv.trans
    (show _ ≃ Realizations s k from
      { toFun := fun x => ⟨x.val, x.property.1⟩
        invFun := fun x => ⟨x.val, x.property, (legal_iff_valid s x.val).mpr
          (by rw [x.property]; exact h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (choiceEquiv s k)

end TemporalFiber.Groups
