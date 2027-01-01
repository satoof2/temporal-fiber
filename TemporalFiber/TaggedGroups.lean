module
public import TemporalFiber.GroupDP

@[expose] public section
namespace TemporalFiber.TaggedGroups
open Finset
variable {n A : ℕ}

abbrev Tags (n : ℕ) := Fin n → Option Bool
abbrev Group (A : ℕ) := Groups.Group A × Option Bool
abbrev State (n A : ℕ) := Fin n → Group A
abbrev Counts (A : ℕ) := Group A → ℕ

def tagged (s : Groups.State n A) (τ : Tags n) : State n A := fun i => (s i, τ i)
def base (s : State n A) : Groups.State n A := fun i => (s i).1
def tags (s : State n A) : Tags n := fun i => (s i).2

variable (s : State n A) (S : Finset (Fin n)) (k : Counts A)

def members (g : Group A) := univ.filter fun i => s i = g
def hist : Counts A := fun g => (members s g).card
def chosen (g : Group A) := S.filter fun i => s i = g
def allocation : Counts A := fun g => (chosen s S g).card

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

theorem unchosen_card (g : Group A) :
    (members s g \ S).card = hist s g - allocation s S g := by
  have e : members s g \ S = members s g \ chosen s S g := by
    ext i
    simp [members, chosen]
    tauto
  rw [e, card_sdiff_of_subset (chosen_sub s S g)]
  rfl


def destination (L : ℕ) (g : Group A) (b : Bool) : Group A :=
  (Groups.destination L g.1 b, g.2)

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

theorem advance_tagged (u : Groups.State n A) (τ : Tags n) (L : ℕ) :
    advance (tagged u τ) S L = tagged (Groups.advance u S L) τ := rfl

theorem tags_advance (L : ℕ) : tags (advance s S L) = tags s := rfl

def project (h : Counts A) : Groups.Counts A := fun g => ∑ t, h (g,t)

theorem project_allocation :
    project (allocation s S) = Groups.allocation (base s) S := by
  funext g
  unfold project allocation chosen Groups.allocation Groups.chosen base
  simp only [card_eq_sum_ones, sum_filter, Prod.ext_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : (s i).1 = g
  · simp [h]
  · rw [Prod.ext_iff] at h
    simp [h]

theorem project_hist : project (hist s) = Groups.hist (base s) :=
  project_allocation s univ

def Forced (s : State n A) (S : Finset (Fin n)) :=
  ∀ i b, tags s i = some b → decide (i ∈ S) = b

def Final (h k : Counts A) :=
  ∀ g, k (g,some true) = h (g,some true) ∧ k (g,some false) = 0

theorem forced_iff : Forced s S ↔ Final (hist s) (allocation s S) := by
  constructor
  · intro h g
    constructor
    · have e : chosen s S (g,some true) = members s (g,some true) := by
        apply Subset.antisymm (chosen_sub _ _ _)
        intro i hi
        have he := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨of_decide_eq_true (h i true (congrArg Prod.snd he)),he⟩
      exact congrArg Finset.card e
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      have := h i false (congrArg Prod.snd he)
      simp [hm] at this
  · intro h i b hi
    have he : s i = ((s i).1,some b) := Prod.ext rfl hi
    cases b with
    | false =>
      by_cases hm : i ∈ S
      · have hh : chosen s S ((s i).1,some false) = ∅ := card_eq_zero.mp (h _).2
        have ha : i ∈ chosen s S ((s i).1,some false) := mem_filter.mpr ⟨hm,he⟩
        simp [hh] at ha
      · simp [hm]
    | true =>
      have e := eq_of_subset_of_card_le (chosen_sub s S ((s i).1,some true))
        (h (s i).1).1.ge
      have hm : i ∈ members s ((s i).1,some true) := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [← e] at hm
      exact decide_eq_true (mem_filter.mp hm).1

def Valid (h k : Counts A) (C D L R : ℕ) (last : Bool) :=
  (∀ g, k g ≤ h g) ∧ Groups.Valid (project h) (project k) C D L R ∧
  (last = true → Final h k)

def Legal (s : State n A) (S : Finset (Fin n)) (C D L R : ℕ) (last : Bool) :=
  Groups.Legal (base s) S C D L R ∧ (last = true → Forced s S)

variable {C D L R : ℕ} {last : Bool}

theorem legal_iff_valid :
    Legal s S C D L R last ↔ Valid (hist s) (allocation s S) C D L R last := by
  rw [Legal, Valid, project_hist, project_allocation, Groups.legal_iff_valid, forced_iff]
  exact ⟨fun h => ⟨allocation_le s S,h⟩,fun h => h.2⟩

theorem feasible : Valid (hist s) k C D L R last ↔
    ∃ U, allocation s U = k ∧ Legal s U C D L R last := by
  constructor
  · intro h
    obtain ⟨U,e⟩ := exists_choice s k h.1
    exact ⟨U,e,(legal_iff_valid s U).mpr (e.symm ▸ h)⟩
  · rintro ⟨U,rfl,h⟩
    exact (legal_iff_valid s U).mp h

def legalChoiceEquiv (h : Valid (hist s) k C D L R last) :
    {U : Finset (Fin n) // allocation s U = k ∧ Legal s U C D L R last} ≃ Choices s k :=
  (show {U : Finset (Fin n) // allocation s U = k ∧ Legal s U C D L R last} ≃
      Realizations s k from
    { toFun := fun U => ⟨U.val,U.property.1⟩
      invFun := fun U => ⟨U.val,U.property,(legal_iff_valid s _).mpr (U.property.symm ▸ h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (choiceEquiv s k)

open scoped Classical in
theorem card_legal (h : Valid (hist s) k C D L R last) :
    Fintype.card {U : Finset (Fin n) // allocation s U = k ∧ Legal s U C D L R last} =
      multiplicity (hist s) k :=
  (Fintype.card_congr (legalChoiceEquiv s k h)).trans (card_choices s k)

variable {s t : State n A} {S U : Finset (Fin n)}

theorem perm_hist (h : hist s = hist t) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, t (e i) = s i := by
  have hc (g : Group A) : Fintype.card {i // s i = g} = Fintype.card {i // t i = g} := by
    simpa [hist,members,Fintype.card_subtype] using congrFun h g
  let e := fun g => Fintype.equivOfCardEq (hc g)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def splitKey (s : State n A) (S : Finset (Fin n)) (i : Fin n) :=
  (s i, decide (i ∈ S))

theorem split_card (s : State n A) (S : Finset (Fin n)) (g : Group A) (b : Bool) :
    Fintype.card {i // splitKey s S i = (g,b)} =
      if b then allocation s S g else hist s g - allocation s S g := by
  rw [Fintype.card_subtype]
  cases b with
  | true =>
    change _ = (chosen s S g).card
    congr 1
    ext i
    simp [splitKey,chosen,and_comm]
  | false =>
    rw [← unchosen_card]
    change _ = (members s g \ S).card
    congr 1
    ext i
    simp [splitKey,members]

/-- Match selected and unselected labels separately inside each tagged group. -/
theorem perm_allocation (h : hist s = hist t) (a : allocation s S = allocation t U) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, t (e i) = s i ∧ (e i ∈ U ↔ i ∈ S) := by
  have hc (p : Group A × Bool) :
      Fintype.card {i // splitKey s S i = p} = Fintype.card {i // splitKey t U i = p} := by
    obtain ⟨g,b⟩ := p
    rw [split_card, split_card, h, a]
  let f := fun p => Fintype.equivOfCardEq (hc p)
  refine ⟨Equiv.ofFiberEquiv f, fun i => ?_⟩
  have he := Equiv.ofFiberEquiv_map f i
  exact ⟨congrArg Prod.fst he, by simpa [splitKey] using congrArg Prod.snd he⟩

theorem perm_choices (a : allocation s S = allocation s U) (L : ℕ) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, tags s (e i) = tags s i ∧
      (e i ∈ U ↔ i ∈ S) ∧ advance s U L (e i) = advance s S L i := by
  obtain ⟨e,he⟩ := perm_allocation rfl a
  exact ⟨e,fun i => ⟨congrArg Prod.snd (he i).1,(he i).2,
    by simp only [advance,(he i).1,(he i).2]⟩⟩

end TemporalFiber.TaggedGroups
