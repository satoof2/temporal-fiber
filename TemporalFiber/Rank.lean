module
public import TemporalFiber.Core
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Algebra.Field.Rat

@[expose] public section
namespace TemporalFiber

variable {a b n : ℕ} {α β γ : Type*}

/-- Concatenate the two child rank intervals, including empty intervals. -/
def branchRank (l : Fin a ≃ α) (r : Fin b ≃ β) : Fin (a+b) ≃ α ⊕ β :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr l r)

variable (l : Fin a ≃ α) (r : Fin b ≃ β)

@[simp] theorem branchRank_left (i : Fin a) :
    branchRank l r (Fin.castAdd b i) = Sum.inl (l i) := by
  simp [branchRank]

@[simp] theorem branchRank_right (i : Fin b) :
    branchRank l r (Fin.natAdd a i) = Sum.inr (r i) := by
  simp [branchRank]

theorem branchRank_apply (i : Fin (a+b)) :
    branchRank l r i =
      if h : i.val < a then Sum.inl (l ⟨i.val, h⟩)
      else Sum.inr (r ⟨i.val - a, by omega⟩) := by
  split
  · rename_i h
    exact branchRank_left l r ⟨i.val, h⟩
  · rename_i h
    have e : i = Fin.natAdd a (⟨i.val - a, by omega⟩ : Fin b) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    exact (congrArg (branchRank l r) e).trans (branchRank_right l r _)

theorem rank_card [Fintype α] (e : Fin n ≃ α) : Fintype.card α = n := by
  rw [← Fintype.card_congr e, Fintype.card_fin]

theorem branch_card [Fintype γ] (join : α ⊕ β ≃ γ) (x : Fin a ≃ α) (y : Fin b ≃ β) :
    Fintype.card γ = a+b :=
  rank_card ((branchRank x y).trans join)

section
variable (p : α → Prop) [DecidablePred p]
  (x : Fin a ≃ {z // p z}) (y : Fin b ≃ {z // ¬p z})

/-- Use the next-bit predicate for the zero branch. -/
def splitRank : Fin (a+b) ≃ α :=
  (branchRank x y).trans (Equiv.sumCompl p)

theorem splitRank_apply (i : Fin (a+b)) :
    splitRank p x y i =
      if h : i.val < a then (x ⟨i.val, h⟩).val
      else (y ⟨i.val - a, by omega⟩).val := by
  rw [splitRank, Equiv.trans_apply, branchRank_apply]
  split <;> rfl

include p x y in
theorem splitRank_card [Fintype α] : Fintype.card α = a+b :=
  rank_card (splitRank p x y)
end

theorem rank_unique (e : Fin n ≃ α) (z : α) : ∃! i, e i = z :=
  ⟨e.symm z, e.apply_symm_apply z, fun _ h => e.injective (h.trans (e.apply_symm_apply z).symm)⟩

/-- With a uniform input rank, each output has exactly one of the n ranks. -/
theorem rank_uniform [DecidableEq α] (e : Fin n ≃ α) (hn : 0 < n) (z : α) :
    ((Finset.univ.filter (fun i => e i = z)).card : ℚ) / n = 1 / (n : ℚ) ∧
      (n : ℚ) ≠ 0 := by
  have h : Finset.univ.filter (fun i => e i = z) = {e.symm z} := by
    ext i
    simp [Equiv.eq_symm_apply]
  rw [h, Finset.card_singleton, Nat.cast_one]
  exact ⟨rfl, Nat.cast_ne_zero.mpr hn.ne'⟩

end TemporalFiber
