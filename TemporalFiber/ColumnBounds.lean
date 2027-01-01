module
public import TemporalFiber.GroupDP

@[expose] public section
namespace TemporalFiber.ColumnBounds
open Groups Finset
open scoped Classical
variable {n A : ℕ}

theorem group_card (A : ℕ) : Fintype.card (Group A) = 2 * (A+1) := by
  simp [Groups.Group, Nat.mul_comm]

theorem state_card (n A : ℕ) :
    Fintype.card (State n A) = (2 * (A+1)) ^ n := by
  rw [Fintype.card_fun, group_card, Fintype.card_fin]

theorem hist_card (layer : Finset (State n A)) :
    (layer.image hist).card ≤ (2 * (A+1)) ^ n := by
  rw [← state_card]
  exact card_image_le.trans (card_le_univ _)

theorem alloc_box (s : State n A) (b : Block) (R : ℕ) :
    Fintype.card (Alloc (hist s) b R) ≤ (n+1) ^ (2 * (A+1)) := by
  let f : Alloc (hist s) b R → Group A → Fin (n+1) :=
    fun k g => ⟨(k.val g).val, Nat.lt_succ_of_le
      (k.property.2.1 g |>.trans (card_finset_fin_le _))⟩
  have hf : Function.Injective f := by
    intro k l h
    exact Subtype.ext (funext fun g => Fin.ext (congrArg (@Fin.val (n+1)) (congrFun h g)))
  simpa only [Fintype.card_fun, Fintype.card_fin, group_card] using
    Fintype.card_le_of_injective f hf

/-- Each valid allocation has a distinct witness subset of the labelled rows. -/
theorem alloc_subsets (s : State n A) (b : Block) (R : ℕ) :
    Fintype.card (Alloc (hist s) b R) ≤ 2 ^ n := by
  have hex (k : Alloc (hist s) b R) : ∃ S, allocation s S = digits k :=
    exists_choice s (digits k) k.property.2.1
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro k l h
    have he : digits k = digits l := by rw [← hf, ← hf, h]
    exact Subtype.ext (funext fun g => Fin.ext (congrFun he g))
  simpa using Fintype.card_le_of_injective f hinj

end TemporalFiber.ColumnBounds
