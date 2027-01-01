module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
namespace TemporalFiber.FiberEquivCount
open scoped Classical
variable {I B C : Type*} (f : I → C) (g : B → C)

abbrev Preserving := {e : I ≃ B // ∀ i, g (e i) = f i}

def restrict (e : Preserving f g) (c : C) :
    {i // f i = c} ≃ {b // g b = c} :=
  e.val.subtypeEquiv fun i => by rw [e.property i]

def split : Preserving f g ≃ (∀ c, {i // f i = c} ≃ {b // g b = c}) where
  toFun := restrict f g
  invFun := fun e => ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv := by
    intro e
    apply Subtype.ext
    ext i
    rfl
  right_inv := by
    intro e
    funext c
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    exact Subtype.ext rfl

theorem card [Fintype I] [Fintype B] [Fintype C]
    [DecidableEq I] [DecidableEq B] [DecidableEq C]
    (h : ∀ c, Fintype.card {i // f i = c} = Fintype.card {b // g b = c}) :
    Fintype.card (Preserving f g) =
      ∏ c, Nat.factorial (Fintype.card {i // f i = c}) := by
  rw [Fintype.card_congr (split f g), Fintype.card_pi]
  exact Finset.prod_congr rfl fun c _ => Fintype.card_equiv (Fintype.equivOfCardEq (h c))

end TemporalFiber.FiberEquivCount
