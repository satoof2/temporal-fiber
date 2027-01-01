module
public import TemporalFiber.PanelFrequency
public import TemporalFiber.FiberEquivCount
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
namespace TemporalFiber.LiftCount
open PanelFrequency Frequency FiberEquivCount Finset
open scoped Classical
variable {n T : ℕ} {M : Margins n T} {z : Frequency T}

abbrev Copies (z : Frequency T) := Σ w, Fin (z w)
def word (z : Frequency T) (x : Copies z) := x.1

theorem copies_occ (z : Frequency T) : occ (word z) = z := by
  funext w
  let e : {x : Copies z // word z x = w} ≃ Fin (z w) :=
    { toFun := fun x => (x.property : x.val.1 = w) ▸ x.val.2
      invFun := fun i => ⟨⟨w,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨v,i⟩,h⟩; change v = w at h; subst v; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

def mult (M : Margins n T) (j : ℕ) := Fintype.card {i // M.r i = j}
def numerator (M : Margins n T) := ∏ j : Fin (T+1), Nat.factorial (mult M j)
def denominator (z : Frequency T) := ∏ w, Nat.factorial (z w)
abbrev Lifts (M : Margins n T) (z : Frequency T) :=
  {X : Panel n T // realizes X M ∧ occ X = z}
def count (M : Margins n T) (z : Frequency T) := Fintype.card (Lifts M z)

structure Matches (M : Margins n T) (z : Frequency T) : Prop where
  scores : ∀ j : ℕ, score id z j = mult M j
  cols : col id z = M.c
  overlaps : overlap id z = M.d

def rowScore (h : Matches M z) (i : Fin n) : Fin (T+1) :=
  ⟨M.r i, Nat.lt_succ_of_le (row_bound (M := M) h.scores i)⟩

def copyScore (z : Frequency T) (x : Copies z) : Fin (T+1) :=
  ⟨weight (word z x), Nat.lt_succ_of_le (RowDP.weight_le _)⟩

theorem row_card (h : Matches M z) (j : Fin (T+1)) :
    Fintype.card {i // rowScore h i = j} = mult M j :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)

theorem copy_card (h : Matches M z) (j : Fin (T+1)) :
    Fintype.card {x // copyScore z x = j} = mult M j := by
  have he := score_occ (word z) j
  rw [copies_occ, h.scores] at he
  rw [he]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)

private theorem card_change {α : Type*} {a b : Fintype α} :
    @Fintype.card α a = @Fintype.card α b := by
  rw [Subsingleton.elim a b]

theorem labelled (h : Matches M z) :
    Fintype.card (Preserving (rowScore h) (copyScore z)) = numerator M := by
  have he := FiberEquivCount.card (rowScore h) (copyScore z) (fun j => (row_card h j).trans (copy_card h j).symm)
  refine card_change.trans (he.trans ?_)
  simp only [row_card, numerator]

theorem per_panel (X : Lifts M z) :
    Fintype.card (Preserving X.val (word z)) = denominator z := by
  have hx (w : Word T) : Fintype.card {i // X.val i = w} = z w := congrFun X.property.2 w
  have he := FiberEquivCount.card X.val (word z) (fun w => (hx w).trans (congrFun (copies_occ z) w).symm)
  refine card_change.trans (he.trans ?_)
  simp only [hx, denominator]

def project (h : Matches M z) (e : Preserving (rowScore h) (copyScore z)) : Lifts M z := by
  let X := word z ∘ e.val
  have hx : occ X = z := by
    funext w
    exact (Fintype.card_congr (e.val.subtypeEquiv (p := fun i => X i = w)
      (q := fun x => word z x = w) (fun _ => Iff.rfl))).trans (congrFun (copies_occ z) w)
  exact ⟨X, (realizes_iff hx h.cols h.overlaps).mpr
    (fun i => congrArg Fin.val (e.property i)), hx⟩

def fiberEquiv (h : Matches M z) (X : Lifts M z) :
    {e // project h e = X} ≃ Preserving X.val (word z) where
  toFun e := ⟨e.val.val, fun i => congrArg (fun Y : Lifts M z => Y.val i) e.property⟩
  invFun e := by
    have hs : ∀ i, copyScore z (e.val i) = rowScore h i := by
      intro i
      apply Fin.ext
      change weight (word z (e.val i)) = M.r i
      rw [e.property, X.property.1.1]
    exact ⟨⟨e.val,hs⟩, Subtype.ext (funext e.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem product (h : Matches M z) : count M z * denominator z = numerator M := by
  rw [← labelled h, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (project h)),
    Fintype.card_sigma]
  have he (X : Lifts M z) : Fintype.card {e // project h e = X} = denominator z :=
    (Fintype.card_congr (fiberEquiv h X)).trans (per_panel X)
  simp only [he, sum_const, card_univ, smul_eq_mul, count]

theorem divides (h : Matches M z) : denominator z ∣ numerator M :=
  ⟨count M z, (product h).symm.trans (Nat.mul_comm _ _)⟩

theorem formula (h : Matches M z) : count M z = numerator M / denominator z := by
  have hd : denominator z ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  rw [← product h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)]

theorem positive (h : Matches M z) : 0 < count M z := by
  have hn : numerator M ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  exact Nat.pos_of_ne_zero fun he => hn (by rw [← product h, he, zero_mul])

end TemporalFiber.LiftCount
