module
public import TemporalFiber.SelectElim

@[expose] public section
namespace TemporalFiber.SelectRun
open SelectionCost MinimumBox

/-- Sequential execution retains the left output in the right phase.
The peak of each phase already includes its inputs and outputs. -/
structure Charge where
  time : ℕ
  peak : ℕ
  deriving Repr

def Charge.thenRun (a b : Charge) (live : ℕ) : Charge :=
  ⟨a.time + b.time, max a.peak (live + b.peak)⟩

theorem Charge.compose {a b : Charge} {x y u v live keep : ℕ}
    (ha : a.time ≤ x ∧ a.peak ≤ y) (hb : b.time ≤ u ∧ b.peak ≤ v) (hl : live ≤ keep) :
    (a.thenRun b live).time ≤ x + u ∧ (a.thenRun b live).peak ≤ max y (keep + v) :=
  ⟨Nat.add_le_add ha.1 hb.1, max_le_max ha.2 (Nat.add_le_add hl hb.2)⟩

section Trace
variable {I J K : Type} [Store I] [Store J]

/-- Each row search reserves a full scan. Each accepted pivot materializes a second
table with two products, a subtraction, an exact division and a write per entry.
The old table can be discarded before the recursive call. -/
inductive Trace (cols : List J) (w area : ℕ) :
    Matrix I J ℤ → ℤ → List I → List I → ℕ → Prop
  | stop R d : Trace cols w area R d [] [] 0
  | skip {R d i xs ys t} (zero : ∀ j, R i j = 0)
      (tail : Trace cols w area R d xs ys t) :
      Trace cols w area R d (i::xs) ys (cols.length + t)
  | pivot {R d i j xs ys t}
      (hit : cols.find? (fun k => R i k != 0) = some j)
      (nonzero : d ≠ 0)
      (fits : ∀ a b, d.natAbs.size + 1 ≤ w ∧ (R a b).natAbs.size + 1 ≤ w ∧
        (R i j * R a b).natAbs.size + 1 ≤ w ∧ (R a j * R i b).natAbs.size + 1 ≤ w ∧
        (cross R i j a b).natAbs.size + 1 ≤ w ∧
        cross R i j a b = d * update R i j d a b)
      (tail : Trace cols w area (freeze (update R i j d)) (R i j) xs ys t) :
      Trace cols w area R d (i::xs) (i::ys) (cols.length + 5*area + t)

variable [Fintype J] [Fintype K] [DecidableEq K]
  {A R : Matrix I J ℤ} {r : K → I} {c : K → J} {B : ℕ}

theorem sweep_trace (cols : List J) (all : ∀ j, j ∈ cols) (area : ℕ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2^B) (h : Stage A r c R)
    (hc : Function.Injective c) (xs : List I) :
    let ys := sweep cols freeze R (pivotDet A r c) xs
    Trace cols (width (Fintype.card J) B) area R (pivotDet A r c) xs ys
      (xs.length * cols.length + ys.length * (5*area)) ∧
    Fintype.card K + ys.length ≤ Fintype.card J := by
  induction xs generalizing K R with
  | nil =>
    simp only [sweep,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨.stop _ _,Fintype.card_le_of_injective _ hc⟩
  | cons i xs ih =>
    dsimp only
    rw [sweep]
    split
    next hn =>
      obtain ⟨ht,hk⟩ := ih h hc
      refine ⟨?_,hk⟩
      rw [List.length_cons,Nat.succ_mul,add_comm _ cols.length,add_assoc]
      exact .skip (fun j => by simpa using List.find?_eq_none.mp hn j (all j)) ht
    next j hj =>
      have hp : R i j ≠ 0 := by simpa using List.find?_some hj
      obtain ⟨hd,hs⟩ := h.advance i j hp
      have e : pivotDet A (extend r i) (extend c j) = R i j := (h.entry i j).symm
      have hn := ih hs (h.extend_inj hp hc)
      rw [e,Fintype.card_sum,Fintype.card_unit] at hn
      rw [freeze_eq,List.length_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
      refine ⟨?_,by omega⟩
      rw [show ∀ x y : ℕ, x + cols.length + (y + 5*area) =
        cols.length + 5*area + (x+y) from fun x y => by omega]
      apply Trace.pivot hj h.regular
      · intro a b
        have hk := h.room hc hp
        obtain ⟨h₁,h₂,h₃,h₄⟩ := h.widths hk ha i j a b
        refine ⟨h₁,h₂,h₃,(h.widths hk ha a j i b).2.2.1,h₄,?_⟩
        rw [hd,hs.entry]
      · rw [freeze_eq]
        exact hn.1

end Trace
variable {n q : ℕ} (M : Margins n q) (l : Fin q → ℕ)

def order := seeds q ++ (sortedCells M).map tag
def rowsN (q : ℕ) := 2 + 4*(q-1)
def area (q : ℕ) := rowsN q * (2*q)

theorem order_length : (order M).length = rowsN q := by
  simp [order,seeds,sorted_length,rowsN]
  omega

theorem columns_length (h : 0 < q) : (columns q).length = 2*q := by
  simp [columns]; omega

def elimOps :=
  (order M).length * (columns q).length + (runRows l (order M)).length * (5*area q)

theorem actual_trace {B : ℕ} (hq : 0 < q) (hl : ∀ j, (l j).size ≤ B) :
    Trace (columns q) (width (2*q) B) (area q) (matrix l) 1 (order M)
      (runRows l (order M)) (elimOps M l) ∧ (runRows l (order M)).length ≤ 2*q := by
  have hi : Function.Injective (Fin.elim0 : Fin 0 → Coord q) := fun i => Fin.elim0 i
  simpa only [pivotDet, Matrix.det_isEmpty, Fintype.card_fin, Nat.zero_add,
    SelectionCost.dim hq, elimOps, runRows, freeze_eq] using
    sweep_trace (columns q) columns_all (area q) (matrix_bound l hl) (initial (matrix l)) hi
      (order M)

/-- RAM accounting in scalar words. Include both pivot tables, four words per
candidate and coordinate, plus space for sort keys, output, stack and scratch. -/
def selectionSlots (q : ℕ) := 2*area q + 32*(rowsN q + 2*q + 1)

def sortWork := (sortRun M (cells q)).2

theorem sort_bound : sortWork M ≤ (rowsN q)*(rowsN q) := by
  have e : (cells q).length = 4*(q-1) := by
    simpa [sortedCells, (sort_spec M _).1] using sorted_length M
  have h := (sort_spec M (cells q)).2
  rw [sort_exact,e] at h
  exact h.trans (Nat.mul_le_mul (by unfold rowsN; omega) (by unfold rowsN; omega))

/-- A key comparison includes both margin lookups and target arithmetic.
The factor 32 covers indexing, copying and loop control per logical step. -/
def selectionSteps :=
  32*(rowsN q + 2*q + area q + sortWork M + elimOps M l + 1)

def stepsCap (b : ℕ) :=
  let m := 4*b+2
  let d := 2*b
  32*(m+d+m*d+m*m+(m*d+d*(5*(m*d)))+1)

def slotsCap (b : ℕ) := 2*((4*b+2)*(2*b)) + 32*(4*b+2+2*b+1)

theorem selection_cap {b : ℕ} (hq : 0 < q) (hb : q ≤ b) (hl : ∀ j, (l j).size ≤ b) :
    selectionSteps M l ≤ stepsCap b ∧ selectionSlots q ≤ slotsCap b := by
  have hm : rowsN q ≤ 4*b+2 := by unfold rowsN; omega
  have hd : 2*q ≤ 2*b := by omega
  have hk := (actual_trace M l hq hl).2.trans hd
  have hs := (sort_bound M).trans (Nat.mul_le_mul hm hm)
  constructor
  · unfold selectionSteps elimOps stepsCap area
    rw [order_length,columns_length hq]
    dsimp only
    gcongr
  · unfold selectionSlots slotsCap area
    gcongr

end TemporalFiber.SelectRun
