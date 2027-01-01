module
public import TemporalFiber.BitBounds
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TemporalFiber.RowTableCost

def layers (n T : ℕ) := (n*T + 1) * (T + 1) * 3

/-- Each digit step appends y by y + radix * x. -/
theorem digit {m r : ℕ} (x : Fin m) (y : Fin r) :
    (finProdFinEquiv (x,y)).val = y.val + r * x.val := rfl

def Box : List ℕ → Type
  | [] => Fin 1
  | r :: rs => Box rs × Fin r

def pack : (rs : List ℕ) → Box rs ≃ Fin rs.prod
  | [] => Equiv.refl _
  | r :: rs => ((pack rs).prodCongr (Equiv.refl (Fin r))).trans
      (finProdFinEquiv.trans (finCongr (by simp [Nat.mul_comm])))

def address (n T : ℕ) (rs : List ℕ) :
    ((Fin (n*T+1) × Fin (T+1)) × Fin 3) × Box rs ≃ Fin (layers n T * rs.prod) :=
  (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).prodCongr
    (pack rs)).trans finProdFinEquiv

theorem capacity (rs : List ℕ) (n : ℕ) (hr : ∀ r ∈ rs, 1 ≤ r ∧ r ≤ n+1) :
    1 ≤ rs.prod ∧ rs.prod ≤ (n+1)^rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hl, hu⟩ := hr r (by simp)
    obtain ⟨pl, pu⟩ := ih (fun s hs => hr s (by simp [hs]))
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨Nat.mul_pos hl pl, Nat.mul_le_mul hu pu⟩

/-- A rejected branch points to a dead state with no accepting descendants.
Depth zero includes the residual test. No reachability assumption is needed. -/
def count {S : Type*} (step : S → Bool → S) (accept : S → Bool) : ℕ → S → ℕ
  | 0, s => if accept s then 1 else 0
  | h+1, s => count step accept h (step s false) + count step accept h (step s true)

theorem count_le {S : Type*} (step : S → Bool → S) (accept : S → Bool)
    (h : ℕ) (s : S) : count step accept h s ≤ 2^h := by
  induction h generalizing s with
  | zero => cases he : accept s <;> simp [count, he]
  | succ h ih =>
    rw [count, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

/-- Common padded width. At most four selected cells per boundary. -/
def width (n T : ℕ) := layers n T + n*(4*T) + n*T + n + T + 4

theorem address_width {a n T G d : ℕ} (ha : a ≤ layers n T * G)
    (hg : G ≤ (n+1)^d) (hd : d ≤ 4*T) : a.size ≤ width n T := by
  have h := BitBounds.address_width ha hg
  have hs : ∀ k : ℕ, k.size ≤ k := fun k => Nat.size_le.mpr k.lt_two_pow_self
  have hm := Nat.mul_le_mul (hs n) hd
  have hl := hs (layers n T)
  unfold width
  omega

theorem count_width {S : Type*} (step : S → Bool → S) (accept : S → Bool)
    {n T h : ℕ} (hh : h ≤ n*T) (s : S) :
    (count step accept h s).size ≤ width n T := by
  have := BitBounds.count_width (count_le step accept h s)
  unfold width
  omega

/-- Bit RAM contract: linear add, test and copy, quadratic multiply or divide.
A word transfer pays for both the address and the data. -/
def transfer (w : ℕ) := w + w
def readStep (w : ℕ) := 3 * transfer w
def indexCost (d w : ℕ) := (d+3) * (w*w + w)

/-- Per candidate: pin and margin reads, row-end and residual checks, update,
mixed-radix lookup and child total read. Linear scans permit a terminal test. -/
def candidate (d w : ℕ) := (d+8) * (transfer w + 4*w) + indexCost d w + transfer w

/-- Decode the slot, test terminal, visit k children, add, then write both
addresses, left count and temporary total. -/
def slot (d w k : ℕ) :=
  indexCost d w + (d+1)*w + k * candidate d w + w + 4 * transfer w

def budget (n T : ℕ) :=
  layers n T * slot (4*T) (width n T) 2 + transfer (width n T) + width n T

/-- One reverse pass, including a final root read and emptiness test. -/
theorem build_time {n T G d : ℕ} (hg : 1 ≤ G) (hd : d ≤ 4*T)
    (k : Fin (layers n T * G) → ℕ) (hk : ∀ i, k i ≤ 2) :
    (∑ i, slot d (width n T) (k i)) + (transfer (width n T) + width n T) ≤
      budget n T * G := by
  let w := width n T
  have hi : indexCost d w ≤ indexCost (4*T) w :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 3)
  have hc : candidate d w ≤ candidate (4*T) w :=
    Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 8)) hi) le_rfl
  have hs : ∀ i, slot d w (k i) ≤ slot (4*T) w 2 := by
    intro i
    unfold slot
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 1)))
        (Nat.mul_le_mul (hk i) hc)) le_rfl) le_rfl
  calc
    _ ≤ (∑ _i : Fin (layers n T * G), slot (4*T) w 2) +
        (transfer w + w) * G :=
      Nat.add_le_add (Finset.sum_le_sum fun i _ => hs i) (Nat.le_mul_of_pos_right _ hg)
    _ = budget n T * G := by
      simp [budget, w]
      ring

/-- Four words per slot plus reusable digit and arithmetic workspace. -/
theorem space {n T G d : ℕ} (hg : 1 ≤ G) (hd : d ≤ 4*T) :
    layers n T * G * (4 * width n T) + (d+12) * width n T ≤
      (layers n T * (4 * width n T) + (4*T+12) * width n T) * G := by
  rw [Nat.add_mul _ _ G, Nat.mul_right_comm (layers n T) G]
  exact Nat.add_le_add le_rfl ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 12)).trans
    (Nat.le_mul_of_pos_right _ hg))

theorem read_cost (n T : ℕ) : readStep (width n T) = 6 * width n T := by
  unfold readStep transfer
  ring

end TemporalFiber.RowTableCost
