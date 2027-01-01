module
public import TemporalFiber.GridWidth
public import TemporalFiber.RowTableCost

@[expose] public section
namespace TemporalFiber.StreamCost

open Finset

/-- Enumerate the mixed-radix box by unpacking one counter at a time. -/
def point (rs : List ℕ) : Fin rs.prod ≃ RowTableCost.Box rs :=
  (RowTableCost.pack rs).symm

theorem grid_card {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) :
    (GridWidth.grid b).card = ∏ i, (b i + 1) := by
  simp [GridWidth.grid]

variable {n T K G : ℕ}

/-- Padded loops use at most four cells per boundary and degree n*T.
Two layers of row DP and two buffers for the truncated product. -/
def layer (n T : ℕ) := 2 * (T+1) * (n*T+1)
def buffers (n T : ℕ) :=
  2 * layer n T + 2 * (n*T+1) + 2 * (n+1) + 4 * (4*T+1) + n*T + 32

/-- Includes the grid counter, Pascal entries, signs and workspace addresses. -/
def word (n T : ℕ) :=
  GridWidth.width n T (n*T) + n*(4*T) + n + buffers n T + 2

theorem counter_width (rs : List ℕ) (hr : ∀ r ∈ rs, 1 ≤ r ∧ r ≤ n+1)
    (hd : rs.length ≤ 4*T) {i : ℕ} (hi : i ≤ rs.prod) : i.size ≤ word n T := by
  have hg := (RowTableCost.capacity rs n hr).2
  have h := BitBounds.address_width (A := 1) (G := rs.prod) (a := i)
    (by simpa using hi) hg
  have hs := Nat.size_le.mpr n.lt_two_pow_self
  have hm := Nat.mul_le_mul hs hd
  have ho : Nat.size 1 ≤ 1 := Nat.size_le.mpr (by decide)
  unfold word
  omega

theorem data_width (hk : K ≤ n*(T-1)) :
    GridWidth.width n T K ≤ word n T := by
  have := GridWidth.polynomial_width hk
  unfold word
  omega

theorem pascal_width {r : ℕ} (hr : r ≤ n) (a T : ℕ) :
    (r.choose a).size ≤ word n T := by
  have h : r.choose a ≤ 2^r := by
    by_cases ha : a ≤ r
    · rw [← Nat.sum_range_choose]
      exact single_le_sum (f := r.choose) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le ha))
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)]
  have := BitBounds.count_width h
  unfold word
  omega

/-- Unit contract for one arithmetic operation with a bounded number of
addressed word accesses. Schoolbook multiplication and division use linear
scratch space. Each transfer pays for the address and the payload. -/
def unitCost (w : ℕ) := w*w + 8*(w+w) + 1

/-- Per digit: div/mod, Pascal triangle by rolling rows, weight and parity. -/
def digitOps (n : ℕ) := 2 + 4*(n+1)*(n+1) + 4

/-- Clear the destination and test both extensions at each state.
A linear scan of the selected cells suffices for transition lookup. -/
def rowOps (n T : ℕ) :=
  2 * layer n T + T * layer n T * (1 + 2*(4*T+12)) +
  4*(n*T+1) + 3*(n*T+1)*(n*T+1)

/-- Includes counter increment, product initialization and signed accumulation. -/
def pointOps (n T : ℕ) :=
  4*T * digitOps n + (n*T+1) + n * rowOps n T + 8

/-- Initialize, form the factorial product, divide exactly, test emptiness. -/
def finishOps (n T : ℕ) := 4*T*(n+2) + 8

def pointTime (n T : ℕ) := pointOps n T * unitCost (word n T)
def finishTime (n T : ℕ) := finishOps n T * unitCost (word n T)
def space (n T : ℕ) := buffers n T * word n T

/-- Sequential composition retains the accumulator and pins in the common
buffer budget. No earlier point or earlier query is retained. -/
structure Cost where
  time : ℕ
  peak : ℕ

def seq (a b : Cost) : Cost := ⟨a.time + b.time, max a.peak b.peak⟩

def run (c : Cost) : ℕ → Cost
  | 0 => ⟨0,0⟩
  | k+1 => seq (run c k) c

theorem run_bounds (c : Cost) (k : ℕ) :
    (run c k).time = k*c.time ∧ (run c k).peak ≤ c.peak := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp [run, seq, ih.1, ih.2, Nat.succ_mul]

def pass (n T G : ℕ) : Cost :=
  seq (run ⟨pointTime n T, space n T⟩ G) ⟨finishTime n T, space n T⟩

theorem pass_bounds (n T : ℕ) (hg : 1 ≤ G) :
    (pass n T G).time ≤ G * (pointTime n T + finishTime n T) ∧
    (pass n T G).peak ≤ space n T := by
  obtain ⟨ht, hp⟩ := run_bounds ⟨pointTime n T, space n T⟩ G
  unfold pass seq
  simp only [ht, Nat.mul_add]
  exact ⟨Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ hg), max_le hp le_rfl⟩

/-- Initial count plus at most one left-branch recount per bit.
Rank updates are charged separately by the decoder. -/
theorem prefix_bounds {q : ℕ} (hq : q ≤ n*T+1) (hg : 1 ≤ G) :
    (run (pass n T G) q).time ≤ G * ((n*T+1)*(pointTime n T + finishTime n T)) ∧
    (run (pass n T G) q).peak ≤ space n T := by
  obtain ⟨ht, hp⟩ := run_bounds (pass n T G) q
  obtain ⟨ht', hp'⟩ := pass_bounds n T hg
  rw [ht, Nat.mul_left_comm G]
  exact ⟨Nat.mul_le_mul hq ht', hp.trans hp'⟩

theorem buffer_address_width {i : ℕ} (hi : i ≤ buffers n T) :
    i.size ≤ word n T := by
  have h := Nat.size_le.mpr i.lt_two_pow_self
  unfold word
  omega

/-- The number of queries affects time only, even for the empty radix list
(the singleton grid). -/
theorem stream_bounds (rs : List ℕ) (hr : ∀ r ∈ rs, 1 ≤ r ∧ r ≤ n+1)
    (hd : rs.length ≤ 4*T) (hk : K ≤ n*(T-1)) {q : ℕ} (hq : q ≤ n*T+1) :
    rs.prod.size ≤ word n T ∧ GridWidth.width n T K ≤ word n T ∧
    (run (pass n T rs.prod) q).time ≤
      rs.prod * ((n*T+1)*(pointTime n T + finishTime n T)) ∧
    (run (pass n T rs.prod) q).peak ≤ space n T :=
  ⟨counter_width rs hr hd le_rfl, data_width hk,
    prefix_bounds hq (RowTableCost.capacity rs n hr).1⟩

end TemporalFiber.StreamCost
