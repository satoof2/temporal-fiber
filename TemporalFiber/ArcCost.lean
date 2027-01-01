module
public import TemporalFiber.Windows
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Size

@[expose] public section
namespace TemporalFiber.ArcCost
open Polynomial Finset
variable {n T d b : ℕ} {P Q : ℕ[X]}

def Fits (P : ℕ[X]) (d b : ℕ) := P.natDegree ≤ d ∧ P.eval 1 ≤ 2^b

theorem Fits.mul {e c : ℕ} (hp : Fits P d b) (hq : Fits Q e c) :
    Fits (P*Q) (d+e) (b+c) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [eval_mul, pow_add]
  exact Nat.mul_le_mul hp.2 hq.2

theorem Fits.mono {e c : ℕ} (hp : Fits P d b) (hd : d ≤ e) (hb : b ≤ c) :
    Fits P e c := ⟨hp.1.trans hd, hp.2.trans (Nat.pow_le_pow_right (by decide) hb)⟩

theorem width {x : ℕ} (h : x ≤ 2^b) : x.size ≤ b+1 :=
  Nat.size_le.mpr (by rw [pow_succ]; have := Nat.two_pow_pos b; omega)

theorem Fits.coeff (hp : Fits P d b) (j : ℕ) : (P.coeff j).size ≤ b+1 := by
  apply width
  apply le_trans _ hp.2
  by_cases h : P.natDegree < j
  · rw [coeff_eq_zero_of_natDegree_lt h]; exact Nat.zero_le _
  have e := congrArg (fun f : ℕ[X] => f.eval 1) P.as_sum_range_C_mul_X_pow
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at e
  rw [e]
  exact single_le_sum (f := P.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

structure Group where
  m : ℕ
  u : ℕ
  v : ℕ
  marked : u ≤ m
  switches : v ≤ m
  positive : 0 < m

noncomputable def factor (g : Group) := Windows.B g.m g.u g.v

theorem local_bound (g : Group) : Fits (factor g) g.m g.m := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [factor, Windows.coeff_B, Windows.ways, ite_eq_right (by have := g.switches; omega)]
  · rw [factor, Windows.eval_one g.marked]
    exact Nat.choose_le_two_pow _ _

def rows (gs : List Group) := (gs.map Group.m).sum

noncomputable def kernel (gs : List Group) := (gs.map factor).prod

theorem groups (gs : List Group) :
    gs.length ≤ rows gs ∧ Fits (kernel gs) (rows gs) (rows gs) := by
  induction gs with
  | nil => simp [rows, kernel, Fits]
  | cons g gs ih =>
    have h : rows (g::gs) = g.m + rows gs := by simp [rows]
    rw [h, List.length_cons]
    exact ⟨by have := ih.1; have := g.positive; omega, (local_bound g).mul ih.2⟩

theorem merge {ι : Type*} (s : Finset ι) (f : ι → ℕ[X])
    (h : ∀ i ∈ s, Fits (f i) d b) (hc : s.card ≤ 2^(n*T)) :
    Fits (∑ i ∈ s, f i) d (b+n*T) := by
  refine ⟨natDegree_sum_le_of_forall_le s f (fun i hi => (h i hi).1), ?_⟩
  rw [eval_finsetSum, pow_add, mul_comm]
  calc
    _ ≤ ∑ _ ∈ s, 2^b := sum_le_sum fun i hi => (h i hi).2
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc


/-- Each list may also be a partial list of groups. Each incoming family
may be a partial merge. The distinct incoming arcs are indexed separately. -/
inductive Message (n T : ℕ) : ℕ → ℕ[X] → Prop
  | first (W : ℕ) (hw : W ≤ 2^n) : Message n T 0 (C W)
  | step {r a : ℕ} (p : Fin a → ℕ[X]) (gs : Fin a → List Group)
      (arcs : a ≤ 2^(n*T)) (prev : ∀ i, Message n T r (p i))
      (budget : ∀ i, rows (gs i) ≤ n) :
      Message n T (r+1) (∑ i, p i * kernel (gs i))

def exponent (n T r : ℕ) := n + (n+n*T)*r

theorem message_bound {r : ℕ} (h : Message n T r P) :
    Fits P (n*r) (exponent n T r) := by
  induction h with
  | first W hw => simpa [Fits, exponent] using hw
  | @step r a p gs arcs prev budget ih =>
    rw [Nat.mul_succ, show exponent n T (r+1) = exponent n T r + n + n*T by
      unfold exponent; rw [Nat.mul_succ]; omega]
    apply merge
    · intro i _
      exact (ih i).mul ((groups _).2.mono (budget i) (budget i))
    · simpa using arcs

theorem first_weight (gs : List Group) (h : rows gs ≤ n) :
    (gs.map fun g => g.m.choose g.v).prod ≤ 2^n := by
  have e : (kernel gs).eval 1 = (gs.map fun g => g.m.choose g.v).prod := by
    induction gs with
    | nil => simp [kernel]
    | cons g gs ih =>
      change ((factor g) * kernel gs).eval 1 = g.m.choose g.v * _
      rw [eval_mul, factor, Windows.eval_one g.marked, ih (by
        unfold rows at *; simp at h; omega)]
      rfl
  rw [← e]
  exact ((groups gs).2.mono h h).2

def bits (n T : ℕ) := exponent n T T + n*T + 1

theorem partial_product {r : ℕ} (h : Message n T r P) (hr : r < T)
    (gs : List Group) (hg : rows gs ≤ n) :
    Fits (P * kernel gs) (n*T) (bits n T - 1) := by
  apply ((message_bound h).mul ((groups gs).2.mono hg hg)).mono
  · simpa [Nat.mul_succ] using Nat.mul_le_mul_left n hr
  · have e := Nat.mul_le_mul_left (n+n*T) hr
    rw [Nat.mul_succ] at e
    unfold bits exponent
    omega

theorem final_sum {r a : ℕ} (p : Fin a → ℕ[X]) (ha : a ≤ 2^(n*T))
    (hp : ∀ i, Message n T r (p i)) (hr : r ≤ T) :
    Fits (∑ i, p i) (n*T) (bits n T - 1) := by
  have h := merge (n := n) (T := T) univ p (fun i _ => message_bound (hp i)) (by simpa)
  exact h.mono (Nat.mul_le_mul_left _ hr) (by
    unfold bits exponent
    have := Nat.mul_le_mul_left (n+n*T) hr
    omega)

theorem constant_case (W : ℕ) (hw : W ≤ 2^n) : Fits (C W) (n*T) (bits n T - 1) := by
  simp only [Fits, natDegree_C, eval_C, Nat.zero_le, true_and]
  exact hw.trans (Nat.pow_le_pow_right (by decide) (by unfold bits exponent; omega))

theorem pascal {m : ℕ} (hm : m ≤ n) (j : ℕ) : (m.choose j).size ≤ n+1 :=
  width ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hm))

/-- Any partial accumulation in schoolbook convolution. -/
theorem convolution_width (h : Fits (P*Q) d b) (j : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s ⊆ antidiagonal j) :
    (∑ a ∈ s, P.coeff a.1 * Q.coeff a.2).size ≤ b+1 := by
  apply le_trans _ (h.coeff j)
  apply Nat.size_le_size
  rw [coeff_mul]
  exact sum_le_sum_of_subset hs

/-- A layer-local arc ID and a coefficient index. -/
theorem indices {a j : ℕ} (ha : a < 2^(n*T)) (hj : j ≤ n*T) :
    a.size ≤ n*T ∧ j.size ≤ n*T := by
  exact ⟨Nat.size_le.mpr ha, Nat.size_le.mpr (lt_of_le_of_lt hj (Nat.lt_two_pow_self))⟩

/-- Bit RAM contract. A slot includes two indexed reads, a multiply-add,
loop control and a write. Use a common width for counts and composite addresses.
The graph supplies adjacency lists, including distinct parallel arc IDs. -/
def slot (n T : ℕ) := 32 * (bits n T + 4*(n*T+n+T+1))^2

/-- One Pascal square, initial group products, final array addition and overhead. -/
def arcSlots (n T : ℕ) := (n+1)^2 + n + (n*T+1) + 1

/-- Up to n local arrays and convolutions, followed by a single merge.
The outgoing multiplicity is already incorporated in the factors. -/
def pairSlots (n T : ℕ) := n * ((n+1) + (n*T+1)^2 + 1) + (n*T+1) + 1

theorem pair_budget (gs : List Group) (hg : rows gs ≤ n) (hd : d ≤ n*T) :
    (gs.map (fun g => g.v+1 + (d+1)^2 + 1)).sum + (d+1) + 1 ≤ pairSlots n T := by
  have hd' := Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 2
  have aux : (gs.map (fun g => g.v+1 + (d+1)^2 + 1)).sum ≤
      gs.length * ((n+1) + (n*T+1)^2 + 1) := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have e : g.m + rows gs ≤ n := hg
      have h := ih (by omega)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := g.switches
      omega
  have := aux.trans (Nat.mul_le_mul_right _ ((groups gs).1.trans hg))
  unfold pairSlots
  omega

/-- The extra arc covers a constant output on a graph with no arcs.
The two lists enumerate arcs and ordered adjacent pairs, respectively. -/
theorem work (arcs pairs : List ℕ)
    (ha : ∀ x ∈ arcs, x ≤ arcSlots n T)
    (hp : ∀ x ∈ pairs, x ≤ pairSlots n T) :
    (arcSlots n T + arcs.sum + pairs.sum) * slot n T ≤
    ((arcs.length+1)*arcSlots n T + pairs.length*pairSlots n T) * slot n T := by
  have aux (xs : List ℕ) (k : ℕ) (h : ∀ x ∈ xs, x ≤ k) : xs.sum ≤ xs.length*k := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at h
      rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih h.2) h.1
  apply Nat.mul_le_mul_right
  rw [Nat.succ_mul]
  have := aux arcs _ ha
  have := aux pairs _ hp
  omega

theorem arc_budget (gs : List Group) (hg : rows gs ≤ n) (hd : d ≤ n*T) :
    (n+1)^2 + gs.length + (d+1) + 1 ≤ arcSlots n T := by
  have := (groups gs).1.trans hg
  unfold arcSlots
  omega

theorem final_width (h : Fits P (n*T) (bits n T - 1)) (j : ℕ) :
    (P.coeff j).size ≤ bits n T := by
  simpa [bits] using h.coeff j

end TemporalFiber.ArcCost
