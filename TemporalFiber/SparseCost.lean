module
public import TemporalFiber.Blocks
public import TemporalFiber.BitBounds
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TemporalFiber.SparseCost
open Finset

variable {n q G m d : ℕ}

/-- Direct test for a single positive-length block. -/
theorem single_block (L C : ℕ) (hL : 0 < L) (r : Fin n → ℕ) :
    (∃ y : Fin n → Bool, (∀ i, L * (y i).toNat = r i) ∧
      ∑ i, (y i).toNat = C) ↔
    (∀ i, r i = 0 ∨ r i = L) ∧ (∑ i, if r i = L then 1 else 0) = C := by
  constructor
  · rintro ⟨y,h,hc⟩
    constructor
    · intro i
      rw [← h i]
      cases y i <;> simp
    · rw [← hc]
      apply sum_congr rfl
      intro i _
      rw [← h i]
      cases y i <;> simp [Ne.symm hL.ne']
  · rintro ⟨h,hc⟩
    refine ⟨fun i => decide (r i = L), ?_, ?_⟩
    · intro i
      rcases h i with hi | hi <;> simp [hi, Ne.symm hL.ne']
    · simpa [Bool.toNat] using hc

abbrev State (G : ℕ) := Fin G × Bool × ℕ

/-- At a fixed layer the selected aggregates are determined by the residual
index and last bit, including the contribution of zero padding. The affine
identity is the coefficient form of the completed basis supplied by TF-14. -/
theorem layer_card (s : Finset (State G)) (hm : m ≤ n)
    (rows : State G → Panel m q) (L : Fin q → ℕ) (a : Fin q)
    (f : Fin d → Word q → ℚ) (c : Fin d → ℚ) (b z : ℚ)
    (basis : ∀ w, (Blocks.weighted L w : ℚ) =
      b + z * ((w a).toNat : ℚ) + ∑ j, c j * f j w)
    (fixed : Fin G → Bool → Fin d → ℚ)
    (pad : ∀ x ∈ s, ∀ j, ∑ i, f j (rows x i) = fixed x.1 x.2.1 j)
    (done : ℕ)
    (score : ∀ x ∈ s, ∑ i, Blocks.weighted L (rows x i) = done + x.2.2) :
    s.card ≤ 2 * (n+1) * G := by
  let agg (x : State G) := ∑ i, (rows x i a).toNat
  have bound (x : State G) : agg x ≤ n := by
    calc
      _ ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ => by cases rows x i a <;> decide
      _ ≤ n := by simpa using hm
  have recover (x : State G) (hx : x ∈ s) :
      (done : ℚ) + x.2.2 = (m : ℚ)*b + z*(agg x : ℚ) +
        ∑ j, c j * fixed x.1 x.2.1 j := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (score x hx)
    rw [Nat.cast_sum, Nat.cast_add] at h
    rw [← h]
    simp only [basis, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, agg, Nat.cast_sum]
    rw [sum_comm (f := fun i j => c j * f j (rows x i))]
    simp only [← mul_sum, pad x hx]
  let key (x : ↥s) : (Bool × Fin (n+1)) × Fin G :=
    ((x.val.2.1, ⟨agg x, Nat.lt_succ_of_le (bound x)⟩), x.val.1)
  have inj : Function.Injective key := by
    intro x y h
    have hr : x.val.1 = y.val.1 := congrArg Prod.snd h
    have hl : x.val.2.1 = y.val.2.1 := congrArg (fun k => k.1.1) h
    have ha : agg x = agg y := congrArg (fun k => k.1.2.val) h
    have e := recover x x.property
    rw [hr, hl, ha, ← recover y y.property] at e
    exact Subtype.ext (Prod.ext hr (Prod.ext hl (by exact_mod_cast add_left_cancel e)))
  simpa using Fintype.card_le_of_injective key inj

/-- Row start has no previous bit and zero partial score. -/
theorem start_card {α : Type*} [Fintype α] (res : α → Fin G)
    (h : Function.Injective res) (n : ℕ) : Fintype.card α ≤ 2*(n+1)*G := by
  have hc := Fintype.card_le_of_injective res h
  rw [Fintype.card_fin] at hc
  exact hc.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by omega)))

theorem count_width {α : Type*} [Fintype α] (code : α → Word (n*q))
    (h : Function.Injective code) : (Fintype.card α).size ≤ n*q+1 :=
  BitBounds.count_width (BitBounds.suffix_count code h)

/-- B bounds the binary widths of individual block lengths. -/
theorem total_width (L : Fin q → ℕ) (B : ℕ) (h : ∀ i, (L i).size ≤ B) :
    (∑ i, L i).size ≤ q + B + 1 := by
  apply BitBounds.count_width
  rw [pow_add]
  calc
    _ ≤ ∑ _i : Fin q, 2^B := sum_le_sum fun i _ => (Nat.size_le.mp (h i)).le
    _ = q * 2^B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ q.lt_two_pow_self.le

def factor (n q : ℕ) := (n*q+1) * (2*(n+1))
def addr (n q : ℕ) := factor n q + n*(4*q) + 1

theorem address_width {i : ℕ} (hi : i ≤ factor n q * G)
    (hg : G ≤ (n+1)^d) (hd : d ≤ 4*q) : i.size ≤ addr n q := by
  have h := BitBounds.address_width hi hg
  have hs := Nat.size_le.mpr (factor n q).lt_two_pow_self
  have hm := Nat.mul_le_mul (Nat.size_le.mpr n.lt_two_pow_self) hd
  unfold addr
  omega

/-- Padded word covers scores, counts, residual digits and pointers. -/
def word (n q B : ℕ) := addr n q + q + B + n*q + n + 4
def record (n q B : ℕ) := (4*q+16) * word n q B
def readStep (n q B : ℕ) := addr n q + 3 * word n q B

/-- Tree contract: each level compares a key, follows pointers and allows
rebalancing. Charge two child searches/inserts, a reverse count update,
and a scan for pins and score feasibility. -/
def visit (n q B height : ℕ) :=
  2 * (height+1) * (12 * (addr n q + record n q B)) +
    8 * (addr n q + record n q B) + (n*q+4*q+8) * word n q B

def heightBound (n q : ℕ) := 2 * addr n q + 2

/-- A balanced tree with height at most twice the bit length plus two. -/
theorem tree_height {h k : ℕ} (hk : k ≤ 2*(n+1)*G)
    (ht : h ≤ 2*k.size+2) (hg : G ≤ (n+1)^d) (hd : d ≤ 4*q) :
    h ≤ heightBound n q := by
  have hi : k ≤ factor n q * G := by
    unfold factor
    rw [Nat.mul_assoc]
    exact hk.trans (Nat.le_mul_of_pos_left _ (by omega))
  have := address_width hi hg hd
  unfold heightBound
  omega

/-- Forward and backward work is billed together at each reachable node.
The retained tree and table share a record. Scratch fits one extra record
per node by the allocation contract. -/
theorem sparse_bounds (B : ℕ) (nodes height : Fin (n*q+1) → ℕ)
    (hn : ∀ i, nodes i ≤ 2*(n+1)*G)
    (hh : ∀ i, height i ≤ 2*(nodes i).size+2)
    (hg : G ≤ (n+1)^d) (hd : d ≤ 4*q) :
    (∑ i, nodes i * visit n q B (height i)) ≤
      G * (factor n q * visit n q B (heightBound n q)) ∧
    (∑ i, nodes i * (2 * record n q B)) ≤ G * (factor n q * (2 * record n q B)) := by
  have bound (f : Fin (n*q+1) → ℕ) (p : ℕ) (hf : ∀ i, f i ≤ p) :
      (∑ i, nodes i * f i) ≤ G * (factor n q * p) := by
    calc
      _ ≤ ∑ _i : Fin (n*q+1), 2*(n+1)*G*p :=
        sum_le_sum fun i _ => Nat.mul_le_mul (hn i) (hf i)
      _ = _ := by
        simp [factor]
        ring
  refine ⟨bound _ _ ?_, bound _ _ (fun _ => le_rfl)⟩
  intro i
  have ht := tree_height (hn i) (hh i) hg hd
  unfold visit
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))) le_rfl) le_rfl

theorem read_cost (n q B : ℕ) : readStep n q B ≤ 4 * word n q B := by
  unfold readStep word
  omega

/-- Explicit expansion writes one bit for each copy of a block per row. -/
theorem expansion (n : ℕ) (L : Fin q → ℕ) :
    ∑ j, n * L j = n * ∑ j, L j := (mul_sum _ _ _).symm

end TemporalFiber.SparseCost
