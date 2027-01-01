module
public import TemporalFiber.Rank
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TemporalFiber
namespace UniformCost
open Filter

def width (n : ℕ) := (n - 1).size
def capacity (n : ℕ) := 2 ^ width n
noncomputable def accept (n : ℕ) : ℝ := n / (capacity n : ℝ)

variable {n : ℕ}

theorem fits (n : ℕ) : n ≤ capacity n := by
  unfold capacity width
  have := Nat.lt_size_self (n - 1)
  omega

theorem tight (hn : 1 < n) : capacity n < 2 * n := by
  have hk : 0 < width n := Nat.lt_size.mpr (by simp; omega)
  have h : 2 ^ (width n - 1) ≤ n - 1 := Nat.lt_size.mp (by change _ < width n; omega)
  unfold capacity
  calc
    _ = 2 * 2 ^ (width n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    _ < _ := by omega

/-- Any bijection transports independent fair bits to a uniform candidate. -/
noncomputable def encode (n : ℕ) : Word (width n) ≃ Fin (capacity n) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Word, capacity])

def draw (n : ℕ) (x : Fin (capacity n)) : Option (Fin n) :=
  if h : x.val < n then some ⟨x.val, h⟩ else none

theorem empty (x : Fin (capacity 0)) : draw 0 x = none := by simp [draw]

theorem singleton : width 1 = 0 ∧ ∀ x : Fin (capacity 1), draw 1 x = some 0 := by
  constructor
  · rfl
  intro x
  have hx : x.val < 1 := x.isLt
  rw [draw, dite_eq_left hx]
  exact congrArg some (Subsingleton.elim _ _)

theorem candidate (i : Fin n) (x : Fin (capacity n)) :
    draw n x = some i ↔ x = Fin.castLE (fits n) i := by
  unfold draw
  split
  · simp [Fin.ext_iff]
  · rename_i h
    simp [Fin.ext_iff, show x.val ≠ i.val by omega]

theorem bounds (hn : 1 < n) : 1 / 2 < accept n ∧ accept n ≤ 1 := by
  have hc : (0 : ℝ) < capacity n := by unfold capacity; positivity
  unfold accept
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hc, one_mul, mul_comm]
    exact_mod_cast tight hn
  · rw [div_le_iff₀ hc, one_mul]
    exact_mod_cast fits n

/-- Under independent fresh blocks the chance of reaching trial t+1 is q^t.
The expectation is expressed by the nonnegative integer tail sum. -/
theorem retry (hn : 1 < n) :
    Tendsto (fun t : ℕ => (1 - accept n)^t) atTop (nhds 0) ∧
    HasSum (fun t : ℕ => (1 - accept n)^t) (1 / accept n) ∧
    1 / accept n < 2 := by
  obtain ⟨h, h'⟩ := bounds hn
  have hq := sub_nonneg.mpr h'
  have hlt : 1 - accept n < 1 := by linarith
  refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt, ?_, ?_⟩
  · simpa [one_div] using hasSum_geometric_of_lt_one hq hlt
  · rw [div_lt_iff₀ (by linarith : 0 < accept n)]
    linarith


/-- Count the successful blocks, each with mass 1 / capacity n. -/
theorem success_count (n : ℕ) :
    (Finset.univ.filter fun w : Word (width n) =>
      (draw n (encode n w)).isSome).card = n := by
  let f := fun i : Fin n => (encode n).symm (Fin.castLE (fits n) i)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val (n := capacity n)) ((encode n).symm.injective h))
  have he : (Finset.univ.filter fun w : Word (width n) =>
      (draw n (encode n w)).isSome) = Finset.univ.image f := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      cases hd : draw n (encode n w) with
      | none => simp [hd] at h
      | some i =>
        refine ⟨i, ?_⟩
        unfold f
        rw [← (candidate i _).mp hd]
        simp
    · rintro ⟨i, rfl⟩
      rw [(candidate i _).mpr (by simp [f])]
      rfl
  rw [he, Finset.card_image_of_injective _ hf]
  simp

noncomputable def failures (n : ℕ) :=
  Finset.univ.filter fun w : Word (width n) => ¬ (draw n (encode n w)).isSome

/-- Fresh independent fair bits make all length-t block histories equiprobable.
Only the numerator restricts the blocks to rejections. -/
theorem tail_count (n t : ℕ) :
    (Fintype.card (Fin t → ↥(failures n)) : ℝ) /
      Fintype.card (Fin t → Word (width n)) = (1 - accept n)^t := by
  have hw : Fintype.card (Word (width n)) = capacity n := by
    simpa using Fintype.card_congr (encode n)
  have h : n + (failures n).card = capacity n := by
    rw [← hw, ← Finset.card_univ]
    have he := (Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun w : Word (width n) => (draw n (encode n w)).isSome))
    rw [success_count] at he
    exact he
  have hc : (capacity n : ℝ) ≠ 0 := by unfold capacity; positivity
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, hw, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, ← div_pow]
  congr 1
  unfold accept
  rw [← div_self hc, ← sub_div, show (capacity n : ℝ) - n = (failures n).card by
    rw [sub_eq_iff_eq_add, add_comm]; exact_mod_cast h.symm]

/-- The first success occurs after t rejections with total mass one. -/
theorem stops (hn : 1 < n) :
    HasSum (fun t : ℕ => (1 - accept n)^t * accept n) 1 := by
  have hp : 0 < accept n := by linarith [(bounds hn).1]
  simpa [hp.ne'] using (retry hn).2.1.mul_right (accept n)

/-- Aggregate independent histories ending at one specified rank. -/
theorem rank_mass (hn : 1 < n) (i : Fin n) :
    HasSum (fun t : ℕ => (1 - accept n)^t *
      ((Finset.univ.filter fun w : Word (width n) =>
        draw n (encode n w) = some i).card / (capacity n : ℝ))) (1 / (n : ℝ)) := by
  have he : (Finset.univ.filter fun w : Word (width n) =>
      draw n (encode n w) = some i) = {(encode n).symm (Fin.castLE (fits n) i)} := by
    ext w
    simp [candidate, Equiv.eq_symm_apply]
  simp only [he, Finset.card_singleton, Nat.cast_one]
  have hc : (0 : ℝ) < capacity n := by unfold capacity; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  convert (retry hn).2.1.mul_right (1 / (capacity n : ℝ)) using 1
  unfold accept
  field_simp

theorem decoded {α : Type*} [DecidableEq α] (hn : 1 < n) (e : Fin n ≃ α) (z : α) :
    HasSum (fun t : ℕ => (1 - accept n)^t *
      ((Finset.univ.filter fun w : Word (width n) =>
        (draw n (encode n w)).map e = some z).card / (capacity n : ℝ)))
      (((Finset.univ.filter fun i => e i = z).card : ℚ) / n : ℚ) := by
  rw [(rank_uniform e (by omega) z).1]
  have he (x : Option (Fin n)) : x.map e = some z ↔ x = some (e.symm z) := by
    cases x <;> simp [Equiv.eq_symm_apply]
  simpa only [he, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    rank_mass hn (e.symm z)

/-- Per trial charge k draws, k+1 comparison bits, k reset bits and a branch. -/
def charge (n : ℕ) := width n + (width n + 1) + width n + 1

theorem expected (hn : 1 < n) :
    HasSum (fun t : ℕ => (1 - accept n)^t * width n) (width n / accept n) ∧
    HasSum (fun t : ℕ => (1 - accept n)^t * charge n) (charge n / accept n) ∧
    charge n / accept n < 2 * (charge n : ℝ) := by
  have h (c : ℕ) : HasSum (fun t : ℕ => (1 - accept n)^t * c) (c / accept n) := by
    simpa only [div_mul_eq_mul_div, one_mul] using (retry hn).2.1.mul_right (c : ℝ)
  refine ⟨h _, h _, ?_⟩
  have hc : (0 : ℝ) < charge n := by unfold charge; positivity
  simpa only [div_mul_eq_mul_div, one_mul] using mul_lt_mul_of_pos_right (retry hn).2.2 hc

/-- Reuse one candidate buffer and the threshold register on every retry. -/
theorem workspace (n : ℕ) (x : Fin (capacity n)) :
    x.val.size ≤ width n ∧ n.size ≤ width n + 1 := by
  refine ⟨Nat.size_le.mpr x.isLt, Nat.size_le.mpr ?_⟩
  rw [pow_succ]
  have h := fits n
  have hp : 0 < capacity n := by unfold capacity; positivity
  unfold capacity at *
  omega

end UniformCost
end TemporalFiber
