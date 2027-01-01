module
public import TemporalFiber.Core
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace TemporalFiber.BitBounds

theorem suffix_count {α : Type*} [Fintype α] {h : ℕ}
    (f : α → Word h) (hf : Function.Injective f) :
    Fintype.card α ≤ 2 ^ h := by
  simpa [Word, Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem count_width {c h : ℕ} (hc : c ≤ 2 ^ h) : c.size ≤ h + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
  omega

theorem residual_product {d n : ℕ} (r : Fin d → ℕ) (hr : ∀ i, r i ≤ n) :
    (∏ i, (r i + 1)) ≤ (n + 1) ^ d := by
  calc
    _ ≤ ∏ _i : Fin d, (n + 1) :=
      Finset.prod_le_prod fun i _ => Nat.add_le_add_right (hr i) 1
    _ = _ := by simp

/-- Zero denotes a missing child. Valid addresses run from one through A * G. -/
theorem address_width {a A G n d : ℕ} (ha : a ≤ A * G) (hg : G ≤ (n + 1) ^ d) :
    a.size ≤ A.size + n.size * d := by
  apply Nat.size_le.mpr
  rw [pow_add, pow_mul]
  exact lt_of_le_of_lt (ha.trans (Nat.mul_le_mul_left A
    (hg.trans (Nat.pow_le_pow_left (Nat.lt_size_self n) d))))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (Nat.pow_pos (Nat.pow_pos (by decide))))

structure Entry where
  child₀ : ℕ
  child₁ : ℕ
  leftCount : ℕ
  keyBits : ℕ

def Entry.bits (e : Entry) : ℕ :=
  e.child₀.size + e.child₁.size + e.leftCount.size + e.keyBits

/-- Payload size with externally known field widths and a K-bit key budget. -/
theorem table_bits {m A G n d h K : ℕ} (t : Fin m → Entry)
    (hm : m ≤ A * G) (hg : G ≤ (n + 1) ^ d)
    (valid : ∀ i, (t i).child₀ ≤ m ∧ (t i).child₁ ≤ m ∧
      (t i).leftCount ≤ 2 ^ h ∧ (t i).keyBits ≤ K) :
    (∑ i, (t i).bits) ≤ A * G * (2 * (A.size + n.size * d) + (h + 1) + K) := by
  calc
    _ ≤ ∑ _i : Fin m, (2 * (A.size + n.size * d) + (h + 1) + K) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl, hr, hc, hk⟩ := valid i
      have h₀ := address_width (hl.trans hm) hg
      have h₁ := address_width (hr.trans hm) hg
      have hw := count_width hc
      unfold Entry.bits
      omega
    _ = m * _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

end TemporalFiber.BitBounds
