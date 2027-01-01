module
public import Mathlib.Algebra.BigOperators.Intervals
public import TemporalFiber.Lower
public import TemporalFiber.Conformal

@[expose] public section
namespace TemporalFiber.Upper
noncomputable section
open Frequency Lower Moves Conformal Finset
variable {n T : ℕ}

abbrev Rows (T : ℕ) := Fin T ⊕ Fin T ⊕ Fin T

def index (p : Interval (n+1)) : Fin (n+1) :=
  ⟨n - (p.a + p.b), by omega⟩

def first (p : Interval (n+1)) : Fin (n+1) := ⟨p.a, by have := p.valid; omega⟩
def last (p : Interval (n+1)) : Fin (n+1) := ⟨n - p.b, by omega⟩

/-- The first block indexes lengths 1 through n+1. -/
def matrix (n : ℕ) : Matrix (Rows (n+1)) (Interval (n+1)) ℤ :=
  Matrix.of fun r p => match r with
    | .inl t => if index p = t then 1 else 0
    | .inr (.inl t) => if first p = t then 1 else 0
    | .inr (.inr t) => if last p = t then 1 else 0

theorem norm_sq (p : Interval (n+1)) :
    ∑ i, realA (matrix n) i p ^ 2 = 3 := by
  simp [Fintype.sum_sum_type, realA, matrix, apply_ite, ite_pow]
  norm_num

theorem rank_bound (n : ℕ) : (realA (matrix n)).rank ≤ 3*(n+1) := by
  apply (Matrix.rank_le_card_height _).trans
  simp [Rows]
  omega

variable (x y : Interval (n+1) → ℕ)

theorem length_row (t : Fin (n+1)) :
    totals (matrix n) x (.inl t) = (lengths id x (t.val+1) : ℤ) := by
  unfold totals Matrix.mulVec dotProduct lengths
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  have eq : index p = t ↔ n+1 - (p.a+p.b) = t.val+1 := by
    rw [Fin.ext_iff]; unfold index; have := p.valid; simp only; omega
  simp [matrix, eq, mul_comm]

theorem first_row (t : Fin (n+1)) :
    totals (matrix n) x (.inr (.inl t)) = (starts id x t : ℤ) := by
  simp [totals, Matrix.mulVec, dotProduct, starts, matrix, first, Fin.ext_iff, mul_comm]

theorem last_row (t : Fin (n+1)) :
    totals (matrix n) x (.inr (.inr t)) = (ends id x t : ℤ) := by
  unfold totals Matrix.mulVec dotProduct ends
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  have eq : last p = t ↔ p.b = n - t.val := by
    rw [Fin.ext_iff]; unfold last; have := p.valid; simp only; omega
  simp [matrix, eq, mul_comm]

theorem outside (j : ℕ) (h : j = 0 ∨ n+1 < j) : lengths id x j = 0 := by
  apply sum_eq_zero
  intro p _
  have := p.valid
  simp [show n+1 - (p.a+p.b) ≠ j by omega]

theorem fibers :
    IntModel (n+1) x = IntModel (n+1) y ↔ totals (matrix n) x = totals (matrix n) y := by
  change summary (word ∘ id) x = summary (word ∘ id) y ↔ _
  rw [summary, summary, Prod.mk.injEq, Prod.mk.injEq, projections id x y]
  constructor
  · rintro ⟨hl,ha,hb⟩
    funext r
    rcases r with t | t | t
    · rw [length_row,length_row,hl]
    · rw [first_row,first_row,ha]
    · rw [last_row,last_row,hb]
  · intro h
    refine ⟨?_,?_,?_⟩
    · funext j
      by_cases hj : j = 0 ∨ n+1 < j
      · rw [outside x j hj, outside y j hj]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have e := congrFun h (.inl ⟨j,by omega⟩)
      rw [length_row,length_row] at e
      exact_mod_cast e
    · funext t
      have e := congrFun h (.inr (.inl t))
      rw [first_row,first_row] at e
      exact_mod_cast e
    · funext t
      have e := congrFun h (.inr (.inr t))
      rw [last_row,last_row] at e
      exact_mod_cast e

theorem transfer {k : ℕ} (h : Bounded (totals (matrix n)) k) :
    Bounded (IntModel (n+1)) k := by
  obtain ⟨M,hc,hb⟩ := h
  refine ⟨M,fun a b e => ?_,hb⟩
  have hs : Step (totals (matrix n)) M = Step (IntModel (n+1)) M := by
    funext u v
    simp only [Step, fibers]
  unfold Moves.Path
  rw [← hs]
  exact hc a b ((fibers a b).mp e)

def diagonal (T : ℕ) : Interval T ≃ (Σ i : Fin T, Fin (i.val+1)) where
  toFun p := ⟨⟨p.a+p.b,p.valid⟩,⟨p.a,by simp⟩⟩
  invFun z := ⟨z.2.val,z.1.val-z.2.val,by have := z.2.isLt; omega⟩
  left_inv := by rintro ⟨a,b,h⟩; simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩
    change (⟨⟨a+(i-a),_⟩,⟨a,_⟩⟩ : Σ j : Fin T, Fin (j.val+1)) = _
    have eq : a+(i-a) = i := by simp only at ha; omega
    exact Sigma.ext (Fin.ext eq) (by
      exact (Fin.heq_ext_iff (by simp [eq])).mpr rfl)

theorem columns (T : ℕ) : Fintype.card (Interval T) = T*(T+1)/2 := by
  rw [Fintype.card_congr (diagonal T), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  have e : ∑ i ∈ range T, (i+1) = ∑ i ∈ range (T+1), i := by
    rw [sum_range_succ', Nat.add_zero]
  rw [e, sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

theorem size_le (T : ℕ) : Fintype.card (Interval T) ≤ T*T := by
  rw [columns]
  cases T with
  | zero => decide
  | succ n => apply Nat.div_le_of_le_mul; nlinarith

theorem upper (n : ℕ) :
    Bounded (IntModel (n+1)) ((n+1)*(n+1)*(3*(n+1)+1)*2^(3*(n+1))) := by
  have hc : 1 ≤ Real.sqrt 3 := by norm_num
  have hd : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  apply transfer
  apply Conformal.bounded (matrix n) hc
  · intro p
    rw [norm_sq,Real.sq_sqrt (by norm_num)]
  · have hr := rank_bound n
    unfold rayBound
    push_cast
    rw [← mul_assoc]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact_mod_cast size_le (n+1)
      · exact_mod_cast Nat.add_le_add_right hr 1
    · exact (pow_le_pow_left₀ (by positivity) hd _).trans (pow_le_pow_right₀ (by norm_num) hr)

theorem exponential (T : ℕ) (ht : 0 < T) :
    Bounded (IntModel T) (2^(8*T)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨M,hc,hb⟩ := upper n
  refine ⟨M,hc,fun g hg => (hb g hg).trans ?_⟩
  change (n+1)*(n+1)*(3*(n+1)+1)*2^(3*(n+1)) ≤ 2^(8*(n+1))
  generalize n+1 = t
  have a := (Nat.lt_two_pow_self (n := t)).le
  have b : 3*t+1 ≤ 2^(3*t) := Nat.lt_two_pow_self
  calc
    _ ≤ 2^t * 2^t * 2^(3*t) * 2^(3*t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul a a) b)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, show t+t+3*t+3*t = 8*t by ring]

/-- Both degree statements concern uniform bounds over all fibers. Only the
interval alphabet is assigned an exponential upper bound. -/
theorem theorem_eight (T : ℕ) (ht : 71 ≤ T) :
    Bounded (IntModel T) (2^(8*T)) ∧
    (∀ k, Bounded (Full T) k → Bounded (IntModel T) k) ∧
    ∀ k, Bounded (IntModel T) k → 14 * 2^((T-7)/64) - 12 ≤ k :=
  ⟨exponential T (by omega), fun _ => comparison, fun _ => interval_lower (by omega) (by omega)⟩

/-- Explicit exponential sandwich for the least interval degree. Any
universal bound for the full alphabet also dominates this minimum. -/
theorem interval_order (T : ℕ) (ht : 71 ≤ T) :
    ∃ μ : ℕ, IsLeast {k | Bounded (IntModel T) k} μ ∧
      2^(T/128) ≤ μ ∧ μ ≤ 2^(8*T) ∧ ∀ k, Bounded (Full T) k → μ ≤ k := by
  classical
  obtain ⟨hu,hc,hl⟩ := theorem_eight T ht
  have ex : ∃ k, Bounded (IntModel T) k := ⟨_,hu⟩
  have hm := Nat.find_spec ex
  refine ⟨Nat.find ex, ⟨hm,fun _ hk => Nat.find_min' ex hk⟩, ?_,
    Nat.find_min' ex hu, fun k hk => Nat.find_min' ex (hc k hk)⟩
  have a := hl _ hm
  have b : 2^(T/128) ≤ (2:ℕ)^((T-7)/64) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have c : 0 < (2:ℕ)^((T-7)/64) := by positivity
  omega

end
end TemporalFiber.Upper
