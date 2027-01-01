module
public import TemporalFiber.ReversalCode
public import TemporalFiber.ConditionalPanel

@[expose] public section
namespace TemporalFiber.LagIdentity
open Finset ReversalCode ConditionalPanel
variable {n T : ℕ} {X Y : Panel n T} {M N : Margins n T}

def changes (X : Panel n T) (t : Boundary T) :=
  univ.filter fun i => X i (left t) ≠ X i (right t)

def R (X : Panel n T) :=
  ∑ j : Window T, #(changes X (first j) ∩ changes X (second j))

def L (X : Panel n T) :=
  ∑ j : Window T, ∑ i, (X i (left (first j)) && X i (right (second j))).toNat

def offset (M : Margins n T) : ℤ :=
  ∑ j : Window T, ((M.d (first j) : ℤ) + M.d (second j) - M.c (right (first j)))

theorem reversal_bound (X : Panel n T) : R X ≤ n * (T-2) := by
  calc
    _ ≤ ∑ _j : Window T, n := by
      apply sum_le_sum
      intro j _
      exact (card_le_univ _).trans (by simp)
    _ = _ := by simp [Window,Nat.mul_comm]

theorem reversal_counts (X : Panel n T) : R X = ReversalCode.count X true +
    ReversalCode.count X false := by
  unfold R ReversalCode.count
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hm : left (second j) = right (first j) := rfl
  have e : changes X (first j) ∩ changes X (second j) =
      hits X j true ∪ hits X j false := by
    ext i
    simp only [changes,mem_inter,mem_filter,mem_univ,true_and,hm,mem_union,mem_hits]
    cases X i (left (first j)) <;> cases X i (right (first j)) <;>
      cases X i (right (second j)) <;> decide
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro i hi hi'
  exact Bool.noConfusion (((mem_hits _ _ _).mp hi).2.1.symm.trans
    ((mem_hits _ _ _).mp hi').2.1)

theorem bits (a b c : Bool) :
    ((a && c).toNat : ℤ) - (if a ≠ b ∧ b ≠ c then 1 else 0) =
      ((a && b).toNat : ℤ) + (b && c).toNat - b.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem lag (h : realizes X M) : (L X : ℤ) - R X = offset M := by
  unfold L R offset
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have hm : left (second j) = right (first j) := rfl
  have e : changes X (first j) ∩ changes X (second j) =
      univ.filter fun i => X i (left (first j)) ≠ X i (right (first j)) ∧
        X i (right (first j)) ≠ X i (right (second j)) := by
    ext i; simp [changes,hm]
  rw [e,← h.2.2,← h.2.2,← h.2.1]
  simp only [hm,← sum_boole, Nat.cast_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => bits _ _ _)

theorem same_offset (hc : M.c = N.c) (hd : M.d = N.d) : offset M = offset N := by
  simp only [offset,hc,hd]

theorem upper_tail (hx : realizes X M) (hy : realizes Y N)
    (hc : M.c = N.c) (hd : M.d = N.d) : L X ≤ L Y ↔ R X ≤ R Y := by
  have e := (lag hx).trans ((same_offset hc hd).trans (lag hy).symm)
  omega

theorem upper_tail_set (hx : realizes X M) (s : Finset (Panel n T))
    (hs : ∀ Y ∈ s, ∃ N, realizes Y N ∧ M.c = N.c ∧ M.d = N.d) :
    s.filter (fun Y => L X ≤ L Y) = s.filter (fun Y => R X ≤ R Y) := by
  apply filter_congr
  intro Y hY
  obtain ⟨N,hy,hc,hd⟩ := hs Y hY
  exact upper_tail hx hy hc hd

theorem short (X : Panel n T) (h : T ≤ 2) : L X = 0 ∧ R X = 0 := by
  have : IsEmpty (Window T) := by unfold Window; rw [Nat.sub_eq_zero_of_le h]; infer_instance
  simp [L,R]

noncomputable section

/-- Unnormalised tilted mass. Normalisation cancels in pairwise ratios. -/
def tilted (p : Parameters n T) (θ : ℝ) (X : Panel n T) :=
  prob p X * Real.exp (θ * L X)

theorem ratio (p : Parameters n T) (θ : ℝ) (hx : realizes X M) (hy : realizes Y N)
    (hc : M.c = N.c) (hd : M.d = N.d) :
    tilted p θ X / tilted p θ Y =
      prob p X / prob p Y * Real.exp (θ * ((R X : ℝ) - R Y)) := by
  have e := (lag hx).trans ((same_offset hc hd).trans (lag hy).symm)
  have z : (L X : ℤ) - L Y = (R X : ℤ) - R Y := by omega
  have r := congrArg (fun a : ℤ => (a : ℝ)) z
  simp only [Int.cast_sub,Int.cast_natCast] at r
  unfold tilted
  rw [mul_div_mul_comm,← Real.exp_sub,← mul_sub,r]

theorem positive_tilt (p : Parameters n T) {θ : ℝ} (hθ : 0 < θ)
    (hx : realizes X M) (hy : realizes Y N) (hc : M.c = N.c) (hd : M.d = N.d)
    (hr : R Y < R X) :
    prob p X / prob p Y < tilted p θ X / tilted p θ Y := by
  rw [ratio p θ hx hy hc hd]
  exact lt_mul_of_one_lt_right (div_pos (prob_pos p X) (prob_pos p Y))
    (Real.one_lt_exp_iff.mpr (mul_pos hθ (sub_pos.mpr (Nat.cast_lt.mpr hr))))

theorem fiber_ratio (p : Parameters n T) (θ : ℝ) (x y : Fiber M) :
    tilted p θ x.val / tilted p θ y.val =
      Real.exp (θ * ((R x.val : ℝ) - R y.val)) := by
  have hm := (mass_pos_iff p M).mpr ⟨x⟩
  have e := (conditional_uniform p M hm x).trans (conditional_uniform p M hm y).symm
  have eq : prob p x.val = prob p y.val := (div_left_inj₀ hm.ne').mp e
  rw [ratio p θ x.property y.property rfl rfl,eq,div_self (prob_pos p y.val).ne',one_mul]

end
end TemporalFiber.LagIdentity
