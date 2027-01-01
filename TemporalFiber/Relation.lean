module
public import TemporalFiber.Rectangles
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TemporalFiber.Rectangles
variable {m : ℕ} (v : Layer m → ℤ)

def cells (i j : ℕ) := ∑ k, v k * (rect k).cell i j
def corners (i j : ℕ) := ∑ k, v k * (rect k).corner i j

def x (h : ℕ) := if e : h < m then v (some (⟨h,e⟩,0)) else v none

def localSum (h : Fin m) (i j : ℕ) :=
  ∑ s : Fin 6, v (some (h,s)) * (stage (2*h.val) s).cell i j

private theorem split_cells (h : Fin m) (i b : ℕ) (hi : i < 3) (hb : b < 2) :
    cells v i (2*h.val+b) = localSum v h i (2*h.val+b) +
      if b = 1 ∧ (i = 1 ∨ h.val+1 < m) then x v (h.val+1) else 0 := by
  rw [cells, Fintype.sum_option, Fintype.sum_prod_type]
  change v none * (rect (m := m) none).cell i _ + (∑ k, localSum v k i (2*h.val+b)) = _
  have aux (k : Fin m) :
      localSum v k i (2*h.val+b) =
      (if h = k then localSum v h i (2*h.val+b) else 0) +
      (if b = 1 ∧ k.val = h.val+1 then v (some (k,0)) else 0) := by
    by_cases e : h = k
    · subst k
      simp
    rw [ite_eq_right e, zero_add]
    have ne : h.val ≠ k.val := fun a => e (Fin.ext a)
    have z (s : Fin 6) (hs : s ≠ 0) : (stage (2*k.val) s).cell i (2*h.val+b) = 0 := by
      match s with
      | 0 => exact (hs rfl).elim
      | 1 | 2 | 3 | 4 | 5 => simp [stage, Rect.cell] at *; omega
    unfold localSum
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · simp [stage, Rect.cell, hi]
      split_ifs <;> first | rfl | omega
    · intro s _ hs
      rw [z s hs, mul_zero]
    · simp
  rw [Finset.sum_congr rfl (fun k _ => aux k)]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have tailEq : (rect (m := m) none).cell i (2*h.val+b) =
      if b = 1 ∧ i = 1 ∧ h.val+1 = m then 1 else 0 := by
    simp only [rect, Rect.cell]
    split_ifs <;> omega
  rw [tailEq]
  by_cases e : h.val+1 < m
  · have eq (k : Fin m) : k.val = h.val+1 ↔ (⟨h.val+1,e⟩ : Fin m) = k := by
      rw [Fin.ext_iff]; exact eq_comm
    by_cases a : b = 1 <;> simp [eq, a, x, e, show h.val+1 ≠ m by omega]
  · have ne (k : Fin m) : k.val ≠ m := by omega
    simp [ne, x, show h.val+1 = m by omega, add_comm]

theorem cell0 (h : Fin m) :
    cells v 0 (2*h.val+0) = v (some (h,0)) + v (some (h,2)) := by
  rw [split_cells v h _ _ (by decide) (by decide)]
  have a : 2*h.val - 1 ≤ 2*h.val := Nat.sub_le _ _
  simp [localSum, Fin.sum_univ_succ, stage, Rect.cell, a]

theorem cell1 (h : Fin m) :
    cells v 1 (2*h.val+0) = v (some (h,0)) + v (some (h,1)) + v (some (h,2)) + v (some (h,3)) := by
  rw [split_cells v h _ _ (by decide) (by decide)]
  have a : 2*h.val - 1 ≤ 2*h.val := Nat.sub_le _ _
  simp [localSum, Fin.sum_univ_succ, stage, Rect.cell, a, add_assoc]

theorem cell2 (h : Fin m) :
    cells v 2 (2*h.val+0) = v (some (h,0)) + v (some (h,3)) := by
  rw [split_cells v h _ _ (by decide) (by decide)]
  have a : 2*h.val - 1 ≤ 2*h.val := Nat.sub_le _ _
  simp [localSum, Fin.sum_univ_succ, stage, Rect.cell, a]

theorem cell3 (h : Fin m) :
    cells v 0 (2*h.val+1) = v (some (h,2)) + v (some (h,4)) + (if h.val+1 < m then x v (h.val+1) else 0) := by
  rw [split_cells v h _ _ (by decide) (by decide)]
  simp [localSum, Fin.sum_univ_succ, stage, Rect.cell, add_assoc]

theorem cell4 (h : Fin m) :
    cells v 1 (2*h.val+1) = v (some (h,2)) + v (some (h,3)) + x v (h.val+1) := by
  rw [split_cells v h _ _ (by decide) (by decide)]
  simp [localSum, Fin.sum_univ_succ, stage, Rect.cell, add_assoc]

theorem cell5 (h : Fin m) :
    cells v 2 (2*h.val+1) = v (some (h,3)) + v (some (h,5)) + (if h.val+1 < m then x v (h.val+1) else 0) := by
  rw [split_cells v h _ _ (by decide) (by decide)]
  simp [localSum, Fin.sum_univ_succ, stage, Rect.cell, add_assoc]

def Vanishes := ∀ i j, i < 3 → j < 2*m → cells v i j = 0

theorem recurrence (hv : Vanishes v) (h : Fin m) :
    x v (h.val+1) = x v h.val * 2 ∧
    ∀ s, v (some (h,s)) = x v h.val *
      (if s.val < 2 ∨ (4 ≤ s.val ∧ h.val+1 = m) then 1 else -1) := by
  have e0 := (cell0 v h).symm.trans (hv _ _ (by decide) (by omega))
  have e1 := (cell1 v h).symm.trans (hv _ _ (by decide) (by omega))
  have e2 := (cell2 v h).symm.trans (hv _ _ (by decide) (by omega))
  have e3 := (cell3 v h).symm.trans (hv _ _ (by decide) (by omega))
  have e4 := (cell4 v h).symm.trans (hv _ _ (by decide) (by omega))
  have e5 := (cell5 v h).symm.trans (hv _ _ (by decide) (by omega))
  have hx : x v h.val = v (some (h,0)) := by simp [x]
  rw [hx]
  constructor
  · omega
  intro s
  match s with
  | 0 => simp
  | 1 | 2 | 3 | 4 | 5 =>
    by_cases e : h.val+1 < m
    · simp [e, show h.val+1 ≠ m by omega] at e3 e5 ⊢
      omega
    · simp [show h.val+1 = m by omega] at e3 e5 ⊢
      omega

theorem multiple (hv : Vanishes v) (k : Layer m) :
    v k = x v 0 * coeff k := by
  have hx (a : ℕ) (ha : a ≤ m) : x v a = x v 0 * 2^a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [(recurrence v hv ⟨a,by omega⟩).1, ih (by omega), pow_succ, mul_assoc]
  rcases k with _ | ⟨h,s⟩
  · simpa [x, coeff] using hx m le_rfl
  rw [(recurrence v hv h).2, hx _ h.isLt.le]
  simp only [coeff]
  split_ifs <;> simp

theorem coeff_vanishes : Vanishes (m := m) coeff := by
  intro i j hi hj
  let h : Fin m := ⟨j/2, by omega⟩
  have he : j = 2*h.val+0 ∨ j = 2*h.val+1 := by dsimp [h]; omega
  have nx : x (m := m) coeff (h.val+1) = 2^h.val * 2 := by
    unfold x
    split
    · simp [coeff, pow_succ]
    · have e : m = h.val+1 := by omega
      change (2 : ℤ)^m = _
      exact (congrArg (fun a : ℕ => (2 : ℤ)^a) e).trans (pow_succ _ _)
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases he with e | e <;> rw [e] <;> rcases hi' with rfl | rfl | rfl
  all_goals
    first | rw [cell0] | rw [cell1] | rw [cell2] | rw [cell3] | rw [cell4] | rw [cell5]
    by_cases a : h.val+1 < m
  all_goals
    try rw [nx]
    simp [coeff, show h.val+1 = m ↔ ¬ h.val+1 < m by omega, *]
  all_goals ring


theorem relation_iff : Vanishes v ↔ ∃ c : ℤ, ∀ k, v k = c * coeff k := by
  refine ⟨fun h => ⟨_, multiple v h⟩, ?_⟩
  rintro ⟨c,h⟩ i j hi hj
  unfold cells
  simp only [h, mul_assoc, ← Finset.mul_sum]
  exact (congrArg (c * ·) (coeff_vanishes (m := m) i j hi hj)).trans (mul_zero _)

theorem primitive (hm : 0 < m) (d : ℤ) (hd : ∀ k : Layer m, d ∣ coeff k) : d ∣ 1 := by
  simpa [coeff] using hd (some (⟨0,hm⟩,0))

def strip (a b t : ℕ) : ℤ := if a < t ∧ t ≤ b then 1 else 0

private theorem strip_diff (a b t : ℕ) (h : a < b) :
    strip a b (t+1) - strip a b t = delta a t - delta b t := by
  unfold strip delta
  split_ifs <;> omega

def padded (i j : ℕ) := ∑ k, v k *
  (strip (rect k).u (rect k).v i * strip (rect k).l (rect k).r j)

theorem padded_succ (i j : ℕ) : padded v (i+1) (j+1) = cells v i j := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [strip, Rect.cell]
  split_ifs <;> omega

theorem difference (hm : 0 < m) (i j : ℕ) :
    corners v i j = padded v (i+1) (j+1) - padded v i (j+1) -
      (padded v (i+1) j - padded v i j) := by
  unfold corners padded
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨hu,_,hl,_⟩ := bounds hm k
  unfold Rect.corner
  rw [← strip_diff _ _ _ hu, ← strip_diff _ _ _ hl]
  ring

theorem recover (hm : 0 < m) (w : Layer m → ℤ)
    (he : ∀ i j, i ≤ 3 → j ≤ 2*m → corners v i j = corners w i j) :
    cells v = cells w := by
  have aux (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 2*m) :
      padded v i j = padded w i j := by
    induction i generalizing j with
    | zero => simp [padded, strip]
    | succ i ih =>
      induction j with
      | zero => simp [padded, strip]
      | succ j jh =>
        have e := he i j (by omega) (by omega)
        rw [difference v hm, difference w hm, ih _ (by omega) hj,
          ih _ (by omega) (by omega), jh (by omega)] at e
        omega
  funext i j
  by_cases h : i < 3 ∧ j < 2*m
  · rw [← padded_succ, ← padded_succ]
    exact aux _ _ h.1 h.2
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨_,a,_,b⟩ := bounds hm k
  have hz : (rect k).cell i j = 0 := by unfold Rect.cell; split <;> omega
  rw [hz, mul_zero, mul_zero]

theorem corner_iff (hm : 0 < m) :
    (∀ i j, i ≤ 3 → j ≤ 2*m → corners v i j = 0) ↔ Vanishes v := by
  constructor
  · intro he i j _ _
    have e := recover v hm (fun _ => 0) (by
      intro a b ha hb
      simp [he a b ha hb, show corners (m := m) (fun _ => 0) a b = 0 by simp [corners]])
    rw [e]
    simp [cells]
  · intro hv i j _ _
    have z (a b : ℕ) : padded v a b = 0 := by
      cases a with
      | zero => simp [padded, strip]
      | succ a =>
        cases b with
        | zero => simp [padded, strip]
        | succ b =>
          rw [padded_succ]
          by_cases h : a < 3 ∧ b < 2*m
          · exact hv _ _ h.1 h.2
          apply Finset.sum_eq_zero
          intro k _
          obtain ⟨_,u,_,l⟩ := bounds hm k
          have hz : (rect k).cell a b = 0 := by unfold Rect.cell; split <;> omega
          rw [hz, mul_zero]
    simp [difference v hm, z]

end TemporalFiber.Rectangles
