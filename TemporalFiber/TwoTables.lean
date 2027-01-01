module
public import TemporalFiber.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace TemporalFiber.Rectangles

variable {m n : ℕ}
abbrev Table (m : ℕ) := Layer m → Fin 4 → Fin (2*m+1) → ℤ

def V (k : Layer m) (i : Fin 4) (j : Fin (2*m+1)) :=
  coeff k * (rect k).corner i j

def pos : Table m := fun k i j => max (V k i j) 0
def neg : Table m := fun k i j => max (-V k i j) 0

def Nonneg (A : Table m) := ∀ k i j, 0 ≤ A k i j

def Same (A B : Table m) : Prop :=
  (∀ k i, ∑ j, A k i j = ∑ j, B k i j) ∧
  (∀ k j, ∑ i, A k i j = ∑ i, B k i j) ∧
  (∀ i j, ∑ k, A k i j = ∑ k, B k i j)

theorem sub_parts (k : Layer m) (i j) : pos k i j - neg k i j = V k i j := by
  unfold pos neg
  omega

private theorem pairSum (a b : Fin n) (hab : a ≠ b) (f : Fin n → ℤ)
    (h : ∀ t, t ≠ a → t ≠ b → f t = 0) :
    ∑ t, f t = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset (Fin n)))]
  · simp [hab]
  · intro t _ ht
    simp at ht
    exact h t ht.1 ht.2

private theorem axis (a b : ℕ) (ha : a < b) (hb : b < n) (c : ℤ) :
    (∑ t : Fin n, c * (delta a t - delta b t)) = 0 ∧
    (∑ t : Fin n, max (c * (delta a t - delta b t)) 0) = (c.natAbs : ℤ) := by
  constructor
  all_goals
    rw [pairSum (⟨a,by omega⟩ : Fin n) ⟨b,hb⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    · simp only [delta, ite_true, ha.ne, ha.ne.symm, ite_false]; omega
    · intro t x y
      simp [delta, show t.val ≠ a from fun e => x (Fin.ext e),
        show t.val ≠ b from fun e => y (Fin.ext e)]

theorem same_parts (hm : 0 < m) : Same (m := m) pos neg := by
  unfold Same
  refine ⟨?_,?_,?_⟩
  all_goals
    intro a b
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [sub_parts]
  · obtain ⟨_,_,hl,hr⟩ := bounds hm a
    simp only [V, Rect.corner, ← mul_assoc]
    exact (axis _ _ hl (Nat.lt_succ_of_le hr) _).1
  · obtain ⟨hu,hv,_,_⟩ := bounds hm a
    simp only [V, Rect.corner]
    convert (axis _ _ hu (Nat.lt_succ_of_le hv)
      (coeff a * (delta (rect a).l b - delta (rect a).r b))).1 using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · exact (corner_iff coeff hm).mpr coeff_vanishes a b (by omega) (by omega)

private theorem factor (a b : Fin n) (hab : a ≠ b) (f : Fin n → ℤ)
    (hs : ∑ t, f t = 0) (h : ∀ t, t ≠ a → t ≠ b → f t = 0) (t : Fin n) :
    f t = f a * (delta a t - delta b t) := by
  rw [pairSum a b hab f h] at hs
  unfold delta
  simp only [Fin.val_inj]
  by_cases x : t = a
  · simp [x, hab]
  by_cases y : t = b
  · simp [y, Ne.symm hab]
    omega
  simp [h t x y,x,y]

private theorem forced {f g : Fin n → ℤ} (hn : ∀ t, 0 ≤ f t)
    (hs : ∑ t, f t = ∑ t, g t) (hg : ∀ t, g t = 0) (t : Fin n) :
    f t - g t = 0 := by
  simp only [hg, Finset.sum_const_zero] at hs
  rw [hg, sub_zero]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hs t (Finset.mem_univ _)

variable {A : Table m}

theorem layer_factor (hm : 0 < m) (hn : Nonneg A) (hs : Same A neg) (k : Layer m) :
    ∃ c : ℤ, ∀ i j, A k i j - neg k i j = c * (rect k).corner i j := by
  obtain ⟨hu,hv,hl,hr⟩ := bounds hm k
  let u : Fin 4 := ⟨(rect k).u, by omega⟩
  let v : Fin 4 := ⟨(rect k).v, by omega⟩
  let l : Fin (2*m+1) := ⟨(rect k).l, by omega⟩
  let r : Fin (2*m+1) := ⟨(rect k).r, by omega⟩
  let f := fun i j => A k i j - neg k i j
  have row (i j) : f i j = f i l * (delta l j - delta r j) := by
    apply factor l r (fun e => hl.ne (congrArg Fin.val e)) (f i) _ _ j
    · simp [f, Finset.sum_sub_distrib, hs.1 k i]
    · intro t x y
      apply forced (fun a => hn k a t) (hs.2.1 k t) _ i
      intro a
      simp [neg, V, Rect.corner, delta, show t.val ≠ (rect k).l from fun e => x (Fin.ext e),
        show t.val ≠ (rect k).r from fun e => y (Fin.ext e)]
  have col (i) : f i l = f u l * (delta u i - delta v i) := by
    apply factor u v (fun e => hu.ne (congrArg Fin.val e)) (fun a => f a l) _ _ i
    · simp [f, Finset.sum_sub_distrib, hs.2.1 k l]
    · intro t x y
      apply forced (hn k t) (hs.1 k t) _ l
      intro a
      simp [neg, V, Rect.corner, delta, show t.val ≠ (rect k).u from fun e => x (Fin.ext e),
        show t.val ≠ (rect k).v from fun e => y (Fin.ext e)]
  refine ⟨f u l, fun i j => ?_⟩
  change f i j = _
  rw [row, col, mul_assoc]
  rfl

theorem parameter (hm : 0 < m) (hn : Nonneg A) (hs : Same A neg) :
    ∃ c : ℤ, ∀ k i j, A k i j - neg k i j = c * V k i j := by
  choose f hf using layer_factor hm hn hs
  have hz : Vanishes f := by
    apply (corner_iff f hm).mp
    intro i j hi hj
    let a : Fin 4 := ⟨i,by omega⟩
    let b : Fin (2*m+1) := ⟨j,by omega⟩
    change ∑ k, f k * (rect k).corner a b = 0
    simp only [← hf, Finset.sum_sub_distrib, hs.2.2 a b, sub_self]
  refine ⟨x f 0, fun k i j => ?_⟩
  rw [hf, multiple f hz k, mul_assoc]
  rfl

theorem two_tables (hm : 0 < m) (hn : Nonneg A) (hs : Same A neg) :
    A = neg ∨ A = pos := by
  obtain ⟨c,h⟩ := parameter hm hn hs
  let k : Layer m := some (⟨0,hm⟩,0)
  let j : Fin (2*m+1) := ⟨1,by omega⟩
  have a := h k 0 0
  have b := h k 0 j
  have na := hn k 0 0
  have nb := hn k 0 j
  have v0 : V k 0 0 = 1 := by rfl
  have v1 : V k 0 j = -1 := by rfl
  unfold neg at a b
  rw [v0] at a
  rw [v1] at b
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · left
    funext k i j
    simpa using sub_eq_zero.mp (by simpa using h k i j : A k i j - neg k i j = 0)
  · right
    funext k i j
    have e := h k i j
    rw [one_mul, ← sub_parts] at e
    omega

def mass (B : Table m) := ∑ k, ∑ i, ∑ j, B k i j

theorem mass_pos (hm : 0 < m) : mass (m := m) pos = 14 * 2^m - 12 := by
  have layer (k : Layer m) : (∑ i, ∑ j, pos k i j) = 2 * (coeff k).natAbs := by
    obtain ⟨hu,hv,hl,hr⟩ := bounds hm k
    have row (i : Fin 4) : (∑ j, pos k i j) =
        ((coeff k * (delta (rect k).u i - delta (rect k).v i)).natAbs : ℤ) := by
      simp only [pos, V, Rect.corner, ← mul_assoc]
      exact (axis _ _ hl (Nat.lt_succ_of_le hr) _).2
    rw [pairSum (⟨(rect k).u,by omega⟩ : Fin 4) ⟨(rect k).v,by omega⟩
      (fun e => hu.ne (congrArg Fin.val e))]
    · simp [row, delta, hu.ne, hu.ne.symm, two_mul]
    · intro i x y
      simp [row, delta, show i.val ≠ (rect k).u from fun e => x (Fin.ext e),
        show i.val ≠ (rect k).v from fun e => y (Fin.ext e)]
  unfold mass
  simp only [layer, ← Finset.mul_sum, ← Nat.cast_sum, sum_abs]
  have hp : 0 < (2 : ℕ)^m := Nat.two_pow_pos _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_one]
  norm_num; ring

theorem mass_neg (hm : 0 < m) : mass (m := m) neg = 14 * 2^m - 12 := by
  rw [← mass_pos hm]
  simp only [mass, (same_parts hm).1]

theorem parts_disjoint (k : Layer m) (i j) : pos k i j = 0 ∨ neg k i j = 0 := by
  unfold pos neg
  omega

theorem parts_ne (hm : 0 < m) : (neg : Table m) ≠ pos := by
  intro e
  have h := sub_parts (m := m) (some (⟨0,hm⟩,0)) 0 0
  rw [e, sub_self] at h
  exact zero_ne_one (show (0 : ℤ) = 1 from h)

theorem fiber_iff (hm : 0 < m) :
    Nonneg A ∧ Same A neg ↔ A = neg ∨ A = pos := by
  constructor
  · exact fun h => two_tables hm h.1 h.2
  · rintro (rfl | rfl)
    · exact ⟨fun _ _ _ => le_max_right _ _, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
    · exact ⟨fun _ _ _ => le_max_right _ _, same_parts hm⟩

end TemporalFiber.Rectangles
