module
public import TemporalFiber.TwoTables
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
namespace TemporalFiber.Rectangles.Encoding
open Finset
variable {m : ℕ} {α : Type*} [Fintype α]

abbrev Triple (m : ℕ) := Layer m × Fin 4 × Fin (2*m+1)
def A (x : Triple m) := 20*x.2.2.val + x.2.1.val
def B (x : Triple m) := 4*index x.1 + 3 - x.2.1.val
def J (x : Triple m) : ℤ := x.2.2.val
def K (x : Triple m) : ℤ := index x.1
def S (x : Triple m) := 5*J x + K x
def D (x : Triple m) := 3*J x - K x
def energy (x : Triple m) := (2*D x-1)^2

theorem index_inj : Function.Injective (index (m := m)) := by
  rintro (_|⟨h,s⟩) (_|⟨i,t⟩) <;> simp [index, Fin.ext_iff] <;> omega

theorem injective : Function.Injective (fun x : Triple m => (A x, B x)) := by
  rintro ⟨k,i,j⟩ ⟨l,u,v⟩
  simp only [A,B,Prod.mk.injEq]
  intro h
  exact ⟨index_inj (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

theorem decode (x y z : Triple m) (h : A x + B y = A z + B z) :
    x.2.1 = y.2.1 ∧ 5*J x + K y = S z := by
  unfold A B at h
  unfold S J K
  constructor
  · apply Fin.ext; omega
  · omega

theorem band (x : Triple m) (h : neg x.1 x.2.1 x.2.2 ≠ 0) :
    -3 ≤ D x ∧ D x ≤ 4 := by
  rcases x with ⟨k,i,j⟩
  have hj : j.val = (rect k).l ∨ j.val = (rect k).r := by
    by_contra! e
    simp [neg,V,Rect.corner,delta,e.1,e.2] at h
  rcases k with _ | ⟨t,s⟩
  · simp [D,J,K,index,rect] at hj ⊢; omega
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [D,J,K,index,rect,stage] at hj ⊢; omega

theorem strict (x y : Triple m) (hb : -3 ≤ D x ∧ D x ≤ 4)
    (hs : S x = S y) (hne : (x.1,x.2.2) ≠ (y.1,y.2.2)) :
    energy x < energy y := by
  have e : J x ≠ J y := by
    intro he
    have hk : K x = K y := by unfold S at hs; omega
    unfold K at hk
    unfold J at he
    exact hne (Prod.ext (index_inj (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have far : D y ≤ -4 ∨ 5 ≤ D y := by
    unfold D at *
    unfold S at hs
    omega
  unfold energy
  rcases far with h|h <;> nlinarith [hb.1,hb.2]

theorem identity (x : Triple m) :
    5 * energy x = (480*J x^2 - 60*J x) + (32*K x^2 + 20*K x) - 12*S x^2 + 5 := by
  unfold energy D S
  ring

theorem recover (x y : α → Triple m) (p q r : Equiv.Perm α)
    (hb : ∀ i, -3 ≤ D (x i) ∧ D (x i) ≤ 4)
    (hj : ∀ i, J (y i) = J (x (p i))) (hk : ∀ i, K (y i) = K (x (q i)))
    (hs : ∀ i, S (y i) = S (x (r i))) (i : α) :
    ((x (r i)).1,(x (r i)).2.2) = ((y i).1,(y i).2.2) := by
  have eq : (∑ t, 5 * energy (x (r t))) = ∑ t, 5 * energy (y t) := by
    simp only [identity,hj,hk,hs,sum_add_distrib,sum_sub_distrib]
    rw [Equiv.sum_comp r (fun t => 480*J (x t)^2), Equiv.sum_comp p (fun t => 480*J (x t)^2),
      Equiv.sum_comp r (fun t => 60*J (x t)), Equiv.sum_comp p (fun t => 60*J (x t)),
      Equiv.sum_comp r (fun t => 32*K (x t)^2), Equiv.sum_comp q (fun t => 32*K (x t)^2),
      Equiv.sum_comp r (fun t => 20*K (x t)), Equiv.sum_comp q (fun t => 20*K (x t))]
  by_contra h
  apply (ne_of_lt _ ) eq
  apply sum_lt_sum
  · intro t _
    by_cases e : ((x (r t)).1,(x (r t)).2.2) = ((y t).1,(y t).2.2)
    · obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      simp [energy,D,J,K,e₁,e₂]
    · have := strict _ _ (hb (r t)) (hs t).symm e
      omega
  · exact ⟨i,mem_univ _,by have := strict _ _ (hb (r i)) (hs i).symm h; omega⟩

def freq (x : α → Triple m) : Table m := fun k i j =>
  ∑ t, if x t = (k,i,j) then (1 : ℤ) else 0

theorem freq_nonneg (x : α → Triple m) : Nonneg (freq x) := by
  intro k i j
  exact sum_nonneg fun t _ => by split <;> decide

theorem supported (x : α → Triple m) (hx : freq x = neg) (t : α) :
    -3 ≤ D (x t) ∧ D (x t) ≤ 4 := by
  apply band
  rw [← hx]
  apply ne_of_gt
  unfold freq
  apply sum_pos'
  · intro i _; split <;> decide
  · exact ⟨t,mem_univ _, by simp⟩

theorem margins (x y : α → Triple m) (p q r : Equiv.Perm α)
    (hi : ∀ t, (y t).2.1 = (x (p t)).2.1)
    (hj : ∀ t, (y t).2.2 = (x (p t)).2.2)
    (hu : ∀ t, (y t).2.1 = (x (q t)).2.1)
    (hk : ∀ t, (y t).1 = (x (q t)).1)
    (hr : ∀ t, ((x (r t)).1,(x (r t)).2.2) = ((y t).1,(y t).2.2)) :
    Same (freq y) (freq x) := by
  have e₁ t := (Prod.mk.inj (hr t)).1.symm
  have e₂ t := (Prod.mk.inj (hr t)).2.symm
  refine ⟨?_,?_,?_⟩
  · intro k i
    unfold freq
    rw [sum_comm, sum_comm (f := fun j t => if x t = (k,i,j) then (1 : ℤ) else 0)]
    rw [← Equiv.sum_comp q (fun t => ∑ j, if x t = (k,i,j) then (1 : ℤ) else 0)]
    simp [Prod.ext_iff, ite_and, hk, hu]
  · intro k j
    unfold freq
    rw [sum_comm, sum_comm (f := fun i t => if x t = (k,i,j) then (1 : ℤ) else 0)]
    rw [← Equiv.sum_comp r (fun t => ∑ i, if x t = (k,i,j) then (1 : ℤ) else 0)]
    simp [Prod.ext_iff, ite_and, e₁, e₂]
  · intro i j
    unfold freq
    rw [sum_comm, sum_comm (f := fun k t => if x t = (k,i,j) then (1 : ℤ) else 0)]
    rw [← Equiv.sum_comp p (fun t => ∑ k, if x t = (k,i,j) then (1 : ℤ) else 0)]
    simp [Prod.ext_iff, ite_and, hi, hj]

theorem encoding (hm : 0 < m) (x : α → Triple m) (hx : freq x = neg)
    (a b : α → ℕ) (p q r : Equiv.Perm α)
    (ha : ∀ t, a t = A (x (p t))) (hb : ∀ t, b t = B (x (q t)))
    (hs : ∀ t, a t + b t = A (x (r t)) + B (x (r t))) :
    ∃ y : α → Triple m, (∀ t, a t = A (y t) ∧ b t = B (y t)) ∧
      (freq y = neg ∨ freq y = pos) := by
  have dec t := decode (x (p t)) (x (q t)) (x (r t)) (by rw [← ha, ← hb, hs])
  let y : α → Triple m := fun t => ((x (q t)).1, (x (p t)).2)
  have hu (t) : (y t).2.1 = (x (q t)).2.1 := (dec t).1
  have hr := recover x y p q r (supported x hx) (fun _ => rfl) (fun _ => rfl)
    (fun t => (dec t).2)
  refine ⟨y, fun t => ⟨ha t, ?_⟩, two_tables hm (freq_nonneg y) ?_⟩
  · rw [hb]; unfold B; rw [hu]
  · rw [← hx]
    exact margins x y p q r (fun _ => rfl) (fun _ => rfl) hu (fun _ => rfl) hr

/-- A finite grid table is represented by one label per occurrence. -/
def EqualCounts (a b : α → ℕ) :=
  ∀ v, Fintype.card {t // a t = v} = Fintype.card {t // b t = v}

theorem perm_of_counts (a b : α → ℕ) (h : EqualCounts a b) :
    ∃ p : Equiv.Perm α, ∀ t, a t = b (p t) := by
  let e := fun v => Fintype.equivOfCardEq (h v)
  exact ⟨Equiv.ofFiberEquiv e, fun t => (Equiv.ofFiberEquiv_map e t).symm⟩

theorem only_two (hm : 0 < m) (x : α → Triple m) (hx : freq x = neg)
    (a b : α → ℕ) (ha : EqualCounts a (fun t => A (x t)))
    (hb : EqualCounts b (fun t => B (x t)))
    (hs : EqualCounts (fun t => a t + b t) (fun t => A (x t) + B (x t))) :
    ∃ y : α → Triple m, (∀ t, a t = A (y t) ∧ b t = B (y t)) ∧
      (freq y = neg ∨ freq y = pos) := by
  obtain ⟨p,hp⟩ := perm_of_counts _ _ ha
  obtain ⟨q,hq⟩ := perm_of_counts _ _ hb
  obtain ⟨r,hr⟩ := perm_of_counts _ _ hs
  exact encoding hm x hx a b p q r hp hq hr

/-- Test any offset projection against the table. -/
def test (U : Table m) (f : Triple m → ℤ) :=
  ∑ k, ∑ i, ∑ j, U k i j * f (k,i,j)

theorem test_freq (x : α → Triple m) (f : Triple m → ℤ) :
    test (freq x) f = ∑ t, f (x t) := by
  have h : test (freq x) f = ∑ z : Triple m, freq x z.1 z.2.1 z.2.2 * f z := by
    simp only [test, Fintype.sum_prod_type]
  rw [h]
  simp only [freq, sum_mul, Prod.mk.eta]
  rw [sum_comm]
  simp

theorem projections (hm : 0 < m) (f : ℕ → ℤ) :
    test (m := m) pos (fun t => f (A t)) = test (m := m) neg (fun t => f (A t)) ∧
    test (m := m) pos (fun t => f (B t)) = test (m := m) neg (fun t => f (B t)) ∧
    test (m := m) pos (fun t => f (A t + B t)) = test (m := m) neg (fun t => f (A t + B t)) := by
  obtain ⟨h₁,h₂,h₃⟩ := same_parts hm
  have add (x : Triple m) : A x + B x = 20*x.2.2.val + 4*index x.1 + 3 := by
    unfold A B; omega
  unfold test
  refine ⟨?_,?_,?_⟩
  · conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp only [A, ← sum_mul, h₃]
  · simp only [B, ← sum_mul, h₁]
  · apply sum_congr rfl
    intro k _
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp only [add, ← sum_mul, h₂]

end TemporalFiber.Rectangles.Encoding
