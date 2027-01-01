module
public import TemporalFiber.Core
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TemporalFiber.TriangleNumbers

variable {a b c u v w : ℕ}

def Balanced (f : Fin a → Fin u) (g : Fin b → Fin u) :=
  ∀ t, (Finset.univ.filter fun i => f i = t).card =
    (Finset.univ.filter fun i => g i = t).card

theorem weighted {f : Fin a → Fin u} {g : Fin b → Fin u}
    (h : Balanced f g) (p : Fin u → ℕ) : ∑ i, p (f i) = ∑ i, p (g i) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) p,
    ← Finset.sum_fiberwise_of_maps_to' (g := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) p]
  unfold Balanced at h
  simp only [Finset.sum_const, h]

theorem equal_count {f : Fin a → Fin u} {g : Fin b → Fin u}
    (h : Balanced f g) : a = b := by simpa using weighted h (fun _ => 1)

structure Graph (u v w a b c : ℕ) where
  X : Fin a → Fin u × Fin w
  Y : Fin b → Fin v × Fin w
  Z : Fin c → Fin u × Fin v
  sx : Function.Injective X
  sy : Function.Injective Y
  sz : Function.Injective Z

namespace Graph
variable (G : Graph u v w a b c)

def balance := Balanced (fun i => (G.X i).1) (fun i => (G.Z i).1) ∧
  Balanced (fun i => (G.Y i).1) (fun i => (G.Z i).2) ∧
  Balanced (fun i => (G.X i).2) (fun i => (G.Y i).2)

theorem lengths (h : G.balance) : a = b ∧ a = c :=
  ⟨equal_count h.2.2, equal_count h.1⟩

def triangle (i : Fin a) (j : Fin b) (k : Fin c) :=
  (G.X i).1 = (G.Z k).1 ∧ (G.Y j).1 = (G.Z k).2 ∧ (G.X i).2 = (G.Y j).2

/-- Each unordered partition has exactly one triple indexed by each UW edge. -/
abbrev Partition := {p : (Fin a ≃ Fin b) × (Fin a ≃ Fin c) //
  ∀ i, G.triangle i (p.1 i) (p.2 i)}

def base (u v w : ℕ) := 2 * max u (max v w)
def target (q : ℕ) := 19*q^6

def digit {s : ℕ} (i : Fin s) := i.val+1

def Xnum (q : ℕ) (i : Fin a) :=
  2*q^6 + digit (G.X i).1*q - digit (G.X i).2
def Ynum (q : ℕ) (j : Fin b) :=
  7*q^6 + digit (G.Y j).1*q^2 + digit (G.Y j).2
def Znum (q : ℕ) (k : Fin c) :=
  10*q^6 - (digit (G.Z k).2*q^2 + digit (G.Z k).1*q)

variable {q : ℕ}
structure Radix (u v w q : ℕ) : Prop where
  big : 2 ≤ q
  du : u < q
  dv : v < q
  dw : w < q

theorem radix (ha : 0 < a) (G : Graph u v w a b c) : Radix u v w (base u v w) := by
  have := (G.X ⟨0,ha⟩).1.isLt
  unfold base
  constructor <;> omega

private theorem pack {x y : ℕ} (hx : x < q) (hy : y < q) :
    x*q^2 + y*q < q^6 := by
  have h1 := Nat.mul_le_mul_right q hy
  have h2 := Nat.mul_le_mul_right (q^2) hx
  rw [Nat.succ_mul] at h1 h2
  have h3 : q*q^2 ≤ q^6 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [sq] at *
  omega

private theorem digits {x y z t : ℕ} (hy : y < q) (ht : t < q)
    (e : x*q+y = z*q+t) : x = z ∧ y = t := by
  have h : x = z := by
    rcases lt_trichotomy x z with h | h | h
    · have := Nat.mul_le_mul_right q h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right q h
      rw [Nat.succ_mul] at this
      omega
  subst z
  exact ⟨rfl,by omega⟩

private theorem small {s : ℕ} (h : s < q) (i : Fin s) : digit i < q := by
  unfold digit; omega

private theorem high (_h : 2 ≤ q) : q ≤ q^6 := by
  exact Nat.le_self_pow (by decide) _

theorem bands (h : Radix u v w q) (i : Fin a) (j : Fin b) (k : Fin c) :
    0 < G.Xnum q i ∧ G.Xnum q i < 3*q^6 ∧
    7*q^6 ≤ G.Ynum q j ∧ G.Ynum q j < 8*q^6 ∧
    9*q^6 < G.Znum q k ∧ G.Znum q k ≤ 10*q^6 := by
  have hx := pack (show 0 < q by have := h.big; omega) (small h.du (G.X i).1)
  have hy := pack (small h.dv (G.Y j).1) (show 1 < q from h.big)
  have hz := pack (small h.dv (G.Z k).2) (small h.du (G.Z k).1)
  have := small h.dw (G.X i).2
  have := small h.dw (G.Y j).2
  have := high h.big
  simp only [zero_mul, one_mul] at hx hy
  unfold Xnum Ynum Znum
  omega

theorem triangle_iff (h : Radix u v w q) (i : Fin a) (j : Fin b) (k : Fin c) :
    G.Xnum q i + G.Ynum q j + G.Znum q k = target q ↔ G.triangle i j k := by
  have hx := small h.dw (G.X i).2
  have hy := small h.dw (G.Y j).2
  have hz := pack (small h.dv (G.Z k).2) (small h.du (G.Z k).1)
  have := high h.big
  unfold Xnum Ynum Znum target triangle
  constructor
  · intro e
    have eq : (digit (G.Y j).1*q + digit (G.X i).1)*q + digit (G.Y j).2 =
        (digit (G.Z k).2*q + digit (G.Z k).1)*q + digit (G.X i).2 := by
      simp only [add_mul, mul_assoc, ← sq]
      omega
    obtain ⟨d,w'⟩ := digits hy hx eq
    obtain ⟨v',u'⟩ := digits (small h.du _) (small h.du _) d
    unfold digit at u' v' w'
    exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨e,f,g⟩
    rw [e,f,g]
    omega

theorem injX (h : Radix u v w q) : Function.Injective (G.Xnum q) := by
  intro i j e
  have hi := small h.dw (G.X i).2
  have hj := small h.dw (G.X j).2
  have := high h.big
  unfold Xnum at e
  obtain ⟨x,y⟩ := digits (x := digit (G.X i).1) (z := digit (G.X j).1) hj hi (by omega)
  unfold digit at x y
  exact G.sx (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem injY (h : Radix u v w q) : Function.Injective (G.Ynum q) := by
  intro i j e
  unfold Ynum at e
  have hi := small h.dw (G.Y i).2
  have hj := small h.dw (G.Y j).2
  have hq : q ≤ q^2 := Nat.le_self_pow (by decide) _
  obtain ⟨x,y⟩ := digits (x := digit (G.Y i).1) (z := digit (G.Y j).1)
    (hi.trans_le hq) (hj.trans_le hq) (by omega)
  unfold digit at x y
  exact G.sy (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem injZ (h : Radix u v w q) : Function.Injective (G.Znum q) := by
  intro i j e
  have bound (k : Fin c) := pack (small h.dv (G.Z k).2) (small h.du (G.Z k).1)
  have := bound i
  have := bound j
  unfold Znum at e
  have eq : (digit (G.Z i).2*q + digit (G.Z i).1)*q =
      (digit (G.Z j).2*q + digit (G.Z j).1)*q := by
    simp only [add_mul, mul_assoc, ← sq]
    omega
  obtain ⟨x,y⟩ := digits (small h.du _) (small h.du _)
    (Nat.eq_of_mul_eq_mul_right (show 0 < q by have := h.big; omega) eq)
  unfold digit at x y
  exact G.sz (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))


theorem total (h : Radix u v w q) (hb : G.balance) :
    (∑ i, G.Xnum q i) + (∑ j, G.Ynum q j) + (∑ k, G.Znum q k) = a * target q := by
  have ex (i : Fin a) : G.Xnum q i + digit (G.X i).2 =
      2*q^6 + digit (G.X i).1*q := by
    have := high h.big
    have := small h.dw (G.X i).2
    unfold Xnum
    omega
  have ez (k : Fin c) : G.Znum q k + (digit (G.Z k).2*q^2 + digit (G.Z k).1*q) =
      10*q^6 := by
    have := pack (small h.dv (G.Z k).2) (small h.du (G.Z k).1)
    unfold Znum
    omega
  have hx := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => ex i)
  have hz := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => ez i)
  have hu := weighted hb.1 (fun i => digit i*q)
  have hv := weighted hb.2.1 (fun j => digit j*q^2)
  have hw := weighted hb.2.2 digit
  obtain ⟨ab,ac⟩ := G.lengths hb
  unfold Ynum target
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at hx hz ⊢
  rw [show b*(7*q^6) = 7*(a*q^6) by rw [ab];ring]
  rw [show c*(10*q^6) = 10*(a*q^6) by rw [ac];ring] at hz
  rw [show a*(2*q^6) = 2*(a*q^6) by ring] at hx
  rw [show a*(19*q^6) = 19*(a*q^6) by ring]
  omega

abbrev Matching (q : ℕ) := {p : (Fin a ≃ Fin b) × (Fin a ≃ Fin c) //
  ∀ i, G.Xnum q i + G.Ynum q (p.1 i) + G.Znum q (p.2 i) = target q}

def reduction (h : Radix u v w q) : G.Partition ≃ G.Matching q where
  toFun s := ⟨s.val, fun i => (G.triangle_iff h _ _ _).mpr (s.property i)⟩
  invFun s := ⟨s.val, fun i => (G.triangle_iff h _ _ _).mp (s.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem balanced_of_partition (s : G.Partition) : G.balance := by
  have aux {d e t : ℕ} (f : Fin d → Fin t) (g : Fin e → Fin t)
      (p : Fin d ≃ Fin e) (he : ∀ i, f i = g (p i)) : Balanced f g := by
    intro j
    simp only [Finset.card_filter, he]
    exact Equiv.sum_comp p (fun i => if g i = j then 1 else 0)
  refine ⟨aux _ _ s.val.2 (fun i => (s.property i).1),
    aux _ _ (s.val.1.symm.trans s.val.2) ?_, aux _ _ s.val.1 (fun i => (s.property i).2.2)⟩
  intro i
  simpa using (s.property (s.val.1.symm i)).2.1

def covered := Function.Surjective (fun i => (G.X i).1) ∧
  Function.Surjective (fun i => (G.Y i).1) ∧ Function.Surjective (fun i => (G.X i).2)

theorem base_bound (hb : G.balance) (hc : G.covered) : base u v w ≤ 2*a := by
  have hu := Fintype.card_le_of_surjective _ hc.1
  have hv := Fintype.card_le_of_surjective _ hc.2.1
  have hw := Fintype.card_le_of_surjective _ hc.2.2
  simp only [Fintype.card_fin] at hu hv hw
  have := (G.lengths hb).1
  unfold base
  omega

theorem size_bound (hb : G.balance) (hc : G.covered) {z : ℕ}
    (hz : z ≤ target (base u v w)) :
    z ≤ 19*(2*a)^6 ∧ z.size ≤ 19*(2*a)^6 := by
  have h := hz.trans (Nat.mul_le_mul_left 19 (Nat.pow_le_pow_left (G.base_bound hb hc) 6))
  exact ⟨h,Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)⟩


theorem ordered (h : Radix u v w q) (i : Fin a) (j : Fin b) (k : Fin c) :
    0 < G.Xnum q i ∧ G.Xnum q i < G.Ynum q j ∧ G.Ynum q j < G.Znum q k ∧
    G.Znum q k < target q := by
  obtain ⟨_,_,_,_,_,_⟩ := G.bands h i j k
  unfold target
  omega

theorem empty_unique (H : Graph u v w 0 0 0) :
    ∃! _s : H.Partition, True := by
  refine ⟨⟨(Equiv.refl _,Equiv.refl _),fun i => Fin.elim0 i⟩,trivial,?_⟩
  intro s _
  apply Subtype.ext
  apply Prod.ext <;> apply Equiv.ext <;> intro i <;> exact Fin.elim0 i

end Graph
end TemporalFiber.TriangleNumbers
