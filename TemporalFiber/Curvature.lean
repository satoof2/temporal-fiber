module
public import TemporalFiber.Witness

@[expose] public section
namespace TemporalFiber.Curvature
open Rectangles Rectangles.Encoding Finset
variable {m Δ : ℕ} {I : Type*} [Fintype I]

def cut (m : ℕ) := 24*m+4
def low (x : Triple m) := B x + 1
def high (x : Triple m) := 2 * cut m + A x

theorem range_bounds (x : Triple m) :
    0 < low x ∧ low x ≤ cut m ∧ 2 * cut m ≤ high x ∧ high x ≤ 88*m+11 := by
  have hk : index x.1 ≤ 6*m := by
    rcases x with ⟨_|⟨i,j⟩,u,v⟩ <;> simp [index]; omega
  unfold low high B A cut
  omega

/-- Incidence equality tested against arbitrary weights counts a loop twice. -/
def Inc (u v : I → ℕ) (x : I → Triple m) :=
  ∀ f : ℕ → ℕ, ∑ i, (f (u i) + f (v i)) =
    ∑ i, (f (low (x i)) + f (high (x i)))

theorem separate (u v : I → ℕ) (x : I → Triple m) (ho : ∀ i, u i ≤ v i)
    (hi : Inc u v x)
    (hs : EqualCounts (fun i => u i + v i) (fun i => low (x i) + high (x i))) :
    ∀ i, u i ≤ cut m ∧ cut m < v i := by
  obtain ⟨p,hp⟩ := perm_of_counts _ _ hs
  have hv (i : I) : cut m < v i := by
    have he : u i + v i = low (x (p i)) + high (x (p i)) := hp i
    have := range_bounds (x (p i))
    specialize ho i
    omega
  have h := hi (fun d => if d ≤ cut m then 1 else 0)
  have hl (i : I) := (range_bounds (x i)).2.1
  have hh (i : I) : cut m < high (x i) := by
    have := range_bounds (x i)
    unfold cut at *
    omega
  simp only [ite_eq_right (not_le.mpr (hv _)), ite_eq_left (hl _), ite_eq_right (not_le.mpr (hh _)),
    add_zero] at h
  intro i
  refine ⟨?_, hv i⟩
  by_contra hn
  have hlt : (∑ j, if u j ≤ cut m then 1 else 0) < ∑ _j : I, (1 : ℕ) := by
    apply sum_lt_sum
    · intro j _
      split <;> omega
    · exact ⟨i, mem_univ _, by simp [hn]⟩
  exact hlt.ne h

theorem recover (hm : 0 < m) (x : I → Triple m) (hx : freq x = neg)
    (u v : I → ℕ) (ho : ∀ i, u i ≤ v i) (hu : ∀ i, 0 < u i)
    (hi : Inc u v x)
    (hs : EqualCounts (fun i => u i + v i) (fun i => low (x i) + high (x i))) :
    ∃ y : I → Triple m, (∀ i, u i = low (y i) ∧ v i = high (y i)) ∧
      (freq y = neg ∨ freq y = pos) := by
  have sep := separate u v x ho hi hs
  have hl (i : I) := (range_bounds (x i)).2.1
  have hh (i : I) : cut m < high (x i) := by
    have := range_bounds (x i)
    unfold cut at *
    omega
  have leftTest (f : ℕ → ℕ) : ∑ i, f (u i) = ∑ i, f (low (x i)) := by
    simpa only [ite_eq_left (sep _).1, ite_eq_right (not_le.mpr (sep _).2), ite_eq_left (hl _),
      ite_eq_right (not_le.mpr (hh _)), add_zero] using hi (fun d => if d ≤ cut m then f d else 0)
  have rightTest (f : ℕ → ℕ) : ∑ i, f (v i) = ∑ i, f (high (x i)) := by
    have h := hi f
    rw [sum_add_distrib, sum_add_distrib, leftTest f] at h
    exact Nat.add_left_cancel h
  have ha : EqualCounts (fun i => v i - 2*cut m) (fun i => A (x i)) := by
    apply Witness.counts
    intro z
    simpa [Witness.hist, high] using rightTest (fun d => if d - 2*cut m = z then 1 else 0)
  have hb : EqualCounts (fun i => u i - 1) (fun i => B (x i)) := by
    apply Witness.counts
    intro z
    simpa [Witness.hist, low] using leftTest (fun d => if d - 1 = z then 1 else 0)
  have hv (i : I) : 2*cut m ≤ v i := by
    have h := rightTest (fun d => if 2*cut m ≤ d then 0 else 1)
    have hr (j : I) := (range_bounds (x j)).2.2.1
    simp only [ite_eq_left (hr _), sum_const_zero] at h
    by_contra hn
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp h i (mem_univ _)
    simp [hn] at he
  obtain ⟨p,hp⟩ := perm_of_counts _ _ hs
  have hab : EqualCounts (fun i => v i - 2*cut m + (u i - 1))
      (fun i => A (x i) + B (x i)) := by
    apply Witness.counts
    intro z
    unfold Witness.hist
    apply Fintype.sum_equiv p
    intro i
    have h : u i + v i = low (x (p i)) + high (x (p i)) := hp i
    unfold low high at h
    have he : v i - 2*cut m + (u i - 1) = A (x (p i)) + B (x (p i)) := by
      have := hv i
      specialize hu i
      omega
    simp only [he]
  obtain ⟨y,hy,hy'⟩ := only_two hm x hx _ _ ha hb hab
  refine ⟨y, fun i => ?_, hy'⟩
  have h := hy i
  have := hv i
  specialize hu i
  unfold low high
  omega

open Witness Moves
abbrev Edge (Δ : ℕ) := {p : Fin (Δ+1) × Fin (Δ+1) // 0 < p.1.val ∧ p.1 ≤ p.2}
def u (e : Edge Δ) := e.val.1.val
def v (e : Edge Δ) := e.val.2.val

def edge (h : 88*m+11 ≤ Δ) (x : Triple m) : Edge Δ :=
  let hr := range_bounds x
  ⟨(⟨low x, by omega⟩, ⟨high x, by omega⟩), hr.1, by
    change low x ≤ high x
    omega⟩

theorem inj (h : 88*m+11 ≤ Δ) : Function.Injective (edge h) := by
  intro a b he
  have ha : high a = high b := congrArg v he
  have hb : low a = low b := congrArg u he
  unfold high at ha
  unfold low at hb
  exact Encoding.injective (Prod.ext (Nat.add_left_cancel ha) (Nat.add_right_cancel hb))

/-- Test both blocks of B against natural weights, including all point indicators. -/
def model (z : Edge Δ → ℕ) (f g : ℕ → ℕ) :=
  ∑ e, z e * (f (u e) + f (v e) + g (u e + v e))

def tab (h : 88*m+11 ≤ Δ) (U : Table m) := push (edge h) (Witness.cells U)

theorem same (hm : 0 < m) (h : 88*m+11 ≤ Δ) : model (tab h pos) = model (tab h neg) := by
  funext f g
  unfold model tab
  rw [push_sum, push_sum]
  change ∑ t : Triple m, Witness.cells pos t * (f (low t) + f (high t) + g (low t + high t)) =
    ∑ t : Triple m, Witness.cells neg t * (f (low t) + f (high t) + g (low t + high t))
  have aux (a : Triple m → ℕ)
      (ha : test pos (fun t => a t) = test neg (fun t => a t)) :
      ∑ t, Witness.cells pos t * a t = ∑ t, Witness.cells neg t * a t := by
    apply Int.ofNat_inj.mp
    rw [test_nat pos (fun _ _ _ => le_max_right _ _), test_nat neg (fun _ _ _ => le_max_right _ _)]
    exact ha
  have hs (t : Triple m) : low t + high t = A t + B t + (2*cut m+1) := by
    unfold low high; omega
  simp only [hs, mul_add, sum_add_distrib]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add
    (aux (fun t => f (low t)) (projections hm (fun b => f (b+1))).2.1)
    (aux (fun t => f (high t)) (projections hm (fun a => f (2*cut m+a))).1))
    (aux (fun t => g (A t+B t+(2*cut m+1))) (projections hm (fun s => g (s+(2*cut m+1)))).2.2)

theorem edge_freq (h : 88*m+11 ≤ Δ) (x : I → Triple m) :
    push (edge h ∘ x) (unit _) =
    push (edge h) (Witness.cells (freq x)) := by
  funext w
  let f (t : Triple m) : ℤ := if edge h t = w then 1 else 0
  have he := test_freq x f
  have hp (t : Triple m) : (Witness.cells (freq x) t : ℤ) = freq x t.1 t.2.1 t.2.2 :=
    Int.toNat_of_nonneg (freq_nonneg x _ _ _)
  apply Int.ofNat_inj.mp
  simp only [push,Nat.cast_sum,Nat.cast_mul,hp,unit,Nat.cast_one,one_mul,
    Function.comp_apply,Nat.cast_ite,Nat.cast_zero]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact he.symm

theorem tab_mass (h : 88*m+11 ≤ Δ) (U : Table m) (hu : Nonneg U) :
    ((∑ w, tab h U w : ℕ) : ℤ) = mass U := by
  have e := push_sum (edge h) (Witness.cells U) (fun _ => 1)
  simp only [mul_one] at e
  unfold tab
  rw [e]
  simpa [test,mass] using test_nat U hu (fun _ => 1)

theorem disjoint (h : 88*m+11 ≤ Δ) (w : Edge Δ) :
    tab h neg w = 0 ∨ tab h pos w = 0 := by
  by_cases he : ∃ t, (edge h) t = w
  · obtain ⟨t,rfl⟩ := he
    have e (U : Table m) : tab h U ((edge h) t) = Witness.cells U t := by
      simp only [tab,push,(inj h).eq_iff]
      simp
    rw [e,e]
    rcases parts_disjoint t.1 t.2.1 t.2.2 with ht|ht
    · right; simp [Witness.cells,ht]
    · left; simp [Witness.cells,ht]
  · push Not at he
    left
    unfold tab push
    exact sum_eq_zero fun i _ => by split <;> simp_all

theorem only (hm : 0 < m) (h : 88*m+11 ≤ Δ) (z : Edge Δ → ℕ)
    (hz : model z = model (tab h neg)) : z = tab h neg ∨ z = tab h pos := by
  have hn : Nonneg (neg : Table m) := fun _ _ _ => le_max_right _ _
  have card : Fintype.card (Copies z) = Fintype.card (Copies (Witness.cells (neg : Table m))) := by
    have he := congrFun (congrFun hz (fun _ => 0)) (fun _ => 1)
    unfold model tab at he
    rw [push_sum] at he
    simpa [Copies, Fintype.card_sigma] using he
  let e := Fintype.equivOfCardEq card
  let x : Copies z → Triple m := fun i => (e i).1
  let w : Copies z → Edge Δ := fun i => i.1
  have hx : freq x = neg := freq_copies neg hn e
  have hw : push w (unit _) = z := push_self z
  have ht (f g : ℕ → ℕ) :
      ∑ i, (f (u (w i)) + f (v (w i)) + g (u (w i) + v (w i))) =
      ∑ i, (f (low (x i)) + f (high (x i)) + g (low (x i) + high (x i))) := by
    have he : model (push w (unit _)) f g = model (push (edge h ∘ x) (unit _)) f g := by
      rw [hw, edge_freq, hx, hz]; rfl
    unfold model at he
    rw [push_sum, push_sum] at he
    simp only [unit, one_mul] at he
    exact he
  have hi : Inc (u ∘ w) (v ∘ w) x := fun f => by simpa using ht f (fun _ => 0)
  have hs : EqualCounts (fun i => u (w i) + v (w i)) (fun i => low (x i) + high (x i)) := by
    apply counts
    intro d
    simpa [hist] using ht (fun _ => 0) (fun a => if a = d then 1 else 0)
  obtain ⟨y,hy,hy'⟩ := recover hm x hx (u ∘ w) (v ∘ w)
    (fun i => (w i).property.2) (fun i => (w i).property.1) hi hs
  have he : w = edge h ∘ y := by
    funext i
    exact Subtype.ext (Prod.ext (Fin.ext (hy i).1) (Fin.ext (hy i).2))
  rw [he, edge_freq] at hw
  rcases hy' with ht'|ht'
  · left; rw [ht'] at hw; exact hw.symm
  · right; rw [ht'] at hw; exact hw.symm

theorem size_pos (hm : 0 < m) (h : 88*m+11 ≤ Δ) :
    ∑ i, tab h pos i = 14 * 2^m - 12 := by
  have he := (tab_mass h pos (fun _ _ _ => le_max_right _ _)).trans (mass_pos hm)
  have hp : (1 : ℕ) ≤ 2^m := one_le_pow₀ (by decide)
  have hc : (2 : ℤ)^m = ((2^m : ℕ) : ℤ) := by simp
  rw [hc] at he
  omega

theorem distinct (hm : 0 < m) (h : 88*m+11 ≤ Δ) : tab h neg ≠ tab h pos := by
  intro he
  have hz : ∑ i, tab h pos i = 0 := sum_eq_zero fun i _ => by
    have hd := disjoint h i
    rw [he] at hd
    exact hd.elim id id
  rw [size_pos hm h] at hz
  have hp : (1 : ℕ) ≤ 2^m := one_le_pow₀ (by decide)
  omega

theorem required (hm : 0 < m) (h : 88*m+11 ≤ Δ) {M : Set (Edge Δ → ℤ)}
    (hc : Connects model M) :
    diff (tab h neg) (tab h pos) ∈ M ∨ diff (tab h pos) (tab h neg) ∈ M :=
  (two_point_step (distinct hm h) (only hm h) (hc _ _ (same hm h).symm)).2

theorem lower (hm : 0 < m) (h : 88*m+11 ≤ Δ) {k : ℕ}
    (hk : Bounded (model (Δ := Δ)) k) : 14 * 2^m - 12 ≤ k := by
  rw [← size_pos hm h]
  apply bounded_lower hk (distinct hm h) (same hm h).symm (only hm h) _ (disjoint h)
  apply Int.ofNat_inj.mp
  exact ((tab_mass h neg (fun _ _ _ => le_max_right _ _)).trans (mass_neg hm)).trans
    ((tab_mass h pos (fun _ _ _ => le_max_right _ _)).trans (mass_pos hm)).symm

/-- A conformal kernel submove removes a ≤ x and adds b ≤ y.
For disjoint supports these are precisely its negative and positive parts. -/
def Primitive (x y : Edge Δ → ℕ) :=
  x ≠ y ∧ model x = model y ∧ (∀ i, x i = 0 ∨ y i = 0) ∧
    ∀ a b, a ≤ x → b ≤ y → model a = model b →
      (a = 0 ∧ b = 0) ∨ (a = x ∧ b = y)

theorem primitive (hm : 0 < m) (h : 88*m+11 ≤ Δ) :
    Primitive (tab h neg) (tab h pos) ∧
    degree (diff (tab h neg) (tab h pos)) = 14 * 2^m - 12 := by
  refine ⟨⟨distinct hm h, (same hm h).symm, disjoint h, ?_⟩,
    (degree_disjoint (disjoint h)).trans (size_pos hm h)⟩
  intro a b ha hb hab
  change ∀ i, a i ≤ tab h neg i at ha
  change ∀ i, b i ≤ tab h pos i at hb
  let z := fun i => tab h neg i - a i + b i
  have hz : model z = model (tab h neg) := by
    funext f g
    suffices model z f g + model a f g = model (tab h neg) f g + model a f g from Nat.add_right_cancel this
    conv_rhs => rw [hab]
    unfold model
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_mul, ← add_mul]
    have he : z i + a i = tab h neg i + b i := by
      unfold z
      have := ha i
      omega
    rw [he]
  rcases only hm h z hz with he|he
  · left
    have heq (i : Edge Δ) : a i = 0 ∧ b i = 0 := by
      have hi := congrFun he i
      unfold z at hi
      have := disjoint h i
      have h₁ := ha i
      have h₂ := hb i
      omega
    exact ⟨funext fun i => (heq i).1, funext fun i => (heq i).2⟩
  · right
    have heq (i : Edge Δ) : a i = tab h neg i ∧ b i = tab h pos i := by
      have hi := congrFun he i
      unfold z at hi
      have := disjoint h i
      have h₁ := ha i
      have h₂ := hb i
      omega
    exact ⟨funext fun i => (heq i).1, funext fun i => (heq i).2⟩

end TemporalFiber.Curvature
