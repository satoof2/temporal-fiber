module
public import TemporalFiber.Witness

@[expose] public section
namespace TemporalFiber.Lower
open Frequency Moves Witness Rectangles
variable {T n m k : ℕ}

abbrev Full (T : ℕ) := summary (id : Word T → Word T)
abbrev IntModel (T : ℕ) := summary (word (T := T))

theorem restrict_push (x : Interval T → ℕ) : push word x ∘ word = x := by
  classical
  funext i
  simp only [Function.comp_apply,push,word_inj.eq_iff]
  simp

theorem supported_summary (x : Frequency T)
    (hx : ∀ w, x w ≠ 0 → ∃ p, w = word p) :
    IntModel T (x ∘ word) = Full T x := by
  have e : push word (x ∘ word) = x := by
    funext w
    by_cases h : ∃ p, w = word p
    · obtain ⟨p,rfl⟩ := h
      exact congrFun (restrict_push (x ∘ word)) p
    have hz : x w = 0 := by by_contra hn; exact h (hx w hn)
    rw [hz]
    unfold push
    apply Finset.sum_eq_zero
    intro i _
    have hi : word i ≠ w := fun he => h ⟨i,he.symm⟩
    simp [hi]
  exact (push_summary word (x ∘ word)).symm.trans (congrArg (Full T) e)

theorem restrict_summary (x : Frequency T) (y : Interval T → ℕ)
    (hs : Full T x = IntModel T y) : IntModel T (x ∘ word) = Full T x := by
  apply supported_summary
  cases T with
  | zero =>
    intro w hw
    have h := congrArg Prod.fst hs
    change score id x = score word y at h
    have e := mass_score id x
    rw [h,mass_score] at e
    have hz : (∑ i, y i) = 0 := Finset.sum_eq_zero fun i _ => by have := i.valid; omega
    have hl := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    omega
  | succ n =>
    have hc := congrArg Prod.fst hs
    change score id x = score word y at hc
    have card : Fintype.card (Copies x) = Fintype.card (Copies y) := by
      simp only [Copies,Fintype.card_sigma,Fintype.card_fin]
      rw [← mass_score id x,hc,mass_score]
    let e := Fintype.equivOfCardEq card
    let p : Copies x → Interval (n+1) := fun i => (e i).1
    let w : Copies x → Word (n+1) := fun i => i.1
    have he : summary w (Witness.unit _) = summary (word ∘ p) (Witness.unit _) := by
      have eq (g : Interval (n+1) → ℕ) : (∑ i, g (p i)) = ∑ j, y j * g j := by
        rw [Equiv.sum_comp e (fun t => g t.1)]
        simp [Copies,Fintype.sum_sigma]
      rw [← push_summary w,show push w (Witness.unit _) = x from push_self x]
      apply hs.trans
      simp only [IntModel,summary,Prod.mk.injEq,funext_iff,score,col,overlap,
        Function.comp_apply,Witness.unit,one_mul]
      exact ⟨fun j => (eq (fun t => if weight (word t) = j then 1 else 0)).symm,
        fun j => (eq (fun t => (word t j).toNat)).symm,
        fun j => (eq (fun t => (word t (left j) && word t (right j)).toNat)).symm⟩
    obtain ⟨q,hq⟩ := force p w he
    intro t ht
    let i : Copies x := ⟨t,⟨0,Nat.pos_of_ne_zero ht⟩⟩
    exact ⟨q i,congrFun hq i⟩

theorem degree_restrict (v : Word T → ℤ) : degree (v ∘ word) ≤ degree v := by
  classical
  unfold degree
  simp only [Function.comp_apply]
  rw [← Finset.sum_image (f := fun w => (v w).toNat) word_inj.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Every full-model bound works on the interval alphabet, including T = 0. -/
theorem comparison (hk : Bounded (Full T) k) : Bounded (IntModel T) k := by
  obtain ⟨M,hc,hb⟩ := hk
  let N := (fun v : Word T → ℤ => v ∘ word) '' M
  refine ⟨N,?_,?_⟩
  · intro x y h
    have path := hc (push word x) (push word y)
      ((push_summary word x).trans (h.trans (push_summary word y).symm))
    have lift (z) (hz : Path (Full T) M (push word x) z) :
        Full T z = IntModel T x ∧ Path (IntModel T) N x (z ∘ word) := by
      induction hz with
      | refl => exact ⟨push_summary word x, by rw [restrict_push]⟩
      | @tail a b _ hab ih =>
        have hbx := hab.1.symm.trans ih.1
        refine ⟨hbx,ih.2.tail ⟨(restrict_summary a x ih.1).trans
          (hab.1.trans (restrict_summary b x hbx).symm),?_⟩⟩
        rcases hab.2 with h|h
        · exact Or.inl ⟨_,h,rfl⟩
        · exact Or.inr ⟨_,h,rfl⟩
    simpa only [restrict_push] using (lift _ path).2
  · rintro _ ⟨v,hv,rfl⟩
    exact (degree_restrict v).trans (hb v hv)

theorem image_supported (h : 64*m+7 ≤ T) (U : Table m) :
    push word (Witness.image h U ∘ word) = Witness.image h U := by
  funext w
  by_cases hw : ∃ p, w = word p
  · obtain ⟨p,rfl⟩ := hw
    exact congrFun (restrict_push (Witness.image h U ∘ word)) p
  have e (p : Interval T) : word p ≠ w := fun hp => hw ⟨p,hp.symm⟩
  simp [Witness.image,push,e]

theorem interval_mass (h : 64*m+7 ≤ T) (U : Table m) (hu : Nonneg U) :
    ((∑ i, Witness.image h U (word i) : ℕ) : ℤ) = mass U := by
  have e := push_sum word (Witness.image h U ∘ word) (fun _ => 1)
  rw [image_supported] at e
  simp only [mul_one,Function.comp_apply] at e
  rw [← e,image_mass h U hu]

theorem interval_lower (hm : 0 < m) (h : 64*m+7 ≤ T)
    (hk : Bounded (IntModel T) k) : 14 * 2^m - 12 ≤ k := by
  cases T with
  | zero => omega
  | succ n =>
    let x := Witness.image h neg ∘ word
    let y := Witness.image h pos ∘ word
    have hx : ((∑ i, x i : ℕ) : ℤ) = 14 * 2^m - 12 :=
      (interval_mass h neg (fun _ _ _ => le_max_right _ _)).trans (mass_neg hm)
    have hy : ((∑ i, y i : ℕ) : ℤ) = 14 * 2^m - 12 :=
      (interval_mass h pos (fun _ _ _ => le_max_right _ _)).trans (mass_pos hm)
    have hd : ∀ i, x i = 0 ∨ y i = 0 := fun i => Witness.disjoint h (word i)
    have hn : x ≠ y := by
      intro e
      have hz : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => by
        have hi := hd i
        rw [← e] at hi
        exact hi.elim id id
      have hp : (1 : ℤ) ≤ 2^m := one_le_pow₀ (by decide)
      omega
    have sx : Full (n+1) (Witness.image h neg) = IntModel (n+1) x := by
      have e := push_summary word x
      unfold x at e
      rw [image_supported] at e
      exact e
    have sy : Full (n+1) (Witness.image h pos) = IntModel (n+1) y := by
      have e := push_summary word y
      unfold y at e
      rw [image_supported] at e
      exact e
    have same := sx.symm.trans ((same_image hm h).symm.trans sy)
    have only (z) (hz : IntModel (n+1) z = IntModel (n+1) x) : z = x ∨ z = y := by
      have e := full_only hm h (push word z)
        ((push_summary word z).trans (hz.trans sx.symm))
      have eq := restrict_push z
      rcases e with e|e
      · left; rw [e] at eq; exact eq.symm
      · right; rw [e] at eq; exact eq.symm
    have hb := bounded_lower hk hn same only (Int.ofNat_inj.mp (hx.trans hy.symm)) hd
    have he : 14 * (2 : ℕ)^m ≤ (∑ i, y i) + 12 := by
      exact_mod_cast (show 14 * (2 : ℤ)^m ≤ ((∑ i, y i : ℕ) : ℤ) + 12 by omega)
    exact Nat.sub_le_iff_le_add.mpr (he.trans (Nat.add_le_add_right hb 12))

theorem full_lower (hm : 0 < m) (h : 64*m+7 ≤ T)
    (hk : Bounded (Full T) k) : 14 * 2^m - 12 ≤ k :=
  interval_lower hm h (comparison hk)

end TemporalFiber.Lower
