module
public import TemporalFiber.Encoding
public import TemporalFiber.Moves

@[expose] public section
namespace TemporalFiber.Witness
open Frequency Rectangles Rectangles.Encoding Finset
variable {m T n : ℕ} {I : Type*} [Fintype I]

def embed (h : 64*m+7 ≤ T) (x : Triple m) : Interval T :=
  ⟨A x, B x, by
    have hk : index x.1 ≤ 6*m := by
      rcases x with ⟨_|⟨i,j⟩,u,v⟩ <;> simp [index]; omega
    unfold A B
    omega⟩

theorem common (h : 64*m+7 ≤ T) (x : Triple m) :
    word (embed h x) ⟨40*m+3,by omega⟩ = true := by
  have hk : index x.1 ≤ 6*m := by
    rcases x with ⟨_|⟨i,j⟩,u,v⟩ <;> simp [index]; omega
  apply decide_eq_true
  change A x ≤ 40*m+3 ∧ 40*m+3 + B x < T
  unfold A B
  omega

theorem word_inj : Function.Injective (word (T := T)) := by
  rintro ⟨a,b,h⟩ ⟨c,d,k⟩ e
  have e₁ := congrFun e ⟨a,by omega⟩
  have e₂ := congrFun e ⟨c,by omega⟩
  have e₃ := congrFun e ⟨T-1-b,by omega⟩
  have e₄ := congrFun e ⟨T-1-d,by omega⟩
  replace e₁ := congrArg (fun b => b = true) e₁
  replace e₂ := congrArg (fun b => b = true) e₂
  replace e₃ := congrArg (fun b => b = true) e₃
  replace e₄ := congrArg (fun b => b = true) e₄
  simp only [word, decide_eq_true_eq, eq_iff_iff] at e₁ e₂ e₃ e₄
  have : a = c := by omega
  have : b = d := by omega
  subst c d
  rfl

theorem embed_inj (h : 64*m+7 ≤ T) :
    Function.Injective (word ∘ embed h) := by
  intro x y e
  exact Encoding.injective (congrArg (fun p => (p.a,p.b)) (word_inj e))

theorem run_step (w : Word (n+2)) :
    runs w + (w 1).toNat = (w 0).toNat + (!w 0 && w 1).toNat +
      runs (fun i : Fin (n+1) => w i.succ) := by
  rw [runs, runs, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc]
  omega

theorem zero_runs (w : Word T) (h : runs w = 0) : ∀ i, w i = false := by
  induction T with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      intro i
      have : i = 0 := Fin.ext (by simp)
      subst i
      simp [runs] at h
      simpa using h
    | succ n =>
      have e := run_step w
      have h₀ : w 0 = false := by
        rw [runs] at h
        cases hw : w 0 <;> simp [hw] at h ⊢
      have ht : runs (fun i : Fin (n+1) => w i.succ) = 0 := by
        simp [h₀,h] at e
        omega
      intro i
      cases i using Fin.cases with
      | zero => exact h₀
      | succ i => exact ih _ ht i

theorem interval_of_one (w : Word T) (h : runs w = 1) : ∃ p : Interval T, w = word p := by
  induction T with
  | zero => simp [runs] at h
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨⟨0,0,by decide⟩, ?_⟩
      funext i
      have : i = 0 := Fin.ext (by simp)
      subst i
      cases hw : w 0 <;> simp [runs,hw,word] at h ⊢
    | succ n =>
      let v : Word (n+1) := fun i => w i.succ
      have e := run_step w
      change _ = _ + runs v at e
      by_cases hz : runs v = 0
      · have hv := zero_runs v hz
        have hw : w 1 = false := hv 0
        have hf : w 0 = true := by cases he : w 0 <;> simp [h,hz,hw,he] at e ⊢
        refine ⟨⟨0,n+1,by omega⟩, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero => simp [word,hf]
        | succ i => rw [show w i.succ = false from hv i]; simp [word]; omega
      have ho : runs v = 1 := by
        cases he : w 0 <;> cases hw : w 1 <;> simp [h,hw,he] at e <;> omega
      obtain ⟨⟨a,b,hp⟩,hv⟩ := ih v ho
      have hv' (i : Fin (n+1)) : w i.succ = decide (a ≤ i.val ∧ i.val+b < n+1) :=
        congrFun hv i
      cases he : w 0 with
      | false =>
        refine ⟨⟨a+1,b,by omega⟩, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero => simp [he,word]
        | succ i => apply Bool.eq_iff_iff.mpr; simp only [hv',word,decide_eq_true_eq,Fin.val_succ]; omega
      | true =>
        have hw : w 1 = true := by cases hw : w 1 <;> simp [h,ho,hw,he] at e ⊢
        have ha := hv' 0
        simp [hw] at ha
        refine ⟨⟨0,b,by omega⟩, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero => simp [he,word]; omega
        | succ i => apply Bool.eq_iff_iff.mpr; simp only [hv',word,decide_eq_true_eq,Fin.val_succ]; omega

theorem one_run (p : Interval (n+1)) : runs (word p) = 1 := by
  let a : Fin (n+1) := ⟨p.a, by have := p.valid; omega⟩
  have h : (∑ t : Fin (n+1), if a = t then 1 else 0) = (1 : ℕ) := by simp
  conv_rhs => rw [← h, Fin.sum_univ_succ]
  rw [runs]
  have hv := p.valid
  have bit (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  congr 1
  · rw [bit, if_congr (show word p 0 = true ↔ a = 0 by
      rw [word,decide_eq_true_eq,Fin.ext_iff]; simp only [a,Fin.val_zero]; omega) rfl rfl]
  · apply sum_congr rfl
    intro i _
    simp only [bit,Bool.and_eq_true,Bool.not_eq_true',word,decide_eq_true_eq,
      decide_eq_false_iff_not,Fin.ext_iff,a,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> omega

abbrev unit (I : Type*) : I → ℕ := fun _ => 1

theorem force (p : I → Interval (n+1)) (w : I → Word (n+1))
    (hs : Moves.summary w (unit I) = Moves.summary (word ∘ p) (unit I)) :
    ∃ q : I → Interval (n+1), w = word ∘ q := by
  simp only [Moves.summary, Prod.mk.injEq] at hs
  have hz := congrFun hs.1 0
  have hp (i : I) : weight (word (p i)) ≠ 0 := by
    rw [word_weight]
    have := (p i).valid
    omega
  simp [score,unit,hp] at hz
  have lb (i : I) : 1 ≤ runs (w i) := by
    by_contra! h
    have e := zero_runs (w i) (by omega)
    have he : weight (w i) = 0 := by simp [weight,e]
    exact hz he
  have h := total_runs w (unit I)
  rw [hs.2.1,hs.2.2,← total_runs (word ∘ p) (unit I)] at h
  have he := Nat.add_right_cancel h
  simp only [unit,one_mul,Function.comp_apply,one_run] at he
  have eq (i : I) : runs (w i) = 1 := by
    by_contra hn
    exact (ne_of_lt (sum_lt_sum (fun t _ => lb t)
      ⟨i,mem_univ _,by have := lb i; omega⟩)) he.symm
  choose q hq using fun i => interval_of_one (w i) (eq i)
  exact ⟨q,funext hq⟩

theorem compare (p q : I → Interval (n+1)) :
    Moves.summary (word ∘ p) (unit I) = Moves.summary (word ∘ q) (unit I) ↔
    lengths p (unit I) = lengths q (unit I) ∧ starts p (unit I) = starts q (unit I) ∧
    ends p (unit I) = ends q (unit I) := by
  let z : I ⊕ I → ℕ := Sum.elim (unit I) (fun _ => 0)
  let y : I ⊕ I → ℕ := Sum.elim (fun _ => 0) (unit I)
  have H := Frequency.projections (Sum.elim p q) z y
  simp only [score,col,overlap,lengths,starts,ends,funext_iff,Fintype.sum_sum_type,
    z,y,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,zero_mul, sum_const_zero,
    Nat.zero_add,Nat.add_zero] at H
  simpa only [Moves.summary,Prod.mk.injEq,Function.comp_apply,score,col,overlap,lengths,starts,ends,funext_iff] using! H

def hist (f : I → ℕ) (v : ℕ) := ∑ i, if f i = v then 1 else 0

theorem counts (f g : I → ℕ) (h : ∀ v, hist f v = hist g v) : EqualCounts f g := by
  intro v
  simpa [hist, ← Fintype.card_subtype] using h v

theorem only_two_rows (hm : 0 < m) (h : 64*m+7 ≤ n+1)
    (x : I → Triple m) (hx : freq x = neg) (w : I → Word (n+1))
    (hs : Moves.summary w (unit I) = Moves.summary (word ∘ (embed h ∘ x)) (unit I)) :
    ∃ y : I → Triple m, w = word ∘ (embed h ∘ y) ∧ (freq y = neg ∨ freq y = pos) := by
  obtain ⟨q,rfl⟩ := force _ _ hs
  let p := embed h ∘ x
  obtain ⟨hl,ha,hb⟩ := (compare q p).mp hs
  have ca : EqualCounts (fun t => (q t).a) (fun t => (p t).a) := by
    apply counts
    intro v
    by_cases hv : v ≤ n
    · simpa [starts,hist,unit] using congrFun ha ⟨v,by omega⟩
    · have e (r : Interval (n+1)) : r.a ≠ v := by have := r.valid; omega
      simp [hist,e]
  have cb : EqualCounts (fun t => (q t).b) (fun t => (p t).b) := by
    apply counts
    intro v
    by_cases hv : v ≤ n
    · simpa [ends,hist,unit,Nat.sub_sub_self hv] using congrFun hb ⟨n-v,by omega⟩
    · have e (r : Interval (n+1)) : r.b ≠ v := by have := r.valid; omega
      simp [hist,e]
  have cs : EqualCounts (fun t => (q t).a + (q t).b) (fun t => (p t).a + (p t).b) := by
    apply counts
    intro v
    by_cases hv : v ≤ n
    · have e (r : Interval (n+1)) : n+1-(r.a+r.b) = n+1-v ↔ r.a+r.b = v := by
        have := r.valid; omega
      simpa [lengths,hist,unit,e] using congrFun hl (n+1-v)
    · have e (r : Interval (n+1)) : r.a+r.b ≠ v := by have := r.valid; omega
      simp [hist,e]
  obtain ⟨y,hy,ht⟩ := Encoding.only_two hm x hx _ _ ca cb cs
  refine ⟨y,?_,ht⟩
  funext i
  have e : q i = embed h (y i) := by
    have ea : (q i).a = A (y i) := (hy i).1
    have eb : (q i).b = B (y i) := (hy i).2
    generalize q i = s at *
    cases s; simp_all only [embed]
  exact congrArg word e

abbrev Copies (z : I → ℕ) := Σ i, Fin (z i)
def push {J : Type*} [DecidableEq J] (f : I → J) (z : I → ℕ) (j : J) :=
  ∑ i, z i * (if f i = j then 1 else 0)

theorem push_sum {J : Type*} [Fintype J] [DecidableEq J] (f : I → J) (z : I → ℕ)
    (g : J → ℕ) : ∑ j, push f z j * g j = ∑ i, z i * g (f i) := by
  simp only [push,sum_mul]
  rw [sum_comm]
  simp

theorem push_summary (f : I → Word T) (z : I → ℕ) :
    Moves.summary (id : Word T → Word T) (push f z) = Moves.summary f z := by
  unfold Moves.summary score col overlap
  simp only [id_eq,Prod.mk.injEq,funext_iff]
  exact ⟨fun _ => push_sum f z _,fun _ => push_sum f z _,fun _ => push_sum f z _⟩

theorem push_self (z : I → ℕ) [DecidableEq I] :
    push (fun i : Copies z => i.1) (unit _) = z := by
  funext i
  unfold push Copies
  rw [Fintype.sum_sigma]
  simp [unit]

def cells (U : Table m) (t : Triple m) := (U t.1 t.2.1 t.2.2).toNat

theorem freq_copies (U : Table m) (hu : Nonneg U)
    (e : I ≃ Copies (cells U)) : freq (fun i => (e i).1) = U := by
  funext k i j
  unfold freq
  rw [Equiv.sum_comp e (fun t => if t.1 = (k,i,j) then (1 : ℤ) else 0)]
  have hs := congrFun (push_self (cells U)) (k,i,j)
  have he := congrArg (Nat.cast : ℕ → ℤ) hs
  simp only [push,unit,one_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    cells,Int.toNat_of_nonneg (hu k i j)] at he
  exact he

theorem push_freq (h : 64*m+7 ≤ T) (x : I → Triple m) :
    push (word ∘ (embed h ∘ x)) (unit _) =
    push (word ∘ embed h) (cells (freq x)) := by
  funext w
  let f (t : Triple m) : ℤ := if word (embed h t) = w then 1 else 0
  have he := test_freq x f
  have hp (t : Triple m) : (cells (freq x) t : ℤ) = freq x t.1 t.2.1 t.2.2 :=
    Int.toNat_of_nonneg (freq_nonneg x _ _ _)
  apply Int.ofNat_inj.mp
  simp only [push,Nat.cast_sum,Nat.cast_mul,hp,unit,Nat.cast_one,one_mul,
    Function.comp_apply,Nat.cast_ite,Nat.cast_zero]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact he.symm

theorem mass_score (w : I → Word T) (z : I → ℕ) :
    ∑ j ∈ range (T+1), score w z j = ∑ i, z i := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hw : weight (w i) ≤ T := by
    calc
      _ ≤ ∑ _t : Fin T, 1 := sum_le_sum fun t _ => by cases w i t <;> decide
      _ = _ := by simp
  simp [mem_range,Nat.lt_succ_of_le hw]

def image (h : 64*m+7 ≤ T) (U : Table m) := push (word ∘ embed h) (cells U)

theorem full_only (hm : 0 < m) (h : 64*m+7 ≤ n+1) (z : Frequency (n+1))
    (hs : Moves.summary id z = Moves.summary id (image h neg)) :
    z = image h neg ∨ z = image h pos := by
  have hn : Nonneg (neg : Table m) := fun _ _ _ => le_max_right _ _
  have hsz := hs
  unfold image at hsz
  rw [push_summary] at hsz
  have hc := congrArg Prod.fst hsz
  change score id z = score (word ∘ embed h) (cells neg) at hc
  have card : Fintype.card (Copies z) = Fintype.card (Copies (cells (neg : Table m))) := by
    simp only [Copies,Fintype.card_sigma,Fintype.card_fin]
    rw [← mass_score id z,hc,mass_score]
  let e := Fintype.equivOfCardEq card
  let x : Copies z → Triple m := fun i => (e i).1
  let w : Copies z → Word (n+1) := fun i => i.1
  have hx : freq x = neg := freq_copies neg hn e
  have hw : push w (unit _) = z := push_self z
  have he : Moves.summary w (unit _) = Moves.summary (word ∘ (embed h ∘ x)) (unit _) := by
    rw [← push_summary,← push_summary (word ∘ (embed h ∘ x)),hw,push_freq,hx]
    exact hs
  obtain ⟨y,hy,ht⟩ := only_two_rows hm h x hx w he
  rw [hy,push_freq] at hw
  rcases ht with ht|ht
  · left; rw [ht] at hw; exact hw.symm
  · right; rw [ht] at hw; exact hw.symm

theorem test_nat (U : Table m) (hu : Nonneg U) (f : Triple m → ℕ) :
    ((∑ t, cells U t * f t : ℕ) : ℤ) = test U (fun t => f t) := by
  simp only [Fintype.sum_prod_type,Nat.cast_sum,Nat.cast_mul,cells,
    Int.toNat_of_nonneg (hu _ _ _),test]

theorem same_image (hm : 0 < m) (h : 64*m+7 ≤ n+1) :
    Moves.summary id (image h pos) = Moves.summary id (image h neg) := by
  have hp : Nonneg (pos : Table m) := fun _ _ _ => le_max_right _ _
  have hn : Nonneg (neg : Table m) := fun _ _ _ => le_max_right _ _
  unfold image
  rw [push_summary,push_summary]
  simp only [Moves.summary,Prod.mk.injEq]
  apply (Frequency.projections (embed h) _ _).mpr
  refine ⟨?_,?_,?_⟩
  · funext j
    unfold lengths
    apply Int.ofNat_inj.mp
    rw [test_nat _ hp,test_nat _ hn]
    exact (Encoding.projections hm (fun v => ((if n+1-v = j then 1 else 0 : ℕ) : ℤ))).2.2
  · funext t
    unfold starts
    apply Int.ofNat_inj.mp
    rw [test_nat _ hp,test_nat _ hn]
    exact (Encoding.projections hm (fun v => ((if v = t.val then 1 else 0 : ℕ) : ℤ))).1
  · funext t
    unfold ends
    apply Int.ofNat_inj.mp
    rw [test_nat _ hp,test_nat _ hn]
    exact (Encoding.projections hm (fun v => ((if v = n-t.val then 1 else 0 : ℕ) : ℤ))).2.1

theorem image_mass (h : 64*m+7 ≤ T) (U : Table m) (hu : Nonneg U) :
    ((∑ w, image h U w : ℕ) : ℤ) = mass U := by
  have e := push_sum (word ∘ embed h) (cells U) (fun _ => 1)
  simp only [mul_one] at e
  unfold image
  rw [e]
  simpa [test,mass] using test_nat U hu (fun _ => 1)

theorem disjoint (h : 64*m+7 ≤ T) (w : Word T) :
    image h neg w = 0 ∨ image h pos w = 0 := by
  by_cases he : ∃ t, (word ∘ embed h) t = w
  · obtain ⟨t,rfl⟩ := he
    have e (U : Table m) : image h U ((word ∘ embed h) t) = cells U t := by
      simp only [image,push,(embed_inj h).eq_iff]
      simp
    rw [e,e]
    rcases parts_disjoint t.1 t.2.1 t.2.2 with ht|ht
    · right; simp [cells,ht]
    · left; simp [cells,ht]
  · push Not at he
    left
    unfold image push
    exact sum_eq_zero fun i _ => by split <;> simp_all

end TemporalFiber.Witness
