module
public import TemporalFiber.Groups
public import TemporalFiber.Blocks
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace TemporalFiber.Groups
open Finset
open scoped Classical
variable {n A : ℕ}

structure Block where
  C : ℕ
  D : ℕ
  L : ℕ

def remaining (bs : List Block) := (bs.map Block.L).sum

def terminal (h : Counts A) := if ∀ g, 0 < h g → g.1.val = 0 then 1 else 0

theorem terminal_iff (s : State n A) :
    terminal (hist s) = 1 ↔ ∀ i, (s i).1.val = 0 := by
  simp only [terminal,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · intro h i
    exact h (s i) (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  · intro h g hg
    obtain ⟨i,hi⟩ := card_pos.mp hg
    rw [← (mem_filter.mp hi).2]
    exact h i

theorem perm_hist {s t : State n A} (h : hist s = hist t) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, t (e i) = s i := by
  have hc (g : Group A) : Fintype.card {i // s i = g} = Fintype.card {i // t i = g} := by
    simpa [hist,members,Fintype.card_subtype] using congrFun h g
  let e := fun g => Fintype.equivOfCardEq (hc g)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

abbrev StepSet (s : State n A) (b : Block) (R : ℕ) :=
  {S : Finset (Fin n) // Legal s S b.C b.D b.L R}

abbrev Alloc (h : Counts A) (b : Block) (R : ℕ) :=
  {k : (g : Group A) → Fin (h g + 1) //
    Valid h (fun g => (k g).val) b.C b.D b.L R}

def digits {h : Counts A} {b : Block} {R : ℕ} (k : Alloc h b R) : Counts A :=
  fun g => (k.val g).val

def splitStep (s : State n A) (b : Block) (R : ℕ) :
    StepSet s b R ≃ Σ k : Alloc (hist s) b R, Realizations s (digits k) where
  toFun S := ⟨⟨fun g => ⟨allocation s S.val g, Nat.lt_succ_of_le (allocation_le s S.val g)⟩,
    (legal_iff_valid s S.val).mp S.property⟩,S.val,rfl⟩
  invFun x := ⟨x.2.val,(legal_iff_valid s x.2.val).mpr (by rw [x.2.property]; exact x.1.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,S,hS⟩
    apply Sigma.ext
    · apply Subtype.ext
      funext g
      apply Fin.ext
      exact congrFun hS g
    · have aux {u v : Counts A} (a : Realizations s u) (b : Realizations s v)
          (he : a.val = b.val) : HEq a b := by
        have hv : u = v := a.property.symm.trans ((congrArg (allocation s) he).trans b.property)
        subst v
        exact heq_of_eq (Subtype.ext he)
      exact aux _ _ rfl

/-- One labelled subset at each block. A failing terminal has no inhabitant. -/
def Suffix : List Block → State n A → Type
  | [], s => Fin (terminal (hist s))
  | b :: bs, s => Σ v : StepSet s b (remaining bs), Suffix bs (advance s v.val b.L)

instance suffixFinite (bs : List Block) (s : State n A) : Fintype (Suffix bs s) := by
  induction bs generalizing s with
  | nil => unfold Suffix; infer_instance
  | cons b bs ih =>
    rw [Suffix]
    letI := ih
    infer_instance

def completions : List Block → Counts A → ℕ
  | [], h => terminal h
  | b :: bs, h => ∑ k : Alloc h b (remaining bs),
      multiplicity h (digits k) * completions bs (nextHist h (digits k) b.L)

theorem card_suffix (bs : List Block) (s : State n A) :
    Fintype.card (Suffix bs s) = completions bs (hist s) := by
  induction bs generalizing s with
  | nil =>
    exact (Fintype.card_congr (show Suffix [] s ≃ Fin (terminal (hist s)) from
      Equiv.refl _)).trans (Fintype.card_fin _)
  | cons b bs ih =>
    let e := splitStep s b (remaining bs)
    let f (v : StepSet s b (remaining bs)) := Suffix bs (advance s v.val b.L)
    have h : Fintype.card (Suffix (b::bs) s) = ∑ v, Fintype.card (f v) :=
      (Fintype.card_congr (show Suffix (b::bs) s ≃ Σ v, f v from Equiv.refl _)).trans
        (Fintype.card_sigma)
    rw [h,← Equiv.sum_comp e.symm (fun v => Fintype.card (f v)),Fintype.sum_sigma,completions]
    apply sum_congr rfl
    intro k _
    rw [← card_realizations, ← Nat.nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_congr rfl
    intro v _
    change Fintype.card (Suffix bs (advance s v.val b.L)) = _
    rw [ih,hist_advance,v.property]

theorem alloc_map {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) (S : Finset (Fin n)) :
    allocation t (S.map e.toEmbedding) = allocation s S := by
  funext g
  have h : chosen t (S.map e.toEmbedding) g = (chosen s S g).map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [chosen,he]
  unfold allocation
  rw [h,card_map]

theorem hist_map {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) : hist s = hist t := by
  have h := alloc_map e he univ
  have hu : (univ : Finset (Fin n)).map e.toEmbedding = univ := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp
  rw [hu] at h
  exact h.symm

def mapStep {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) (b : Block) (R : ℕ) (v : StepSet s b R) :
    StepSet t b R :=
  ⟨v.val.map e.toEmbedding,(legal_iff_valid _ _).mpr (by
    rw [alloc_map e he,← hist_map e he]
    exact (legal_iff_valid _ _).mp v.property)⟩

def stepPerm {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) (b : Block) (R : ℕ) :
    StepSet s b R ≃ StepSet t b R where
  toFun := mapStep e he b R
  invFun := mapStep e.symm (fun i => by simp [← he]) b R
  left_inv v := by
    apply Subtype.ext
    ext i
    simp [mapStep]
  right_inv v := by
    apply Subtype.ext
    ext i
    simp [mapStep]

def relabel (bs : List Block) {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) : Suffix bs s ≃ Suffix bs t := by
  induction bs generalizing s t with
  | nil =>
    rw [Suffix,Suffix,hist_map e he]
  | cons b bs ih =>
    rw [Suffix,Suffix]
    refine Equiv.sigmaCongr (stepPerm e he b (remaining bs)) (fun v => ih ?_)
    intro i
    simp [advance,stepPerm,mapStep,he]

theorem suffix_equiv (bs : List Block) {s t : State n A} (h : hist s = hist t) :
    Nonempty (Suffix bs s ≃ Suffix bs t) := by
  obtain ⟨e,he⟩ := perm_hist h
  exact ⟨relabel bs e he⟩

theorem suffix_pos {bs : List Block} {s : State n A} (v : Suffix bs s) :
    0 < completions bs (hist s) := by
  rw [← card_suffix]
  exact Fintype.card_pos_iff.mpr ⟨v⟩

def branch (W child parent : ℕ) : ℚ := (W : ℚ) * child / parent

theorem normalized (b : Block) (bs : List Block) (h : Counts A)
    (hp : 0 < completions (b::bs) h) :
    (∑ k : Alloc h b (remaining bs), branch (multiplicity h (digits k))
      (completions bs (nextHist h (digits k) b.L)) (completions (b::bs) h)) = 1 := by
  have he : (completions (b::bs) h : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold branch
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  simp only [← Nat.cast_mul,← Nat.cast_sum]
  exact div_self he

theorem cancel_choice (s : State n A) (S : Finset (Fin n)) (child parent : ℕ) :
    branch (multiplicity (hist s) (allocation s S)) child parent *
      (1 / (Fintype.card (Choices s (allocation s S)) : ℚ)) = (child : ℚ) / parent := by
  let k := allocation s S
  have hw : 0 < multiplicity (hist s) k := by
    rw [← card_realizations]
    exact Fintype.card_pos_iff.mpr ⟨⟨S,rfl⟩⟩
  have hq : (multiplicity (hist s) (allocation s S) : ℚ) ≠ 0 := by
    exact_mod_cast hw.ne'
  rw [card_choices]
  unfold branch
  rw [div_mul_div_comm,mul_one,mul_comm (parent : ℚ),mul_div_mul_left _ _ hq]

/-- Draw an allocation by its DP weight, then a uniform element of the
product of the groups' fixed-size subset spaces. -/
def probability : (bs : List Block) → (s : State n A) → Suffix bs s → ℚ
  | [], _, _ => 1
  | b::bs, s, v =>
    let k := allocation s v.1.val
    let t := advance s v.1.val b.L
    branch (multiplicity (hist s) k) (completions bs (hist t))
      (completions (b::bs) (hist s)) *
      (1 / (Fintype.card (Choices s k) : ℚ)) * probability bs t v.2

theorem uniform (bs : List Block) (s : State n A) (v : Suffix bs s) :
    probability bs s v = 1 / (completions bs (hist s) : ℚ) := by
  induction bs generalizing s with
  | nil =>
    have hp := suffix_pos v
    rw [completions,terminal] at hp
    rw [probability,completions,terminal]
    split
    · simp
    · rename_i h
      simp only [h,ite_false] at hp
      omega
  | cons b bs ih =>
    let t := advance s v.1.val b.L
    have hc : (completions bs (hist t) : ℚ) ≠ 0 := by exact_mod_cast (suffix_pos v.2).ne'
    rw [probability]
    dsimp only
    rw [cancel_choice,ih,div_mul_div_comm,mul_one,mul_comm _ (completions bs (hist t) : ℚ)]
    simpa only [mul_one] using mul_div_mul_left (1 : ℚ) (completions (b::bs) (hist s) : ℚ) hc

theorem total_probability (bs : List Block) (s : State n A)
    (hp : 0 < completions bs (hist s)) :
    ∑ v, probability bs s v = 1 := by
  have hq : (completions bs (hist s) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [uniform,sum_const,card_univ,card_suffix,nsmul_eq_mul]
  rw [← mul_div_assoc,mul_one,div_self hq]

/-- A binary column is represented by its set of labelled one rows. -/
abbrev Columns (n : ℕ) := List (Finset (Fin n))

def columns : (bs : List Block) → (s : State n A) → Suffix bs s → Columns n
  | [], _, _ => []
  | b::bs, s, v => v.1.val :: columns bs (advance s v.1.val b.L) v.2

def scoreAt (i : Fin n) : List Block → Columns n → ℕ
  | b::bs, S::ss => (if i ∈ S then b.L else 0) + scoreAt i bs ss
  | _, _ => 0

theorem score_le (i : Fin n) (bs : List Block) (ss : Columns n) :
    scoreAt i bs ss ≤ remaining bs := by
  induction bs generalizing ss with
  | nil => simp [scoreAt]
  | cons b bs ih =>
    cases ss with
    | nil => simp [scoreAt]
    | cons S ss =>
      rw [scoreAt]
      exact Nat.add_le_add (by split <;> simp) (ih ss)

def totals (prev : Fin n → Bool) : List Block → Columns n → Prop
  | [], [] => True
  | b::bs, S::ss => S.card = b.C ∧ (S.filter fun i => prev i = true).card = b.D ∧
      totals (fun i => decide (i ∈ S)) bs ss
  | _, _ => False

def Fits (s : State n A) (bs : List Block) (ss : Columns n) :=
  totals (fun i => (s i).2) bs ss ∧ ∀ i, scoreAt i bs ss = (s i).1.val

theorem fits_cons (s : State n A) (b : Block) (bs : List Block)
    (S : Finset (Fin n)) (ss : Columns n) :
    Fits s (b::bs) (S::ss) ↔ Legal s S b.C b.D b.L (remaining bs) ∧
      Fits (advance s S b.L) bs ss := by
  simp only [Fits,totals,scoreAt]
  constructor
  · rintro ⟨⟨hc,hd,ht⟩,hs⟩
    refine ⟨⟨hc,hd,?_,?_⟩,ht,?_⟩
    · intro i hi
      have e := hs i
      simp only [hi,ite_true] at e
      have := score_le i bs ss
      omega
    · intro i hi
      have e := hs i
      simp only [hi,ite_false] at e
      have := score_le i bs ss
      omega
    · intro i
      have e := hs i
      by_cases hi : i ∈ S <;> simp [advance,destination,hi] at e ⊢ <;> omega
  · rintro ⟨hl,ht,hs⟩
    refine ⟨⟨hl.1,hl.2.1,ht⟩,fun i => ?_⟩
    rw [hs, Nat.add_comm]
    exact (legal_advance s S hl i).2

theorem column_spec (bs : List Block) (s : State n A) (ss : Columns n) :
    Fits s bs ss ↔ ∃! v, columns bs s v = ss := by
  induction bs generalizing s ss with
  | nil =>
    cases ss with
    | nil =>
      have h : Fits s [] [] ↔ terminal (hist s) = 1 := by
        rw [terminal_iff]
        simp [Fits,totals,scoreAt,eq_comm]
      rw [h]
      constructor
      · intro e
        let v : Fin (terminal (hist s)) := ⟨0,by omega⟩
        refine ⟨v,rfl,?_⟩
        intro w _
        change Fin (terminal (hist s)) at w
        exact Fin.ext (by omega)
      · rintro ⟨v,_⟩
        have hp := suffix_pos v
        rw [completions] at hp
        unfold terminal at *
        split <;> split at hp <;> simp_all
    | cons S ss => simp [Fits,totals,columns]
  | cons b bs ih =>
    cases ss with
    | nil => simp [Fits,totals,columns]
    | cons S ss =>
      rw [fits_cons]
      constructor
      · rintro ⟨hl,hf⟩
        obtain ⟨v,hv,hu⟩ := (ih _ _).mp hf
        refine ⟨⟨⟨S,hl⟩,v⟩,congrArg (List.cons S) hv,?_⟩
        rintro ⟨⟨S',hl'⟩,w⟩ hw
        change S' :: columns bs (advance s S' b.L) w = S::ss at hw
        rw [List.cons.injEq] at hw
        obtain ⟨rfl,hw⟩ := hw
        rw [hu w hw]
      · rintro ⟨⟨⟨S',hl⟩,v⟩,hv,hu⟩
        change S' :: columns bs (advance s S' b.L) v = S::ss at hv
        rw [List.cons.injEq] at hv
        obtain ⟨rfl,hv⟩ := hv
        refine ⟨hl,(ih _ _).mpr ⟨v,hv,?_⟩⟩
        intro w hw
        have he := hu ⟨⟨S',hl⟩,w⟩ (congrArg (List.cons S') hw)
        exact eq_of_heq (Sigma.mk.inj he).2

theorem columns_fit (bs : List Block) (s : State n A) (v : Suffix bs s) :
    Fits s bs (columns bs s v) := by
  induction bs generalizing s with
  | nil =>
    have hp := suffix_pos v
    have he : terminal (hist s) = 1 := by
      rw [completions] at hp
      unfold terminal at *
      split <;> split at hp <;> simp_all
    exact ⟨trivial,fun i => ((terminal_iff s).mp he i).symm⟩
  | cons b bs ih =>
    exact (fits_cons s b bs v.1.val _).mpr ⟨v.1.property,ih _ v.2⟩

def columnEquiv (bs : List Block) (s : State n A) :
    Suffix bs s ≃ {ss : Columns n // Fits s bs ss} := by
  refine Equiv.ofBijective (fun v => ⟨columns bs s v, columns_fit bs s v⟩) ⟨?_,?_⟩
  · intro u v he
    have h := (column_spec bs s _).mp (columns_fit bs s v)
    exact h.unique (congrArg Subtype.val he) rfl
  · rintro ⟨ss,hs⟩
    obtain ⟨v,hv,_⟩ := (column_spec bs s ss).mp hs
    exact ⟨v,Subtype.ext hv⟩

/-- Start with row targets and a fictitious all-zero predecessor. -/
def initial (r : Fin n → Fin (A+1)) : State n A := fun i => (r i,false)

theorem initial_spec (r : Fin n → Fin (A+1)) (bs : List Block) (ss : Columns n) :
    Fits (initial r) bs ss ↔ totals (fun _ => false) bs ss ∧
      ∀ i, scoreAt i bs ss = (r i).val := Iff.rfl

end TemporalFiber.Groups
