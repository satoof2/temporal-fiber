module
public import TemporalFiber.TaggedGroups

@[expose] public section
noncomputable section
namespace TemporalFiber.TaggedGroups
open Finset
open Groups (Block remaining Columns)
open scoped Classical
variable {n A : ℕ}

def terminal (h : Counts A) := if ∀ g, 0 < h g → g.1.1.val = 0 then 1 else 0

theorem terminal_iff (s : State n A) :
    terminal (hist s) = 1 ↔ ∀ i, (s i).1.1.val = 0 := by
  simp only [terminal,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · intro h i
    exact h (s i) (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  · intro h g hg
    obtain ⟨i,hi⟩ := card_pos.mp hg
    rw [← (mem_filter.mp hi).2]
    exact h i

abbrev StepSet (s : State n A) (b : Block) (R : ℕ) (last : Bool) :=
  {S : Finset (Fin n) // Legal s S b.C b.D b.L R last}

abbrev Alloc (h : Counts A) (b : Block) (R : ℕ) (last : Bool) :=
  {k : (g : Group A) → Fin (h g + 1) //
    Valid h (fun g => (k g).val) b.C b.D b.L R last}

def digits {h : Counts A} {b : Block} {R : ℕ} {last : Bool} (k : Alloc h b R last) : Counts A :=
  fun g => (k.val g).val

def splitStep (s : State n A) (b : Block) (R : ℕ) (last : Bool) :
    StepSet s b R last ≃ Σ k : Alloc (hist s) b R last, Realizations s (digits k) where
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
  | b :: bs, s => Σ v : StepSet s b (remaining bs) bs.isEmpty, Suffix bs (advance s v.val b.L)

instance suffixFinite (bs : List Block) (s : State n A) : Fintype (Suffix bs s) := by
  induction bs generalizing s with
  | nil => unfold Suffix; infer_instance
  | cons b bs ih =>
    rw [Suffix]
    letI := ih
    infer_instance

def completions : List Block → Counts A → ℕ
  | [], h => terminal h
  | b :: bs, h => ∑ k : Alloc h b (remaining bs) bs.isEmpty,
      multiplicity h (digits k) * completions bs (nextHist h (digits k) b.L)

theorem card_suffix (bs : List Block) (s : State n A) :
    Fintype.card (Suffix bs s) = completions bs (hist s) := by
  induction bs generalizing s with
  | nil =>
    exact (Fintype.card_congr (show Suffix [] s ≃ Fin (terminal (hist s)) from
      Equiv.refl _)).trans (Fintype.card_fin _)
  | cons b bs ih =>
    let e := splitStep s b (remaining bs) bs.isEmpty
    let f (v : StepSet s b (remaining bs) bs.isEmpty) := Suffix bs (advance s v.val b.L)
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
    (he : ∀ i, t (e i) = s i) (b : Block) (R : ℕ) (last : Bool) (v : StepSet s b R last) :
    StepSet t b R last :=
  ⟨v.val.map e.toEmbedding,(legal_iff_valid _ _).mpr (by
    rw [alloc_map e he,← hist_map e he]
    exact (legal_iff_valid _ _).mp v.property)⟩

def stepPerm {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) (b : Block) (R : ℕ) (last : Bool) :
    StepSet s b R last ≃ StepSet t b R last where
  toFun := mapStep e he b R last
  invFun := mapStep e.symm (fun i => by simp [← he]) b R last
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
    refine Equiv.sigmaCongr (stepPerm e he b (remaining bs) bs.isEmpty) (fun v => ih ?_)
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
    (∑ k : Alloc h b (remaining bs) bs.isEmpty, branch (multiplicity h (digits k))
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


/-- Empty suffixes here have already consumed any final constraint. -/
def Fits (s : State n A) (bs : List Block) (ss : Columns n) :=
  Groups.Fits (base s) bs ss ∧ ∀ S, ss.getLast? = some S → Forced s S

theorem fits_cons (s : State n A) (b : Block) (bs : List Block)
    (S : Finset (Fin n)) (ss : Columns n) :
    Fits s (b::bs) (S::ss) ↔ Legal s S b.C b.D b.L (remaining bs) bs.isEmpty ∧
      Fits (advance s S b.L) bs ss := by
  have hb : base (advance s S b.L) = Groups.advance (base s) S b.L := rfl
  rw [Fits, Groups.fits_cons, Legal, Fits, hb]
  have hf : Forced (advance s S b.L) = Forced s := rfl
  rw [hf]
  cases bs <;> cases ss <;>
    simp [Groups.Fits, Groups.totals, List.getLast?_cons] <;> tauto

theorem column_spec (bs : List Block) (s : State n A) (ss : Columns n) :
    Fits s bs ss ↔ ∃! v, columns bs s v = ss := by
  induction bs generalizing s ss with
  | nil =>
    cases ss with
    | nil =>
      have h : Fits s [] [] ↔ terminal (hist s) = 1 := by
        rw [terminal_iff]
        simp [Fits,Groups.Fits,Groups.totals,Groups.scoreAt,base,eq_comm]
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
    | cons S ss => simp [Fits,Groups.Fits,Groups.totals,columns]
  | cons b bs ih =>
    cases ss with
    | nil => simp [Fits,Groups.Fits,Groups.totals,columns]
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
    exact ⟨⟨trivial,fun i => ((terminal_iff s).mp he i).symm⟩,fun _ h => nomatch h⟩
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

theorem zero_branch (w f : ℕ) : branch w 0 f = 0 := by simp [branch]

theorem singleton (s : State n A) (b : Block) (S : Finset (Fin n)) :
    Fits s [b] [S] ↔ Groups.Fits (base s) [b] [S] ∧ Forced s S := by
  simp [Fits]

/-- The guard belongs only at entry. It also handles zero labelled rows
where the tag function cannot distinguish an explicit empty pin. -/
def pinTags (pin : Option (Finset (Fin n))) : Tags n :=
  fun i => pin.map (fun S => decide (i ∈ S))

theorem forced_pin (s : Groups.State n A) (p S : Finset (Fin n)) :
    Forced (tagged s (pinTags (some p))) S ↔ S = p := by
  constructor
  · intro h
    ext i
    simpa using h i (decide (i ∈ p)) rfl
  · rintro rfl i b h
    exact Option.some.inj h

def entryCount (pin : Option (Finset (Fin n))) (bs : List Block) (u : Groups.State n A) :=
  let s := tagged u (pinTags pin)
  if bs.isEmpty && pin.isSome then 0 else completions bs (hist s)

theorem empty_pin (pin : Finset (Fin n)) (s : Groups.State n A) :
    entryCount (some pin) [] s = 0 := rfl

theorem empty_free (s : Groups.State n A) :
    entryCount none [] s = 1 ↔ ∀ i, (s i).1.val = 0 := terminal_iff (tagged s (pinTags none))

instance fitsFinite (bs : List Block) (s : State n A) :
    Fintype {ss : Columns n // Fits s bs ss} :=
  Fintype.ofEquiv _ (columnEquiv bs s)

theorem card_fits (bs : List Block) (s : State n A) :
    Fintype.card {ss : Columns n // Fits s bs ss} = completions bs (hist s) := by
  rw [← card_suffix]
  exact Fintype.card_congr (columnEquiv bs s).symm

def restrictEquiv (bs : List Block) (s : State n A) :
    Suffix bs s ≃ {v : Groups.Suffix bs (base s) //
      ∀ S, (Groups.columns bs (base s) v).getLast? = some S → Forced s S} := by
  let e := Groups.columnEquiv bs (base s)
  let f : {v : Groups.Suffix bs (base s) //
      ∀ S, (Groups.columns bs (base s) v).getLast? = some S → Forced s S} ≃
      {ss : Columns n // Fits s bs ss} :=
    { toFun := fun v => ⟨(e v.val).val, (e v.val).property, v.property⟩
      invFun := fun ss =>
        let u : {u // Groups.Fits (base s) bs u} := ⟨ss.val,ss.property.1⟩
        ⟨e.symm u, by
          change ∀ S, (e (e.symm u)).val.getLast? = some S → Forced s S
          rw [e.apply_symm_apply]
          exact ss.property.2⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun ss => Subtype.ext (congrArg (fun u : {u // Groups.Fits (base s) bs u} => u.val)
        (e.apply_symm_apply ⟨ss.val,ss.property.1⟩)) }
  exact (columnEquiv bs s).trans f.symm

theorem all_none (bs : List Block) (u : Groups.State n A) :
    completions bs (hist (tagged u (fun _ => none))) =
      Groups.completions bs (Groups.hist u) := by
  let s := tagged u (fun _ => none)
  rw [← card_suffix,← Groups.card_suffix]
  let f : Suffix bs s ≃ Groups.Suffix bs u :=
    (restrictEquiv bs s).trans
      { toFun := Subtype.val
        invFun := fun v => ⟨v,fun _ _ _ _ h => nomatch h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact Fintype.card_congr f

theorem uniform_fits (bs : List Block) (s : State n A) (v : {ss // Fits s bs ss}) :
    probability bs s ((columnEquiv bs s).symm v) =
      1 / (completions bs (hist s) : ℚ) := uniform _ _ _

/-- The tagged relabelling is transported back to ordinary suffixes
restricted to the permitted final columns. -/
def restrictedRelabel (bs : List Block) {s t : State n A} (e : Equiv.Perm (Fin n))
    (he : ∀ i, t (e i) = s i) :
    {v : Groups.Suffix bs (base s) //
      ∀ S, (Groups.columns bs (base s) v).getLast? = some S → Forced s S} ≃
    {v : Groups.Suffix bs (base t) //
      ∀ S, (Groups.columns bs (base t) v).getLast? = some S → Forced t S} :=
  (restrictEquiv bs s).symm.trans ((relabel bs e he).trans (restrictEquiv bs t))

theorem pinned_fits (u : Groups.State n A) (p : Finset (Fin n))
    (bs : List Block) (ss : Columns n) (hne : ss ≠ []) :
    Fits (tagged u (pinTags (some p))) bs ss ↔
      Groups.Fits u bs ss ∧ ss.getLast? = some p := by
  rw [Fits, List.getLast?_eq_getLast_of_ne_nil hne]
  simp only [forced_pin, Option.some.injEq, forall_eq']
  rfl

theorem free_fits (u : Groups.State n A) (bs : List Block) (ss : Columns n) :
    Fits (tagged u (pinTags none)) bs ss ↔ Groups.Fits u bs ss :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ _ _ _ e => nomatch e⟩⟩

end TemporalFiber.TaggedGroups
