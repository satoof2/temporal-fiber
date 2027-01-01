module
public import TemporalFiber.LiveForward

@[expose] public section
noncomputable section
namespace TemporalFiber.LivePropagation
open Finset Groups Polynomial
open scoped Classical

variable {A n : ℕ} {R : Type} [CommSemiring R]

abbrev Key (A : ℕ) := Counts A × Counts A
abbrev Factor (A : ℕ) (R : Type) := Counts A → Counts A → Counts A → R

structure Layer (A : ℕ) (R : Type) where
  keys : Finset (Key A)
  mass : Key A → R

variable (F : Factor A R)

def weight (past : Bool) (x : Key A) (k : Counts A) : R :=
  if past then F x.1 k x.2 else ↑(multiplicity x.1 k)

def target (past : Bool) (b : Block) (x : Key A) (k : Counts A) : Key A :=
  (nextHist x.1 k b.L, Reversals.history past b.L x.1 k)

abbrev Arc (A : ℕ) (b : Block) (bs : List Block) :=
  Σ x : Key A, Alloc x.1 b (remaining bs)

def dest (past : Bool) {b : Block} {bs : List Block} (e : Arc A b bs) :=
  target past b e.1 (digits e.2)

def arcs (_past : Bool) (b : Block) (bs : List Block) (l : Layer A R) :
    Finset (Arc A b bs) :=
  l.keys.sigma fun x => univ.filter fun k : Alloc x.1 b (remaining bs) =>
    0 < completions bs (nextHist x.1 (digits k) b.L)

/-- Multiplicity is charged only on the first arc. Later factors already
count labelled choices. Incoming messages with the same (hist,u) are added. -/
def push (past : Bool) (b : Block) (bs : List Block) (l : Layer A R) : Layer A R :=
  let es := arcs past b bs l
  ⟨es.image (dest past), fun y => ∑ e ∈ es with dest past e = y,
    l.mass e.1 * weight F past e.1 (digits e.2)⟩

def run : List Block → Bool → Layer A R → Layer A R
  | [], _, l => l
  | b :: bs, past, l => run bs true (push F past b bs l)

def value : List Block → Bool → Key A → R
  | [], _, x => ↑(terminal x.1)
  | b :: bs, past, x => ∑ k : Alloc x.1 b (remaining bs),
      weight F past x (digits k) * value bs true (target past b x (digits k))

theorem dead (bs : List Block) (past : Bool) (x : Key A)
    (h : completions bs x.1 = 0) : value F bs past x = 0 := by
  induction bs generalizing x past with
  | nil => simp [value,show terminal x.1 = 0 from h]
  | cons b bs ih =>
    rw [completions,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
    rw [value]
    apply sum_eq_zero
    intro k hk
    have hp : multiplicity x.1 (digits k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun g _ => (Nat.choose_pos (k.property.2.1 g)).ne'
    have hz := (Nat.mul_eq_zero.mp (h k hk)).resolve_left hp
    rw [ih true (target past b x (digits k)) hz,mul_zero]

def pairing (l : Layer A R) (f : Key A → R) := ∑ x ∈ l.keys, l.mass x * f x

theorem merge (past : Bool) (b : Block) (bs : List Block) (l : Layer A R)
    (f : Key A → R) :
    pairing (push F past b bs l) f =
      ∑ e ∈ arcs past b bs l, l.mass e.1 * weight F past e.1 (digits e.2) * f (dest past e) := by
  unfold pairing push
  dsimp only
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := dest past)
    (t := (arcs past b bs l).image (dest past)) (fun _ h => mem_image_of_mem _ h) _)
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]

theorem invariant (past : Bool) (b : Block) (bs : List Block) (l : Layer A R) :
    pairing (push F past b bs l) (value F bs true) =
      pairing l (value F (b::bs) past) := by
  rw [merge,arcs,sum_sigma,pairing]
  apply sum_congr rfl
  intro x _
  rw [value,mul_sum,sum_filter]
  apply sum_congr rfl
  intro k _
  dsimp only [dest]
  split
  · rw [mul_assoc]
  · next h =>
    have hz : completions bs (target past b x (digits k)).1 = 0 :=
      Nat.eq_zero_of_not_pos h
    rw [dead F bs true _ hz,mul_zero,mul_zero]

theorem propagate (bs : List Block) (past : Bool) (l : Layer A R) :
    pairing (run F bs past l) (value F [] true) = pairing l (value F bs past) := by
  induction bs generalizing past l with
  | nil => rfl
  | cons b bs ih => rw [run,ih,invariant]

def seed (bs : List Block) (s : State n A) : Layer A R :=
  ⟨if 0 < completions bs (hist s) then {(hist s, allocation s ∅)} else ∅,fun _ => 1⟩

def forward (bs : List Block) (s : State n A) :=
  run F bs false (seed bs s)

theorem live_run (bs : List Block) (past : Bool) (l : Layer A R)
    (hl : ∀ x ∈ l.keys, 0 < completions bs x.1) :
    ∀ x ∈ (run F bs past l).keys, terminal x.1 = 1 := by
  induction bs generalizing past l with
  | nil =>
    intro x hx
    have h := hl x hx
    rw [completions,terminal] at h
    unfold terminal
    split
    · rfl
    · next he => rw [ite_eq_right he] at h; omega
  | cons b bs ih =>
    rw [run]
    apply ih
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (mem_sigma.mp he).2).2

theorem result (bs : List Block) (s : State n A) :
    ∑ x ∈ (forward F bs s).keys, (forward F bs s).mass x =
    value F bs false (hist s,allocation s ∅) := by
  have hl : ∀ x ∈ (seed (R := R) bs s).keys, 0 < completions bs x.1 := by
    intro x hx
    simp only [seed] at hx
    split at hx
    · rwa [mem_singleton.mp hx]
    · simp at hx
  have h := live_run F bs false _ hl
  unfold forward
  calc
    _ = pairing (run F bs false (seed bs s)) (value F [] true) := by
      apply sum_congr rfl
      intro x hx
      rw [value,h x hx,Nat.cast_one,mul_one]
    _ = _ := by
      rw [propagate,pairing]
      by_cases hp : 0 < completions bs (hist s)
      · simp [seed,hp]
      · rw [dead F bs false _ (Nat.eq_zero_of_not_pos hp)]
        simp [seed,hp]

theorem uni_tail (bs : List Block) (x : Key A) :
    value Reversals.factor bs true x = Reversals.dp bs true x.1 x.2 := by
  induction bs generalizing x with
  | nil => simp [value,Reversals.dp]
  | cons b bs ih =>
    rw [value,Reversals.dp]
    apply sum_congr rfl
    intro k _
    rw [ih]
    rfl

theorem joint_tail (bs : List Block) (x : Key A) :
    value JointReversals.factor bs true x = JointReversals.dp bs true x.1 x.2 := by
  induction bs generalizing x with
  | nil => simp [value,JointReversals.dp]
  | cons b bs ih =>
    rw [value,JointReversals.dp]
    apply sum_congr rfl
    intro k _
    rw [ih]
    rfl

theorem uni (bs : List Block) (s : State n A) :
    ∑ x ∈ (forward Reversals.factor bs s).keys, (forward Reversals.factor bs s).mass x =
      Reversals.gen (Reversals.reversals bs s false ∅) := by
  rw [result,← Reversals.dp_correct]
  cases bs with
  | nil => simp [value,Reversals.dp]
  | cons b bs =>
    rw [value,Reversals.first_arc]
    apply sum_congr rfl
    intro k _
    rw [uni_tail]
    simp [weight,target,Reversals.history]

theorem joint (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) :
    ∑ x ∈ (forward JointReversals.factor bs s).keys,
      (forward JointReversals.factor bs s).mass x =
      JointReversals.gen (JointReversals.counts bs s) := by
  rw [result,← JointReversals.distribution bs s hl]
  cases bs with
  | nil => simp [value,JointReversals.dp]
  | cons b bs =>
    rw [value,JointReversals.first_arc]
    apply sum_congr rfl
    intro k _
    rw [joint_tail]
    simp [weight,target,Reversals.history]

theorem windows (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) :
    ∑ x ∈ (forward Reversals.factor bs s).keys, (forward Reversals.factor bs s).mass x =
      Reversals.gen (fun v => Reversals.windows ∅ (Reversals.boundaries bs s false v)) := by
  rw [uni]
  exact congrArg Reversals.gen (funext fun v =>
    (Reversals.windows_eq bs s false ∅ v hl (fun _ => rfl)).symm)

def key (s : State n A) (U : Finset (Fin n)) : Key A := (hist s,allocation s U)

omit [CommSemiring R] in
/-- Every outgoing allocation can be realized from every labelled
representative of its source. The target retains only the new history. -/
theorem realize_arc (past : Bool) (b : Block) (bs : List Block)
    (l : Layer A R) (e : Arc A b bs) (he : e ∈ arcs past b bs l)
    (s : State n A) (U : Finset (Fin n)) (hs : key s U = e.1) :
    ∃ v : StepSet s b (remaining bs),
      allocation s v.val = digits e.2 ∧
      key (advance s v.val b.L) (Reversals.remember past b.L (Reversals.flips s v.val)) =
        dest past e ∧ Nonempty (Suffix bs (advance s v.val b.L)) := by
  have hh : hist s = e.1.1 := congrArg Prod.fst hs
  obtain ⟨S,hS⟩ := exists_choice s (digits e.2) (by rw [hh]; exact e.2.property.2.1)
  have legal : Legal s S b.C b.D b.L (remaining bs) := by
    apply (legal_iff_valid s S).mpr
    rw [hS,hh]
    exact e.2.property
  refine ⟨⟨S,legal⟩,hS,?_,?_⟩
  · change key (advance s S b.L) (Reversals.remember past b.L (Reversals.flips s S)) = _
    rw [key,hist_advance,Reversals.history_eq,hS,hh]
    rfl
  · rw [← Fintype.card_pos_iff,card_suffix,hist_advance]
    change 0 < completions bs (nextHist (hist s) (allocation s S) b.L)
    rw [hS,hh]
    exact (mem_filter.mp (mem_sigma.mp he).2).2

omit [CommSemiring R] in
theorem push_iff (past : Bool) (b : Block) (bs : List Block)
    (l : Layer A R) (y : Key A) :
    (∃ e ∈ arcs past b bs l, dest past e = y) ↔
    ∃ x ∈ l.keys, ∃ k : Alloc x.1 b (remaining bs),
      target past b x (digits k) = y ∧ 0 < completions bs y.1 := by
  constructor
  · rintro ⟨⟨x,k⟩,he,rfl⟩
    exact ⟨x,(mem_sigma.mp he).1,k,rfl,(mem_filter.mp (mem_sigma.mp he).2).2⟩
  · rintro ⟨x,hx,k,rfl,hk⟩
    exact ⟨⟨x,k⟩,mem_sigma.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,hk⟩⟩,rfl⟩

/-- Stop after any number of blocks, keeping the capacity of the
unprocessed tail in each legality test. -/
def through (tail : List Block) : List Block → Bool → Layer A R → Layer A R
  | [], _, l => l
  | b :: bs, past, l => through tail bs true (push F past b (bs ++ tail) l)

theorem split_run (tail bs : List Block) (past : Bool) (l : Layer A R) :
    run F (bs ++ tail) past l =
      run F tail (past || !bs.isEmpty) (through F tail bs past l) := by
  induction bs generalizing past l with
  | nil => cases past <;> rfl
  | cons b bs ih =>
    rw [List.cons_append,run,ih,through]
    cases past <;> rfl

theorem layer_invariant (tail bs : List Block) (past : Bool) (l : Layer A R) :
    pairing (through F tail bs past l) (value F tail (past || !bs.isEmpty)) =
      pairing l (value F (bs ++ tail) past) := by
  rw [← propagate,← split_run,propagate]

/-- The key obtained from a labelled solution after processing the
specified prefix of blocks, including the reset at long blocks. -/
def visit (tail : List Block) : (bs : List Block) → (s : State n A) →
    Bool → Finset (Fin n) → Suffix (bs ++ tail) s → Key A
  | [], s, _, U, _ => key s U
  | b::bs, s, past, _, v =>
    visit tail bs (advance s v.1.val b.L) true
      (Reversals.remember past b.L (Reversals.flips s v.1.val)) v.2

theorem reachable (tail bs : List Block) (past : Bool) (l : Layer A R)
    (y : Key A) (hy : y ∈ (through F tail bs past l).keys) :
    ∃ x ∈ l.keys, ∀ (s : State n A) U, key s U = x →
      Nonempty (Suffix (bs ++ tail) s) →
      ∃ v : Suffix (bs ++ tail) s, visit tail bs s past U v = y := by
  induction bs generalizing past l with
  | nil =>
    exact ⟨y,hy,fun _ _ h ⟨v⟩ => ⟨v,h⟩⟩
  | cons b bs ih =>
    obtain ⟨x,hx,h⟩ := ih true (push F past b (bs ++ tail) l) hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    refine ⟨e.1,(mem_sigma.mp he).1,?_⟩
    intro s U hs _
    obtain ⟨v,_,hv,hc⟩ := realize_arc past b _ l e he s U hs
    obtain ⟨w,hw⟩ := h _ _ hv hc
    exact ⟨⟨v,w⟩,hw⟩

theorem layer_witness (tail bs : List Block) (s : State n A) (y : Key A)
    (hy : y ∈ (through F tail bs false (seed (bs ++ tail) s)).keys) :
    ∃ v : Suffix (bs ++ tail) s, visit tail bs s false ∅ v = y := by
  obtain ⟨x,hx,h⟩ := reachable F tail bs false _ y hy
  simp only [seed] at hx
  split at hx
  · next hp =>
    apply h s ∅ (mem_singleton.mp hx).symm
    rw [← Fintype.card_pos_iff,card_suffix]
    exact hp
  · simp at hx

theorem visit_mem (tail bs : List Block) (past : Bool) (l : Layer A R)
    (s : State n A) (U : Finset (Fin n)) (h : key s U ∈ l.keys)
    (v : Suffix (bs ++ tail) s) :
    visit tail bs s past U v ∈ (through F tail bs past l).keys := by
  induction bs generalizing past l s U with
  | nil => exact h
  | cons b bs ih =>
    rw [through,visit]
    apply ih
    apply mem_image.mpr
    apply (push_iff past b (bs ++ tail) l _).mpr
    let k := (splitStep s b (remaining (bs ++ tail)) v.1).1
    refine ⟨key s U,h,k,?_,?_⟩
    · simp only [key,hist_advance,Reversals.history_eq]
      rfl
    · exact suffix_pos v.2

theorem layer_exact (tail bs : List Block) (s : State n A) (y : Key A) :
    y ∈ (through F tail bs false (seed (bs ++ tail) s)).keys ↔
      ∃ v : Suffix (bs ++ tail) s, visit tail bs s false ∅ v = y := by
  refine ⟨layer_witness F tail bs s y,?_⟩
  rintro ⟨v,rfl⟩
  apply visit_mem
  simp [seed,suffix_pos v,key]

end TemporalFiber.LivePropagation
