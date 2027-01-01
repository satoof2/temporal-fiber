module
public import TemporalFiber.Reversals

@[expose] public section
noncomputable section
namespace TemporalFiber.JointReversals
open Finset Polynomial Groups Windows
open Reversals (flips change out remember history history_eq)
open scoped Classical
variable {n A : ℕ}

abbrev Poly := Polynomial ℕ[X]
abbrev Pair := Bool → ℕ
def mono (r : Pair) : Poly := C (X ^ r true) * X ^ r false
def gen {ι : Type*} [Fintype ι] (r : ι → Pair) := ∑ i, mono (r i)
theorem mono_add (a b : Pair) : mono (a+b) = mono a * mono b := by
  simp only [mono, Pi.add_apply, pow_add, map_mul]
  rw [mul_mul_mul_comm (C (X ^ a true) : Poly)]

def column (s : State n A) (i : Fin n) := (s i).2
def hits (c : Fin n → Bool) (V : Finset (Fin n)) : Pair :=
  fun d => #(V.filter fun i => c i = d)
def step (s : State n A) (S U : Finset (Fin n)) :=
  hits (column s) (flips s S ∩ U)
def part (d : Bool) (a : ℕ) : Pair := fun b => if d = b then a else 0

theorem split_step (s : State n A) (S U : Finset (Fin n)) :
    step s S U = ∑ g, part g.2 #(change s g (chosen s S g) ∩ chosen s U g) := by
  funext d
  unfold step hits
  rw [← Reversals.partition s, Finset.sum_apply]
  apply sum_congr rfl
  intro g _
  unfold part
  split
  next hd =>
    congr 1
    ext i
    by_cases hi : s i = g
    · cases hg : g.2 <;> simp [chosen,flips,change,members,column,hi,← hd,hg]
    · simp [chosen,hi]
  next hd =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    have hh := (mem_filter.mp hm).2
    exact hd (he ▸ hh : g.2 = d)

def liftBit (d : Bool) : ℕ[X] →+* Poly :=
  eval₂RingHom (Nat.castRingHom Poly) (if d then (C X : Poly) else (X : Poly))

theorem lift_pow (d : Bool) (a : ℕ) :
    liftBit d (X ^ a) = mono (part d a) := by
  rw [map_pow]
  cases d <;> simp [liftBit, mono, part, ← map_pow]

def factor (h k u : Counts A) : Poly :=
  ∏ g, liftBit g.2 (B (h g) (u g) (out h k g))

theorem mono_sum {ι : Type} (I : Finset ι) (f : ι → Pair) :
    mono (∑ i ∈ I, f i) = ∏ i ∈ I, mono (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [mono]
  | insert i I hi ih => rw [sum_insert hi,prod_insert hi,mono_add,ih]

theorem extension (s : State n A) (U : Finset (Fin n)) (k : Counts A)
    (hk : ∀ g, k g ≤ hist s g) :
    gen (fun v : Realizations s k => step s v.val U) =
      factor (hist s) k (allocation s U) := by
  let f := fun g (t : ↥((members s g).powersetCard (k g))) =>
    mono (part g.2 #(change s g t.val ∩ chosen s U g))
  have he (g) : liftBit g.2 (B (hist s g) (allocation s U g) (out (hist s) k g)) =
      ∑ t, f g t := by
    unfold out
    rw [← Reversals.local_switch s g U (k g) (hk g),Reversals.gen,map_sum]
    simp only [lift_pow, f]
  unfold factor
  simp_rw [he]
  rw [Fintype.prod_sum f,← Equiv.sum_comp (choiceEquiv s k)]
  unfold gen
  apply sum_congr rfl
  intro v _
  dsimp only
  rw [split_step, mono_sum]
  rfl

/-- Count the intersection before resetting the history on a long block. -/
def reversals : (bs : List Block) → (s : State n A) → Bool → Finset (Fin n) →
    Suffix bs s → Pair
  | [], _, _, _, _ => 0
  | b::bs, s, past, U, v =>
    let V := flips s v.1.val
    step s v.1.val U + reversals bs (advance s v.1.val b.L) true (remember past b.L V) v.2

/-- Backward evaluation of the arc-pair products. Zero-completion branches
may be included because their entire suffix polynomial is zero. -/
def dp : List Block → Bool → Counts A → Counts A → Poly
  | [], _, h, _ => C (C (terminal h))
  | b::bs, past, h, u =>
    ∑ k : Alloc h b (remaining bs), factor h (digits k) u *
      dp bs true (nextHist h (digits k) b.L) (history past b.L h (digits k))

theorem factor_first (s : State n A) (k : Counts A) (hk : ∀ g, k g ≤ hist s g) :
    factor (hist s) k (allocation s ∅) = C (C (multiplicity (hist s) k)) := by
  rw [← extension s ∅ k hk]
  simp [gen,step,hits,mono,card_realizations]

theorem gen_step (b : Block) (bs : List Block) (s : State n A)
    (past : Bool) (U : Finset (Fin n)) :
    gen (reversals (b::bs) s past U) =
    ∑ v : StepSet s b (remaining bs), mono (step s v.val U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val))) := by
  let f (v : StepSet s b (remaining bs)) := Suffix bs (advance s v.val b.L)
  let e : (Σ v, f v) ≃ Suffix (b::bs) s := Equiv.refl _
  unfold gen
  rw [← Equiv.sum_comp e,Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← mono_add]
  rfl

theorem dp_correct (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n)) :
    dp bs past (hist s) (allocation s U) = gen (reversals bs s past U) := by
  induction bs generalizing s past U with
  | nil =>
    simp [dp,gen,mono,reversals,card_suffix,completions]
  | cons b bs ih =>
    rw [gen_step,dp]
    let e := splitStep s b (remaining bs)
    let f (v : StepSet s b (remaining bs)) := mono (step s v.val U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val)))
    conv_rhs => rw [← Equiv.sum_comp e.symm f,Fintype.sum_sigma]
    apply sum_congr rfl
    intro k _
    rw [← extension s U (digits k) k.property.2.1,gen,sum_mul]
    apply sum_congr rfl
    intro v _
    change _ = mono (step s v.val U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val)))
    rw [← ih,history_eq,hist_advance,v.property]

theorem first_arc (b : Block) (bs : List Block) (s : State n A) :
    dp (b::bs) false (hist s) (allocation s ∅) =
      ∑ k : Alloc (hist s) b (remaining bs), C (C (multiplicity (hist s) (digits k))) *
        dp bs true (nextHist (hist s) (digits k) b.L) (fun _ => 0) := by
  rw [dp]
  apply sum_congr rfl
  intro k _
  rw [factor_first s (digits k) k.property.2.1]
  simp [history]

theorem coeff_gen {ι : Type*} [Fintype ι] (r : ι → Pair) (a c : ℕ) :
    ((gen r).coeff c).coeff a = #{i | r i true = a ∧ r i false = c} := by
  simp only [gen,mono,finsetSum_coeff,coeff_C_mul_X_pow,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : r i false = c <;> simp [h, Ne.symm, coeff_X_pow, eq_comm]

theorem diagonal_count (bs : List Block) (s : State n A) (past : Bool)
    (U : Finset (Fin n)) (v : Suffix bs s) :
    reversals bs s past U v true + reversals bs s past U v false =
      Reversals.reversals bs s past U v := by
  induction bs generalizing s past U with
  | nil => rfl
  | cons b bs ih =>
    have ht := ih (advance s v.1.val b.L) true (remember past b.L (flips s v.1.val)) v.2
    have he : step s v.1.val U true + step s v.1.val U false = #(flips s v.1.val ∩ U) := by
      simpa [step,hits] using card_filter_add_card_filter_not
        (s := flips s v.1.val ∩ U) (fun i => column s i = true)
    simp only [reversals, Reversals.reversals, Pi.add_apply]
    omega

theorem diagonal (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n)) :
    (dp bs past (hist s) (allocation s U)).eval X =
      Reversals.dp bs past (hist s) (allocation s U) := by
  rw [dp_correct,Reversals.dp_correct]
  simp only [gen,Reversals.gen,mono,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    ← pow_add,diagonal_count]

def expand : (bs : List Block) → (s : State n A) → Suffix bs s → List (Fin n → Bool)
  | [], _, _ => []
  | b::bs, s, v =>
    let t := advance s v.1.val b.L
    List.replicate b.L (column t) ++ expand bs t v.2

def diff (a b : Fin n → Bool) := univ.filter fun i => a i ≠ b i

/-- U records differences entering the center column c. -/
def windows (c : Fin n → Bool) (past : Bool) (U : Finset (Fin n)) :
    List (Fin n → Bool) → Pair
  | [] => 0
  | d::ds => hits c (diff c d ∩ U) +
      windows d true (if past then diff c d else ∅) ds

theorem triple (a b c : Fin n → Bool) (d : Bool) :
    hits b (diff b c ∩ diff a b) d =
      #{i | a i = !d ∧ b i = d ∧ c i = !d} := by
  unfold hits
  congr 1
  ext i
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases d <;>
    simp [diff,ha,hb,hc]

theorem blanks (c : Fin n → Bool) (U : Finset (Fin n)) (r : ℕ)
    (ds : List (Fin n → Bool)) :
    windows c true U (List.replicate (r+1) c ++ ds) = windows c true ∅ ds := by
  have he : diff c c = ∅ := by simp [diff]
  have hz : hits c ∅ = 0 := by funext d; simp [hits]
  induction r generalizing U with
  | zero => simp [windows,he,hz]
  | succ r ih => rw [List.replicate_succ,List.cons_append,windows,ih]; simp [he,hz]

theorem windows_eq (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n))
    (v : Suffix bs s) (hl : ∀ b ∈ bs, 0 < b.L) :
    windows (column s) past U (expand bs s v) = reversals bs s past U v := by
  induction bs generalizing s past U with
  | nil => rfl
  | cons b bs ih =>
    have hb := hl b (by simp)
    have ht := ih (advance s v.1.val b.L) true (remember past b.L (flips s v.1.val))
      v.2 (fun c hc => hl c (by simp [hc]))
    have he : diff (column s) (column (advance s v.1.val b.L)) = flips s v.1.val := rfl
    have hr : List.replicate b.L (column (advance s v.1.val b.L)) =
        column (advance s v.1.val b.L) ::
          List.replicate (b.L-1) (column (advance s v.1.val b.L)) := by
      conv_lhs => arg 1; rw [show b.L = b.L-1+1 by omega]
      rw [List.replicate_succ]
    simp only [expand,hr,List.cons_append,windows,he,reversals,step]
    rw [← ht]
    by_cases h : b.L = 1
    · simp [remember,h]
    · rw [show b.L-1 = b.L-2+1 by omega, blanks]
      simp [remember,h]

def counts (bs : List Block) (s : State n A) (v : Suffix bs s) :=
  windows (column s) false ∅ (expand bs s v)

theorem distribution (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) :
    dp bs false (hist s) (allocation s ∅) = gen (counts bs s) := by
  rw [dp_correct]
  exact congrArg gen (funext fun v => (windows_eq bs s false ∅ v hl).symm)

theorem coefficient (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) (a c : ℕ) :
    ((dp bs false (hist s) (allocation s ∅)).coeff c).coeff a =
      #{v : Suffix bs s | counts bs s v true = a ∧ counts bs s v false = c} := by
  rw [distribution bs s hl, coeff_gen]

theorem merge (bs : List Block) (s t : State n A) (past : Bool) (U V : Finset (Fin n))
    (hh : hist s = hist t) (hu : allocation s U = allocation t V) :
    gen (reversals bs s past U) = gen (reversals bs t past V) := by
  rw [← dp_correct,← dp_correct,hh,hu]

theorem forward {ι : Type*} [Fintype ι] (s : ι → State n A)
    (U : ι → Finset (Fin n)) (r : ι → Pair) (h k u : Counts A)
    (hs : ∀ i, hist (s i) = h) (hu : ∀ i, allocation (s i) (U i) = u)
    (hk : ∀ g, k g ≤ h g) :
    (∑ i, ∑ v : Realizations (s i) k, mono (r i + step (s i) v.val (U i))) =
      gen r * factor h k u := by
  rw [gen, sum_mul]
  apply sum_congr rfl
  intro i _
  have he := extension (s i) (U i) k (by rw [hs]; exact hk)
  rw [hs,hu] at he
  rw [← he,gen,mul_sum]
  simp only [mono_add]

end TemporalFiber.JointReversals
