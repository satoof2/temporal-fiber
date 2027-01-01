module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import TemporalFiber.RowDP
public import TemporalFiber.DecodeCost
public import TemporalFiber.UniformCost

@[expose] public section
namespace TemporalFiber.PrefixDecode
noncomputable section
open RowDP DecodeCost
open scoped Classical
variable {α β F : Type} {P : α → Prop} {Q : β → Prop} {n T t : ℕ}

abbrev Bits := List Bool
abbrev Query := Bits → ℕ

def child (q : Query) (b : Bool) : Query := fun p => q (b :: p)

def decode : ℕ → Query → ℕ → Bits
  | 0, _, _ => []
  | h+1, q, i =>
    let a := q [false]
    if i < a then false :: decode h (child q false) i
    else true :: decode h (child q true) (i-a)

def usage (c : Budget) : ℕ → Query → ℕ → Usage
  | 0, _, _ => ⟨0,0,0⟩
  | h+1, q, i =>
    let a := q [false]
    if i < a then charge c false (usage c h (child q false) i)
    else charge c true (usage c h (child q true) (i-a))

theorem usage_fits (c : Budget) (h : ℕ) (q : Query) (i : ℕ) :
    Fits c h (usage c h q i) := by
  induction h generalizing q i with
  | zero => simp [usage, Fits]
  | succ h ih =>
    rw [usage]; dsimp only
    split <;> exact (ih _ _).next _

def counts (r : Ranked P) (f : α → Bits) : Query := fun p =>
  ∑ i : Fin r.count, if p <+: f (r.decode i).val then 1 else 0

theorem counts_actual [Fintype {x // P x}] (r : Ranked P) (f : α → Bits) (p : Bits) :
    counts r f p = (Finset.univ.filter fun x : {x // P x} => p <+: f x.val).card := by
  unfold counts
  rw [Equiv.sum_comp r.decode (fun x => if p <+: f x.val then 1 else (0 : ℕ))]
  simp

@[simp] theorem root (r : Ranked P) (f : α → Bits) : counts r f [] = r.count := by
  simp [counts]

def Correct (h : ℕ) (r : Ranked P) (f : α → Bits) :=
  ∀ i : Fin r.count, decode h (counts r f) i.val = f (r.decode i).val

theorem transfer {h : ℕ} (e : α ≃ β) (s : ∀ x, P x ↔ Q (e x))
    (r : Ranked P) (f : α → Bits) (g : β → Bits) (he : ∀ x, g (e x) = f x)
    (hr : Correct h r f) : Correct h (transport e s r) g := by
  have hc : counts (transport e s r) g = counts r f := by
    funext p
    change (∑ i : Fin r.count, if p <+: g (e (r.decode i).val) then 1 else 0) = _
    simp only [he, counts]
  intro i
  rw [hc]
  exact (hr i).trans (he _).symm

section
variable (e : Bool × α ≃ β) (r : ∀ b, Ranked (fun x => Q (e (b,x))))
    (f : α → Bits) (g : β → Bits) (he : ∀ b x, g (e (b,x)) = b :: f x)
def join (_r : ∀ b, Ranked (fun x => Q (e (b,x)))) :
    {x // Q (e (false,x))} ⊕ {x // Q (e (true,x))} → β :=
  let j := (Equiv.boolProdEquivSum α).symm.trans e
  fun z => (((Equiv.subtypeSum (p := fun x => Q (j x))).symm.trans
    (Equiv.subtypeEquivOfSubtype j)) z).val

include he

theorem children (b : Bool) : child (counts (fork Q e r) g) b = counts (r b) f := by
  funext p
  unfold child counts
  let j : Fin (r false).count ⊕ Fin (r true).count ≃ Fin (fork Q e r).count :=
    finSumFinEquiv
  refine (Equiv.sum_comp j (fun i => if b :: p <+: g ((fork Q e r).decode i).val
    then 1 else (0 : ℕ))).symm.trans ?_
  rw [Fintype.sum_sum_type]
  have hl (i : Fin (r false).count) :
      g ((fork Q e r).decode (Fin.castAdd (r true).count i)).val =
        false :: f ((r false).decode i).val := by
    change g (join e r (branchRank (r false).decode (r true).decode (Fin.castAdd _ i))) = _
    rw [branchRank_left]
    exact he _ _
  have hr (i : Fin (r true).count) :
      g ((fork Q e r).decode (Fin.natAdd (r false).count i)).val =
        true :: f ((r true).decode i).val := by
    change g (join e r (branchRank (r false).decode (r true).decode (Fin.natAdd _ i))) = _
    rw [branchRank_right]
    exact he _ _
  have jl (i : Fin (r false).count) : j (.inl i) = Fin.castAdd (r true).count i := rfl
  have jr (i : Fin (r true).count) : j (.inr i) = Fin.natAdd (r false).count i := rfl
  cases b <;> simp [jl,jr,hl,hr]


theorem combine {h : ℕ} (ok : ∀ b, Correct h (r b) f) :
    Correct (h+1) (fork Q e r) g := by
  intro i
  have a : counts (fork Q e r) g [false] = (r false).count :=
    (congrFun (children e r f g he false) []).trans (root _ _)
  rw [decode]
  dsimp only
  rw [a, children e r f g he, children e r f g he]
  change _ = g (join e r (branchRank (r false).decode (r true).decode i))
  change Fin ((r false).count + (r true).count) at i
  rw [branchRank_apply]
  split
  · rename_i hi
    exact (congrArg (List.cons false) (ok false ⟨i.val,hi⟩)).trans (he _ _).symm
  · rename_i hi
    have hi' : i.val < (r false).count + (r true).count := i.isLt
    exact (congrArg (List.cons true) (ok true ⟨i.val - (r false).count,by omega⟩)).trans
      (he _ _).symm
end

def ranked : ∀ {t}, (S : Word t → Prop) → Ranked S
  | 0, P => leaf P
  | t+1, P => fork P (Fin.consEquiv (fun _ : Fin (t+1) => Bool))
      (fun b => ranked (fun w => P (Fin.cons b w)))

theorem ranked_correct (S : Word t → Prop) : Correct t (ranked S) List.ofFn := by
  induction t with
  | zero => intro i; simp [decode]
  | succ t ih =>
    rw [ranked]
    apply combine _ _ List.ofFn
    · intro b w; simp [List.ofFn_succ]
    · exact fun _ => ih _

def serial (X : Panel n T) : Bits := (List.ofFn fun i => List.ofFn (X i)).flatten

def more (f : α → Bits) (z : Word t × α) := List.ofFn z.1 ++ f z.2

theorem row_correct (C : α → F → ℕ)
    (next : ∀ a : F → ℕ, Ranked (fun x => P x ∧ ∀ f, C x f = a f))
    (f : α → Bits) (h : ℕ) (ok : ∀ a, Correct h (next a) f)
    (r : ℕ) (pin : Fin t → Bool → Prop) (d : Charge F t)
    (u : ℕ) (p : Option Bool) (a : F → ℕ) :
    Correct (h+t) (row P C next r pin d u p a) (more f) := by
  induction t generalizing u p a with
  | zero =>
    rw [row]
    split
    · apply transfer _ _ _ f _ _ (ok a)
      intro x; simp [more]
    · exact fun i => Fin.elim0 i
  | succ t ih =>
    rw [row, ← Nat.add_assoc]
    apply combine _ _ (more (t := t) f)
    · rintro b ⟨w,x⟩
      simp [more, prepend, List.ofFn_succ]
    intro b
    split
    · exact transfer _ _ _ _ _ (fun _ => rfl) (ih _ _ _ _ _)
    · exact fun i => Fin.elim0 i


theorem solve_correct (d : Charge F T) (r : Fin n → ℕ)
    (pins : Fin n → Fin T → Bool → Prop) (a : F → ℕ) :
    Correct (n*T) (solve d r pins a) serial := by
  induction n generalizing a with
  | zero => intro i; simp [serial,decode]
  | succ n ih =>
    rw [Nat.succ_mul, solve]
    apply transfer _ _ _ (more serial)
    · rintro ⟨w,X⟩; simp [serial, more, List.ofFn_succ]
    · exact row_correct _ _ _ _ (ih (tail r) (tail pins)) _ _ _ _ _ _

theorem direct_correct (M : Margins n T) (s : F → Cell T) (a : F → ℕ)
    (hs : Sufficient M s a) (pins : Fin n → Fin T → Bool → Prop) :
    Correct (n*T) (direct M s a hs pins) serial :=
  transfer (Equiv.refl _) _ _ serial serial (fun _ => rfl)
    (solve_correct (tick s) M.r pins a)

def query (S : Word t → Prop) : Query := fun p =>
  (Finset.univ.filter fun x : {x // S x} => p <+: List.ofFn x.val).card

theorem bijection (S : Word t → Prop) :
    ∃ e : Fin (query S []) ≃ {x // S x}, ∀ i,
      decode t (query S) i.val = List.ofFn (e i).val := by
  have h : query S = counts (ranked S) List.ofFn := funext fun p => (counts_actual _ _ p).symm
  rw [h,root]
  exact ⟨(ranked S).decode, ranked_correct S⟩

theorem empty_iff (S : Word t → Prop) : query S [] = 0 ↔ ¬ ∃ x, S x := by
  unfold query
  rw [← counts_actual (ranked S) List.ofFn [], root, Ranked.empty]

open UniformCost

variable [DecidableEq α]

def mass (e : Fin n ≃ α) (x : α) (k : ℕ) : ℝ :=
  (1 - accept n)^k * ((Finset.univ.filter fun w : Word (width n) =>
    (draw n (encode n w)).map e = some x).card / (capacity n : ℝ))

theorem one_draw (hn : 0 < n) (e : Fin n ≃ α) (x : α) :
    HasSum (mass e x) (1 / (n : ℝ)) := by
  by_cases h : 1 < n
  · have a := decoded h e x
    rw [(rank_uniform e hn x).1] at a
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at a
    exact a
  have : n = 1 := by omega
  subst n
  have ex : e 0 = x := by rw [← e.apply_symm_apply x]; exact congrArg e (Subsingleton.elim _ _)
  have hm : mass e x = fun k => if k = 0 then (1 : ℝ) else 0 := by
    funext k
    simp only [mass, singleton.2, Option.map_some, ex]
    simp [accept, capacity, singleton.1, zero_pow_eq, Word]
  rw [hm]
  simpa using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))


/-- Sum over the independent rejection counts, one coordinate per output. -/
theorem independent (hn : 0 < n) (e : Fin n ≃ α) (xs : Fin t → α) :
    HasSum (fun k : Fin t → ℕ => ∏ j, mass e (xs j) (k j)) ((1 / (n : ℝ))^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := one_draw hn e (xs 0)
    have b := ih (tail xs)
    have ab {ι : Type} {f : ι → ℝ} (hf : Summable f) : Summable (fun i => ‖f i‖) := by
      simpa only [Real.norm_eq_abs] using hf.abs
    have c := a.mul b (summable_mul_of_summable_norm (ab a.summable) (ab b.summable))
    apply (Fin.consEquiv (fun _ : Fin (t+1) => ℕ)).hasSum_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, tail, pow_succ'] using c

theorem no_third (event : Word t → Prop) :
    ((Finset.univ.filter event).card : ℚ) / Fintype.card (Word t) ≠ 1 / 3 := by
  intro h
  have ht : Fintype.card (Word t) = 2^t := by simp [Word]
  rw [ht, div_eq_div_iff (by positivity) (by norm_num), one_mul] at h
  have k : (Finset.univ.filter event).card * 3 = 2^t := by exact_mod_cast h
  have d : 3 ∣ 2^t := ⟨_, k.symm.trans (Nat.mul_comm _ _)⟩
  have := (Nat.prime_three.dvd_of_dvd_pow d)
  omega

theorem leaf_count (S : Word t → Prop) (w : Word t) :
    query S (List.ofFn w) = if S w then 1 else 0 := by
  have eq (x : {x // S x}) : List.ofFn w <+: List.ofFn x.val ↔ w = x.val := by
    constructor
    · intro h
      exact List.ofFn_injective (h.eq_of_length (by simp))
    · rintro h; rw [h]
  unfold query
  simp only [eq]
  split
  · rename_i h
    have e : (Finset.univ.filter fun x : {x // S x} => w = x.val) = {⟨w,h⟩} := by
      ext x; simp [Subtype.ext_iff, eq_comm]
    rw [e, Finset.card_singleton]
  · rename_i h
    simp [show ∀ x : {x // S x}, w ≠ x.val from
      fun x hx => h (hx.symm ▸ x.property)]

theorem count_width (S : Word t → Prop) (p : Bits) :
    query S p < 2^(t+1) := by
  have h := Finset.card_filter_le (Finset.univ : Finset {x // S x})
    (fun x => p <+: List.ofFn x.val)
  rw [Finset.card_univ] at h
  have k := h.trans (Fintype.card_le_of_injective _ (Subtype.val_injective (p := S)))
  change query S p ≤ Fintype.card (Word t) at k
  rw [show Fintype.card (Word t) = 2^t by simp [Word]] at k
  rw [pow_succ]
  have : 0 < 2^t := by positivity
  omega

omit [DecidableEq α] in
/-- The zero-width singleton uses a deterministic rank and no random bits. -/
theorem single (e : Fin 1 ≃ α) :
    width 1 = 0 ∧ ∀ w : Word (width 1),
      (draw 1 (encode 1 w)).map e = some (e 0) :=
  ⟨singleton.1, fun w => by rw [singleton.2]; rfl⟩

theorem trials (hn : 0 < n) :
    HasSum (fun k : ℕ => (1 - accept n)^k) (1 / accept n) ∧ 1 / accept n < 2 := by
  by_cases h : 1 < n
  · exact (retry h).2
  have : n = 1 := by omega
  subst n
  simp [accept, capacity, singleton.1, zero_pow_eq, hasSum_ite_eq]

theorem expected_cost (hn : 0 < n) :
    HasSum (fun k : ℕ => (1 - accept n)^k * UniformCost.charge n)
      (UniformCost.charge n / accept n) ∧
      UniformCost.charge n / accept n < 2 * (UniformCost.charge n : ℝ) := by
  by_cases h : 1 < n
  · exact (expected h).2
  have : n = 1 := by omega
  subst n
  norm_num [accept, capacity, singleton.1, UniformCost.charge, zero_pow_eq,
    ite_mul, hasSum_ite_eq]

/-- Candidate and threshold registers are reused across all trials and draws.
The output buffer for a single decoded sample is counted separately. -/
def peak (c : Budget) (h : ℕ) (q : Query) (i : ℕ)
    (blocks : List (Fin (capacity n))) :=
  max (blocks.foldr (fun x m => max (x.val.size + n.size) m) 0)
    ((usage c h q i).peak + h)

theorem reuse (c : Budget) (h : ℕ) (q : Query) (i : ℕ)
    (blocks : List (Fin (capacity n))) :
    peak c h q i blocks ≤ max (width n + (width n + 1)) (c.work + h) := by
  unfold peak
  apply max_le_max _ (Nat.add_le_add_right (usage_fits c h q i).2.2 _)
  induction blocks with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact max_le (Nat.add_le_add (workspace n x).1 (workspace n x).2) ih


/-- The first factor counts precisely the rejected blocks before success. -/
theorem history (e : Fin n ≃ α) (x : α) (k : ℕ) :
    mass e x k =
      ((Fintype.card (Fin k → ↥(failures n)) : ℝ) /
        Fintype.card (Fin k → Word (width n))) *
      ((Finset.univ.filter fun w : Word (width n) =>
        (draw n (encode n w)).map e = some x).card / (capacity n : ℝ)) := by
  rw [tail_count]; rfl

omit [DecidableEq α] in
theorem Correct.with_query {h : ℕ} {r : Ranked P} {f : α → Bits}
    [Fintype {x // P x}] (hr : Correct h r f) (q : Query)
    (hq : ∀ p, q p = (Finset.univ.filter fun x : {x // P x} => p <+: f x.val).card)
    (i : Fin r.count) : decode h q i.val = f (r.decode i).val := by
  have e : q = counts r f := funext fun p => (hq p).trans (counts_actual r f p).symm
  rw [e]
  exact hr i


/-- Each output bit charges one left-count fetch. Only a one bit subtracts. -/
theorem exact_time (c : Budget) (h : ℕ) (q : Query) (i : ℕ) :
    (usage c h q i).time = ((decode h q i).map c.step).sum := by
  induction h generalizing q i with
  | zero => rfl
  | succ h ih =>
    rw [usage, decode]
    dsimp only
    split <;> simp [DecodeCost.charge, ih]

end
end TemporalFiber.PrefixDecode
