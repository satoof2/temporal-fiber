module
public import TemporalFiber.ReversalDigits
public import TemporalFiber.ReversalCode
public import TemporalFiber.JointReversals
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace TemporalFiber.JointDecode
open Finset Polynomial Groups JointReversals
open ReversalCode (code U count)
open scoped Classical
variable {n A T : ℕ}

def columns (P : Panel n T) := List.ofFn fun t i => P i t

theorem slide (q a b c : Fin n → Bool) (l : List (Fin n → Bool)) (d : Bool) :
    windows q false ∅ (a::b::c::l) d =
      #{i | a i = !d ∧ b i = d ∧ c i = !d} + windows q false ∅ (b::c::l) d := by
  simp only [windows, Pi.add_apply, Bool.false_eq_true, ↓reduceIte, triple]
  simp [hits]

theorem panel_windows (q : Fin n → Bool) (P : Panel n T) (d : Bool) :
    windows q false ∅ (columns P) d = count P d := by
  induction T with
  | zero => simp [columns, windows, count, ReversalCode.Window]
  | succ T ih =>
    match T with
    | 0 => simp [columns,List.ofFn_succ,windows,hits,count,ReversalCode.Window]
    | 1 => simp [columns,List.ofFn_succ,windows,hits,count,ReversalCode.Window]
    | k+2 =>
      let Q : Panel n (k+2) := fun i j => P i j.succ
      have he := ih Q
      unfold columns at he ⊢
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,slide]
      rw [List.ofFn_succ,List.ofFn_succ] at he
      rw [he]
      change _ = ∑ j : Fin (k+1), #(ReversalCode.hits P j d)
      rw [Fin.sum_univ_succ]
      congr 1
      · congr 1
        ext i
        rw [ReversalCode.mem_hits,mem_filter]
        simp only [mem_univ,true_and]
        rfl

def subst (u : ℕ) : Poly →+* ℕ[X] := evalRingHom (X ^ (u+1))

theorem subst_mono (u : ℕ) (r : Pair) :
    subst u (mono r) = X ^ code u (r true) (r false) := by
  simp [subst,mono,ReversalCode.code,eval_mul,pow_add,pow_mul]

theorem subst_step (u : ℕ) (b : Block) (bs : List Block) (past : Bool) (h w : Counts A) :
    subst u (dp (b::bs) past h w) =
      ∑ k : Alloc h b (remaining bs),
        (∏ g, subst u (liftBit g.2 (Windows.B (h g) (w g) (Reversals.out h (digits k) g)))) *
        subst u (dp bs true (nextHist h (digits k) b.L)
          (Reversals.history past b.L h (digits k))) := by
  simp only [dp,factor,map_sum,map_mul,map_prod]

variable (bs : List Block) (s : State n A) (M : Margins n T)
def initial := subst (U M) (dp bs false (hist s) (allocation s ∅))
def exponent (v : Suffix bs s) := code (U M) (counts bs s v true) (counts bs s v false)

theorem encoding (hl : ∀ b ∈ bs, 0 < b.L) :
    initial bs s M = Reversals.gen (exponent bs s M) := by
  rw [initial, distribution bs s hl]
  simp only [gen,map_sum,subst_mono,Reversals.gen,exponent]

structure Model where
  panel : Suffix bs s → Panel n T
  expands : ∀ v, expand bs s v = columns (panel v)
  valid : ∀ v, realizes (panel v) M

variable {bs s M} (D : Model bs s M)
theorem counts_eq (v : Suffix bs s) (d : Bool) :
    counts bs s v d = count (D.panel v) d := by
  rw [counts,D.expands,panel_windows]

include D in
theorem bounded (v : Suffix bs s) : counts bs s v true ≤ U M := by
  rw [counts_eq D]
  exact ReversalCode.count_le (D.valid v)

include D in
theorem decode (v : Suffix bs s) :
    exponent bs s M v ≤ n*T + (n*T+1)*(n*T) ∧
    exponent bs s M v % (U M+1) = counts bs s v true ∧
    exponent bs s M v / (U M+1) = counts bs s v false := by
  refine ⟨?_,ReversalCode.decode (bounded D v) _⟩
  rw [exponent,counts_eq D,counts_eq D]
  exact ReversalCode.code_bound (D.valid v)

variable (hl : ∀ b ∈ bs, 0 < b.L)
include hl

theorem bound (M : Margins n T) (s : State n A) (j : ℕ) :
    (initial bs s M).coeff j ≤ completions bs (hist s) := by
  rw [encoding bs s M hl,Reversals.coeff_gen,← card_suffix bs s]
  exact card_le_univ _

theorem empty (M : Margins n T) (h : completions bs (hist s) = 0) :
    initial bs s M = 0 :=
  ReversalDigits.empty (fun j => (bound hl M s j).trans_eq h)

include D
theorem coefficient (a c : ℕ) (ha : a ≤ U M) :
    (initial bs s M).coeff (code (U M) a c) =
      #{v : Suffix bs s | counts bs s v true = a ∧ counts bs s v false = c} := by
  rw [encoding bs s M hl, Reversals.coeff_gen]
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and]
  unfold exponent
  exact ⟨ReversalCode.injective (bounded D v) ha,fun ⟨h,k⟩ => by rw [h,k]⟩

def read (N u value a c : ℕ) :=
  if a ≤ u then (value / (N+1)^code u a c) % (N+1) else 0

def frequency (bs : List Block) (s : State n A) (M : Margins n T) :=
  let N := completions bs (hist s)
  read N (U M) ((initial bs s M).eval (N+1))

theorem recover (a c : ℕ) :
    frequency bs s M a c =
      #{v : Suffix bs s | counts bs s v true = a ∧ counts bs s v false = c} := by
  by_cases ha : a ≤ U M
  · simp only [frequency,read,ite_eq_left ha]
    rw [← coefficient D hl a c ha]
    by_cases hn : completions bs (hist s) = 0
    · simp [empty hl M hn,hn]
    exact ReversalDigits.digit (Nat.pos_of_ne_zero hn) (bound hl M s) _
  · simp only [frequency,read,ite_eq_right ha]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact ha ((mem_filter.mp hv).2.1 ▸ bounded D v)

theorem fiber (e : Suffix bs s ≃ {P // realizes P M})
    (he : ∀ v, (e v).val = D.panel v) (a c : ℕ) :
    frequency bs s M a c =
      #{P : {P // realizes P M} | count P.val true = a ∧ count P.val false = c} := by
  rw [recover D hl]
  simp only [card_eq_sum_ones,sum_filter]
  rw [← Equiv.sum_comp e]
  simp only [he,counts_eq D]

end TemporalFiber.JointDecode
