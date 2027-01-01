module
public import TemporalFiber.Reversals
public import Mathlib.Data.Nat.Size

@[expose] public section
noncomputable section
namespace TemporalFiber.ReversalWidth
open Finset Polynomial Reversals

variable {P Xs K : Type*} [Fintype P] [Fintype Xs] {n T D N : ℕ}

/-- At a fixed layer each solution has at most one labelled prefix, and
every prefix under consideration occurs in at least one solution. -/
structure Live (extendsTo : P → Xs → Prop) : Prop where
  complete : ∀ p, ∃ x, extendsTo p x
  unique : ∀ p q x, extendsTo p x → extendsTo q x → p = q

theorem live_card {r : P → Xs → Prop} (h : Live r) :
    Fintype.card P ≤ Fintype.card Xs := by
  choose f hf using h.complete
  apply Fintype.card_le_of_injective f
  intro p q e
  exact h.unique p q (f q) (e ▸ hf p) (hf q)

theorem windows_le (U : Finset (Fin n)) (vs : List (Finset (Fin n))) :
    windows U vs ≤ n * vs.length := by
  induction vs generalizing U with
  | nil => simp [windows]
  | cons V vs ih =>
    rw [windows,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih V) (by simpa using card_le_univ (V ∩ U))

theorem score_bound (vs : List (Finset (Fin n))) (ht : vs.length ≤ T) :
    windows ∅ vs ≤ n*T :=
  (windows_le _ vs).trans (Nat.mul_le_mul_left _ ht)

open Groups

theorem boundary_length {A : ℕ} (bs : List Block) (s : State n A) (past : Bool)
    (v : Suffix bs s) (hl : ∀ b ∈ bs, 0 < b.L) :
    (boundaries bs s past v).length = remaining bs := by
  induction bs generalizing s past with
  | nil => rfl
  | cons b bs ih =>
    have hb := hl b (by simp)
    have ht := ih (advance s v.1.val b.L) true v.2 (fun c hc => hl c (by simp [hc]))
    rw [boundaries,List.length_cons,List.length_append,List.length_replicate,ht]
    simp only [remaining,List.map_cons,List.sum_cons]
    omega

theorem reversal_bound {A : ℕ} (bs : List Block) (s : State n A)
    (v : Suffix bs s) (hl : ∀ b ∈ bs, 0 < b.L) (ht : remaining bs ≤ T) :
    reversals bs s false ∅ v ≤ n*T := by
  rw [← windows_eq bs s false ∅ v hl (by simp)]
  exact score_bound _ ((boundary_length bs s false v hl).le.trans ht)

variable [DecidableEq K]

/-- The key may be the pair (histogram, incoming switch counts).
Use a subset of labels for a partial merge, including part of a single arc. -/
def message (key : P → K) (score : P → ℕ) (s : Finset P) (k : K) : ℕ[X] :=
  ∑ p ∈ s with key p = k, X ^ score p

omit [Fintype P] in
theorem partition (key : P → K) (score : P → ℕ) (s : Finset P)
    (ks : Finset K) (cover : ∀ p ∈ s, key p ∈ ks) :
    ∑ k ∈ ks, message key score s k = ∑ p ∈ s, (X : ℕ[X]) ^ score p :=
  sum_fiberwise_of_maps_to cover _

theorem gen_merge (key : P → K) (score : P → ℕ) :
    ∑ k ∈ univ.image key, message key score univ k = gen score :=
  partition key score univ _ (fun _ hp => mem_image_of_mem key hp)

omit [Fintype P] in
theorem eval_partial (key : P → K) (score : P → ℕ) (s : Finset P) (ks : Finset K)
    (b : ℕ) :
    (∑ k ∈ ks, message key score s k).eval b =
      ∑ p ∈ s with key p ∈ ks, b ^ score p := by
  have h := partition key score (s.filter fun p => key p ∈ ks) ks
    (fun _ hp => (mem_filter.mp hp).2)
  have e (k) (hk : k ∈ ks) :
      message key score (s.filter fun p => key p ∈ ks) k = message key score s k := by
    unfold message
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · exact fun hp => ⟨hp.1.1,hp.2⟩
    · exact fun hp => ⟨⟨hp.1,hp.2.symm ▸ hk⟩,hp.2⟩
  rw [sum_congr rfl e] at h
  rw [h]
  simp only [eval_finsetSum,eval_pow,eval_X]

theorem eval_bound {r : P → Xs → Prop} (hl : Live r) (key : P → K)
    (score : P → ℕ) (hd : ∀ p, score p ≤ D) (s : Finset P) (ks : Finset K)
    (b : ℕ) (hb : 1 ≤ b) :
    (∑ k ∈ ks, message key score s k).eval b ≤ Fintype.card Xs * b ^ D := by
  rw [eval_partial]
  let t := s.filter fun p => key p ∈ ks
  calc
    _ ≤ ∑ _p ∈ t, b ^ D := sum_le_sum fun p _ => Nat.pow_le_pow_right hb (hd p)
    _ = t.card * b ^ D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ t).trans (live_card hl))

theorem digit_bound {v : ℕ} (hv : v ≤ N * (N+1)^D) :
    v < (N+1)^(D+1) ∧ v.size ≤ (D+1)*(N+1).size := by
  have h : v < (N+1)^(D+1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt hv (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
      (Nat.pow_pos (Nat.succ_pos _)))
  refine ⟨h,Nat.size_le.mpr ?_⟩
  rw [Nat.mul_comm, pow_mul]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)

theorem merge_width {r : P → Xs → Prop} (hl : Live r) (key : P → K)
    (vs : P → List (Finset (Fin n))) (ht : ∀ p, (vs p).length ≤ T)
    (s : Finset P) (ks : Finset K) :
    let b := Fintype.card Xs + 1
    let v := (∑ k ∈ ks, message key (fun p => windows ∅ (vs p)) s k).eval b
    v < b^(n*T+1) ∧ v.size ≤ (n*T+1)*b.size :=
  digit_bound (eval_bound hl key _ (fun p => score_bound (vs p) (ht p)) s ks _
    (Nat.succ_pos _))

omit [Fintype P] in
theorem empty_layer (key : P → K) (score : P → ℕ) (ks : Finset K) :
    ∑ k ∈ ks, message key score ∅ k = 0 := by simp [message]

theorem no_solutions {r : P → Xs → Prop} (hl : Live r) (hz : Fintype.card Xs = 0)
    (key : P → K) (score : P → ℕ) (s : Finset P) (ks : Finset K) :
    ∑ k ∈ ks, message key score s k = 0 := by
  have hc := (card_le_univ s).trans (live_card hl)
  rw [card_eq_zero.mp (by omega : s.card = 0)]
  exact empty_layer _ _ _

end TemporalFiber.ReversalWidth
