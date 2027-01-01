module
public import TemporalFiber.Transitions

@[expose] public section
namespace TemporalFiber.ReversalCode
open Finset
variable {n T : ℕ} {X : Panel n T} {M : Margins n T}

abbrev Window (T : ℕ) := Fin (T-2)
def first (j : Window T) : Boundary T := ⟨j.val,by omega⟩
def second (j : Window T) : Boundary T := ⟨j.val+1,by omega⟩

def rows (X : Panel n T) (t : Boundary T) (a b : Bool) :=
  univ.filter fun i => X i (left t) = a ∧ X i (right t) = b

theorem rows_card (t : Boundary T) (a b : Bool) :
    #(rows X t a b) = transitionCount X t a b := by
  unfold rows transitionCount
  have he (s : Finset (Fin n)) : #s = ∑ _i ∈ s, (1 : ℕ) := by simp
  rw [he, sum_filter]
  apply sum_congr rfl
  intro i _
  cases X i (left t) <;> cases X i (right t) <;> cases a <;> cases b <;> decide

def hits (X : Panel n T) (j : Window T) (b : Bool) :=
  rows X (first j) (!b) b ∩ rows X (second j) b (!b)

theorem mem_hits (j : Window T) (b : Bool) (i : Fin n) :
    i ∈ hits X j b ↔ X i (left (first j)) = !b ∧ X i (right (first j)) = b ∧
      X i (right (second j)) = !b := by
  have he : left (second j) = right (first j) := rfl
  simp only [hits, rows, mem_inter, mem_filter, mem_univ, true_and, he]
  tauto

theorem gain (j : Window T) : hits X j true ⊆ rows X (first j) false true :=
  inter_subset_left
theorem loss (j : Window T) : hits X j true ⊆ rows X (second j) true false :=
  inter_subset_right

def cap (M : Margins n T) (j : Window T) :=
  min (M.c (right (first j)) - M.d (first j)) (M.c (left (second j)) - M.d (second j))
def U (M : Margins n T) := ∑ j, cap M j
def count (X : Panel n T) (b : Bool) := ∑ j : Window T, #(hits X j b)

theorem cap_eq (h : realizes X M) (j : Window T) :
    cap M j = min #(rows X (first j) false true) #(rows X (second j) true false) := by
  rw [rows_card, rows_card, (h.transition_cells _).2.1, (h.transition_cells _).2.2.1]
  rfl

theorem count_le (h : realizes X M) : count X true ≤ U M := by
  apply sum_le_sum
  intro j _
  rw [cap_eq h]
  exact le_min (card_le_card (gain j)) (card_le_card (loss j))

theorem windows_le (s : Window T → Finset (Fin n)) : ∑ j, #(s j) ≤ n*T := by
  calc
    _ ≤ ∑ _j : Window T, n := sum_le_sum fun j _ => card_finset_fin_le _
    _ = n * (T-2) := by simp [Window, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem U_le (h : realizes X M) : U M ≤ n*T := by
  refine le_trans ?_ (windows_le (T := T) (n := n) (fun j => rows X (first j) false true))
  apply sum_le_sum
  intro j _
  rw [cap_eq h]
  exact min_le_left _ _

theorem count_bound (X : Panel n T) (b : Bool) : count X b ≤ n*T :=
  windows_le (fun j => hits X j b)

def code (u a c : ℕ) := a + (u+1)*c

theorem decode {u a : ℕ} (ha : a ≤ u) (c : ℕ) :
    code u a c % (u+1) = a ∧ code u a c / (u+1) = c := by
  unfold code
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  exact ⟨rfl,rfl⟩

theorem injective {u a c a' c' : ℕ} (ha : a ≤ u) (ha' : a' ≤ u)
    (h : code u a c = code u a' c') : a = a' ∧ c = c' := by
  have e := decode ha c
  rw [h] at e
  exact ⟨e.1.symm.trans (decode ha' c').1, e.2.symm.trans (decode ha' c').2⟩

theorem code_bound (h : realizes X M) :
    code (U M) (count X true) (count X false) ≤ n*T + (n*T+1)*(n*T) :=
  Nat.add_le_add (count_bound X true)
    (Nat.mul_le_mul (Nat.add_le_add_right (U_le h) 1) (count_bound X false))

end TemporalFiber.ReversalCode
