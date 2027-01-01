module
public import TemporalFiber.ComplexityClasses
public import TemporalFiber.Blocks

@[expose] public section
namespace TemporalFiber.PanelVerifier
open ComplexityClasses
open scoped Classical

variable {n T : ℕ} (M : Margins n T)

/-- A block is identified by the set of cuts preceding a column. -/
def label (t : Fin T) := Finset.univ.filter fun j : Boundary T =>
  j.val < t.val ∧ M.d j = 0

theorem same_block {s t : Fin T} (h : s ≤ t) :
    label M s = label M t ↔
      ∀ j : Boundary T, s.val ≤ j.val → j.val < t.val → M.d j ≠ 0 := by
  constructor
  · intro e j hj ht hz
    have hj' : j ∈ label M s := e.symm ▸ (show j ∈ label M t by simp [label, ht, hz])
    simp [label, Nat.not_lt.mpr hj] at hj'
  · intro hn
    ext j
    simp only [label, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hs,hz⟩ => ⟨by omega,hz⟩, fun ⟨ht,hz⟩ =>
      ⟨lt_of_not_ge (fun hs => hn j hs ht hz),hz⟩⟩

def labels := Finset.univ.image (label M)
def len (b : Finset (Boundary T)) :=
  (Finset.univ.filter fun t => label M t = b).card

def Restricted : Prop :=
  (∀ t, M.c t = 1) ∧ (∀ j, M.d j ≤ 1) ∧
  (∀ i, 0 < M.r i) ∧ Function.Injective M.r ∧
  (labels M).card = 2*n ∧ Set.InjOn (len M) ↑(labels M) ∧
  ∀ b ∈ labels M, ∀ i, len M b < M.r i

theorem adjacent (h : Restricted M) {X : Panel n T} (hx : realizes X M)
    (j : Boundary T) :
    label M (left j) = label M (right j) ↔ ∀ i, X i (left j) = X i (right j) := by
  rw [same_block M (by simp [left, right] : left j ≤ right j), ← Blocks.adjacent hx]
  simp only [Blocks.flat, h.1, left, right]
  constructor
  · intro hn
    have := hn j le_rfl (Nat.lt_succ_self _)
    have := h.2.1 j
    omega
  · intro hd k hk ht
    have e : k = j := Fin.ext (by omega)
    rw [e]
    omega

def rows (n T : ℕ) : Word (n*T) ≃ Panel n T :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def exactTest {k : ℕ} (w : Word k) : Prop :=
  ∃ e : k = n*T, Restricted M ∧ realizes (rows n T (e ▸ w)) M

theorem wrong_length {k : ℕ} (w : Word k) (h : k ≠ n*T) : ¬exactTest M w :=
  fun ⟨e,_⟩ => h e

def different (obs X : Panel n T) : Prop :=
  ∃ i t, X i t ≠ obs i t

theorem different_iff (obs X : Panel n T) : different obs X ↔ X ≠ obs := by
  simp [different, funext_iff]

/-- Only the outer fixed-length certificate has padding. -/
def pack {k : ℕ} (h : n*T ≤ k) (X : Panel n T) : Word k :=
  (cut h).symm ((rows n T).symm X, fun _ => false)

def valid {k : ℕ} (h : n*T ≤ k) (w : Word k) : Prop :=
  Restricted M ∧ realizes (rows n T (cut h w).1) M ∧ (cut h w).2 = fun _ => false

abbrev solutions := {X : Panel n T // Restricted M ∧ realizes X M}

def certEquiv {k : ℕ} (h : n*T ≤ k) : solutions M ≃ {w // valid M h w} where
  toFun X := ⟨pack h X.val, by simp [valid, pack, X.property.1, X.property.2]⟩
  invFun w := ⟨rows n T (cut h w.val).1, w.property.1, w.property.2.1⟩
  left_inv X := by apply Subtype.ext; simp [pack]
  right_inv w := by
    apply Subtype.ext
    apply (cut h).injective
    simp only [pack, Equiv.apply_symm_apply]
    exact Prod.ext ((rows n T).symm_apply_apply _) w.property.2.2.symm

/-- The parser checks explicit array lengths before indexing. -/
structure Instance (s : ℕ) where
  n : ℕ
  T : ℕ
  margins : Margins n T
  rows_le : n ≤ s
  cols_le : T ≤ s

abbrev Parser := (x : Code) → Option (Instance x.length)
def width : Poly := .mul .size .size

def verify (read : Parser) : Test width := fun x w =>
  match read x with
  | none => False
  | some a => valid a.margins (Nat.mul_le_mul a.rows_le a.cols_le) w

noncomputable def count (read : Parser) (x : Code) : ℕ :=
  match read x with
  | none => 0
  | some a => Fintype.card (solutions a.margins)

theorem rejects (read : Parser) (x : Code)
    (bad : ∀ a, read x = some a → ¬ Restricted a.margins) (w) :
    ¬verify read x w := by
  unfold verify
  split
  · exact id
  · rename_i a ha
    exact fun hw => bad a ha hw.1

theorem count_eq (read : Parser) (x : Code) :
    count read x = hits (verify read x) := by
  unfold count verify
  cases read x with
  | none => simp [hits]
  | some a =>
    exact Fintype.card_congr (certEquiv a.margins (Nat.mul_le_mul a.rows_le a.cols_le))

/-- Scan budgets. At most T candidate labels. Comparing two labels scans
T boundaries. Recomputing both lengths for each pair thus costs O(T^4)
scalar operations. Row tests and block/row comparisons are quadratic.
A unit price covers indexing, arithmetic and fixed loop overhead. -/
def restrictionOps (n T : ℕ) :=
  4*(T+1)*(T+1)*(T+1)*(T+1) + (n+1)*(n+1) + (T+1)*(n+1)
def marginOps (n T : ℕ) := 3*(n+1)*(T+1)
def observationOps (n T : ℕ) := n*T

def operations (s : ℕ) :=
  restrictionOps s s + marginOps s s + observationOps s s + s*s

theorem scan_bound {s : ℕ} (a : Instance s) :
    restrictionOps a.n a.T + marginOps a.n a.T + observationOps a.n a.T + s*s ≤
    operations s := by
  have hn := a.rows_le
  have ht := a.cols_le
  unfold operations restrictionOps marginOps observationOps
  gcongr

def work : Poly :=
  let u := Poly.size.add (.const 1)
  let r := ((((Poly.const 4).mul u).mul u).mul u).mul u
  ((((r.add (u.mul u)).add (u.mul u)).add (((Poly.const 3).mul u).mul u)).add width).add width

def time (parse unit : Poly) := parse.add (unit.mul work)

theorem time_bound (parse unit : Poly) {s : ℕ} (a : Instance s) :
    parse.eval s + unit.eval s *
      (restrictionOps a.n a.T + marginOps a.n a.T + observationOps a.n a.T + s*s)
      ≤ (time parse unit).eval s :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (scan_bound a)) _

/-- The machine implementation of parsing and these scans is external. -/
theorem membership (model : Model) (read : Parser) (parse unit : Poly)
    (impl : model.verify (verify read) (time parse unit)) :
    SharpP model (count read) ∧ NP model (fun x => 0 < count read x) := by
  have h : SharpP model (count read) := ⟨width, _, verify read, impl, count_eq read⟩
  exact ⟨h, count read, h, fun _ => Iff.rfl⟩

end TemporalFiber.PanelVerifier
