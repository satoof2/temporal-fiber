module
public import TemporalFiber.Rank

@[expose] public section
namespace TemporalFiber.DecodeCost

/-- Bit charges. Child acquisition includes state updates and any prefix pinning.
The address width covers the output cursor too. Permanent tables are separate. -/
structure Budget where
  width : ℕ
  addr : ℕ
  fetch : ℕ
  scratch : ℕ

/-- One comparison, optional subtraction, selected pointer read and bit write. -/
def Budget.step (c : Budget) (right : Bool) : ℕ :=
  c.fetch + c.width + (if right then c.width else 0) +
    (c.addr + c.addr) + (c.addr + 1)

/-- Rank, parent and left counts, current and child pointers, cursor and flag.
The child workspace may be overwritten after each decision. -/
def Budget.work (c : Budget) : ℕ :=
  c.scratch + 3 * c.width + 4 * c.addr + 1

/-- Table lookup fetches the left count. Pointer access is charged in step. -/
def table (w d : ℕ) : Budget := ⟨w, d, d + w, 0⟩

/-- One left count query and a parent-minus-left subtraction. -/
def recount (w d time space : ℕ) : Budget := ⟨w, d, time + w, space⟩

theorem recoverRight {a n : ℕ} (ha : a ≤ n) : a + (n - a) = n := by omega

/-- Logical tree only. A run visits just one child per level. -/
inductive Tree : ℕ → ℕ → Type
  | leaf (n : ℕ) : Tree 0 n
  | node {h a b : ℕ} (l : Tree h a) (r : Tree h b) : Tree (h+1) (a+b)

structure Usage where
  branches : ℕ
  time : ℕ
  peak : ℕ

def charge (c : Budget) (right : Bool) (u : Usage) : Usage :=
  ⟨u.branches + 1, c.step right + u.time, max c.work u.peak⟩

/-- Instrument the two cases of splitRank_apply, including empty children. -/
def run (c : Budget) : {h n : ℕ} → Tree h n → Fin n → Usage
  | _, _, .leaf _, _ => ⟨0, 0, 0⟩
  | _, _, .node (a := a) l r, i =>
    if hi : i.val < a then charge c false (run c l ⟨i.val, hi⟩)
    else charge c true (run c r ⟨i.val - a, by omega⟩)

/-- The instrumented decision follows the same child and rank as the
semantic split, even when one of the two intervals is empty. -/
theorem run_split (c : Budget) {h a b : ℕ} (l : Tree h a) (r : Tree h b)
    {α : Type*} (p : α → Prop) [DecidablePred p]
    (x : Fin a ≃ {z // p z}) (y : Fin b ≃ {z // ¬p z}) (i : Fin (a+b)) :
    (splitRank p x y i, run c (.node l r) i) =
      if hi : i.val < a then
        ((x ⟨i.val, hi⟩).val, charge c false (run c l ⟨i.val, hi⟩))
      else
        ((y ⟨i.val - a, by omega⟩).val,
          charge c true (run c r ⟨i.val - a, by omega⟩)) := by
  rw [splitRank_apply, run]
  split <;> rfl

theorem child_width {a b w : ℕ} (i : Fin (a+b)) (hw : a+b < 2^w) :
    a < 2^w ∧ b < 2^w ∧ i.val < 2^w ∧ i.val - a < 2^w := by omega

def Fits (c : Budget) (h : ℕ) (u : Usage) : Prop :=
  u.branches = h ∧ u.time ≤ h * c.step true ∧ u.peak ≤ c.work

theorem Fits.next {c : Budget} {h : ℕ} {u : Usage} (hu : Fits c h u)
    (bit : Bool) : Fits c (h+1) (charge c bit u) := by
  obtain ⟨hb, ht, hp⟩ := hu
  have hs : c.step bit ≤ c.step true := by
    cases bit <;> simp [Budget.step]
  exact ⟨congrArg Nat.succ hb, by
    change c.step bit + u.time ≤ _
    rw [Nat.succ_mul, Nat.add_comm (c.step bit)]
    exact Nat.add_le_add ht hs, max_le le_rfl hp⟩

/-- Conditional on the bit charges and in-place iteration, excluding the h
output bits. The root width suffices for all counts and selected ranks. -/
theorem run_fits (c : Budget) {h n : ℕ} (t : Tree h n) (i : Fin n)
    (hw : n < 2 ^ c.width) : Fits c h (run c t i) := by
  induction t with
  | leaf => simp [run, Fits]
  | node l r ihl ihr =>
    rw [run]
    split
    · exact (ihl _ (by omega)).next false
    · exact (ihr _ (by omega)).next true

theorem withOutput (c : Budget) {h n : ℕ} (t : Tree h n) (i : Fin n)
    (hw : n < 2 ^ c.width) :
    (run c t i).peak + h ≤ c.work + h :=
  Nat.add_le_add_right (run_fits c t i hw).2.2 _

end TemporalFiber.DecodeCost
