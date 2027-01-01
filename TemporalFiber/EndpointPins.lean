module
public import TemporalFiber.Blocks
public import TemporalFiber.RowDP
public import TemporalFiber.GroupDP

@[expose] public section
namespace TemporalFiber.EndpointPins
open Finset Blocks Groups
variable {n T q A : ℕ}

abbrev Pin (n : ℕ) := Option (Finset (Fin n))
def first (h : 0 < T) : Fin T := ⟨0,h⟩
def last (h : 0 < T) : Fin T := ⟨T-1,by omega⟩

variable (L : Layout T q) (h : 0 < T) (a z : Pin n)
include L h in
theorem positive : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (L.block (first h)).isLt

theorem block_first : L.block (first h) = first (positive L h) := by
  obtain ⟨t,e⟩ := L.onto (first (positive L h))
  apply le_antisymm
  · exact e ▸ L.mono (show first h ≤ t from Nat.zero_le _)
  · exact Nat.zero_le _

theorem block_last : L.block (last h) = last (positive L h) := by
  obtain ⟨t,e⟩ := L.onto (last (positive L h))
  apply le_antisymm
  · exact Nat.le_sub_one_of_lt (Fin.isLt _)
  · exact e ▸ L.mono (show t ≤ last h from Nat.le_sub_one_of_lt t.isLt)

def pins (i : Fin n) (t : Fin T) (b : Bool) :=
  (t = first h → ∀ p ∈ a, b = decide (i ∈ p)) ∧
  (t = last h → ∀ p ∈ z, b = decide (i ∈ p))

def endpoints (X : Panel n T) :=
  (∀ p ∈ a, ∀ i, X i (first h) = decide (i ∈ p)) ∧
  (∀ p ∈ z, ∀ i, X i (last h) = decide (i ∈ p))

theorem valid_iff (X : Panel n T) :
    (∀ i, RowDP.valid (pins h a z i) (X i)) ↔ endpoints h a z X := by
  constructor
  · intro H
    exact ⟨fun p hp i => (H i _).1 rfl p hp, fun p hp i => (H i _).2 rfl p hp⟩
  · intro H i t
    exact ⟨fun e p hp => by rw [e, H.1 p hp], fun e p hp => by rw [e, H.2 p hp]⟩

theorem expand_endpoints (Y : Panel n q) :
    endpoints h a z (expand L Y) ↔ endpoints (positive L h) a z Y := by
  simp only [endpoints, expand, block_first, block_last]

variable {M : Margins n T} {C : Margins n q}

noncomputable def pinnedEquiv (hm : Matches L M C) :
    {Y // compressed L C Y ∧ endpoints (positive L h) a z Y} ≃
    {X // RowDP.pinned M (pins h a z) X} := by
  let e := Blocks.fiberEquiv L hm
  have he (Y : {Y // compressed L C Y}) :
      (∀ i, RowDP.valid (pins h a z i) ((e Y).val i)) ↔
        endpoints (positive L h) a z Y.val :=
    (valid_iff h a z _).trans (expand_endpoints L h a z Y.val)
  refine {
    toFun := fun y => ⟨_, (e ⟨y.val,y.property.1⟩).property,
      (he _).mpr y.property.2⟩
    invFun := fun x => ⟨_, (e.symm ⟨x.val,x.property.1⟩).property, ?_⟩
    left_inv := fun y => Subtype.ext (congrArg (fun v : {Y // compressed L C Y} => v.val) (e.left_inv ⟨y.val,y.property.1⟩))
    right_inv := fun x => Subtype.ext (congrArg (fun v : {X // realizes X M} => v.val) (e.right_inv ⟨x.val,x.property.1⟩)) }
  apply (he _).mp
  rw [e.apply_symm_apply]
  exact x.property.2

def Checks (M : Margins n T) :=
  (∀ p ∈ a, p.card = M.c (first h)) ∧ (∀ p ∈ z, p.card = M.c (last h)) ∧
  (L.block (first h) = L.block (last h) → ∀ p ∈ a, ∀ r ∈ z, p = r)

theorem necessary (hc : compatible L M) {X : Panel n T}
    (hx : RowDP.pinned M (pins h a z) X) : Checks L h a z M := by
  obtain ⟨u,v⟩ := (valid_iff h a z X).mp hx.2
  have total (t : Fin T) (p : Finset (Fin n)) (hp : ∀ i, X i t = decide (i ∈ p)) :
      p.card = M.c t := by
    rw [← hx.1.2.1 t]
    simp [hp, Bool.toNat]
  refine ⟨fun p hp => total _ p (u p hp), fun p hp => total _ p (v p hp), ?_⟩
  intro e p hp r hr
  ext i
  have he := constant L hc hx.1 i _ _ e
  simpa [u p hp, v r hr] using he

theorem reject (hc : compatible L M) (bad : ¬ Checks L h a z M) :
    Nat.card {X // RowDP.pinned M (pins h a z) X} = 0 := by
  let _ : IsEmpty {X // RowDP.pinned M (pins h a z) X} :=
    ⟨fun x => bad (necessary L h a z hc x.property)⟩
  simp

def start (r : Fin n → Fin (A+1)) : State n A :=
  fun i => (r i, a.elim false (fun p => decide (i ∈ p)))

def overlap (c : ℕ) (p : Pin n) := p.elim 0 (fun _ => c)

theorem start_iff (r : Fin n → Fin (A+1)) (c l : ℕ) (bs : List Block)
    (S : Finset (Fin n)) (ss : Columns n) (hp : ∀ p ∈ a, p.card = c) :
    Fits (start a r) (⟨c,overlap c a,l⟩::bs) (S::ss) ↔
    Fits (initial r) (⟨c,0,l⟩::bs) (S::ss) ∧ ∀ p ∈ a, S = p := by
  cases a with
  | none => simp [overlap]; rfl
  | some p =>
    have pc := hp p rfl
    simp [Fits, totals, scoreAt, start, initial, overlap]
    constructor
    · rintro ⟨⟨hs,hd,ht⟩,hr⟩
      have eq := Finset.eq_of_subset_of_card_le (filter_subset (fun i => i ∈ p) S)
        (by rw [hd,hs])
      have sub : S ⊆ p := fun i hi => (mem_filter.mp (eq.symm ▸ hi : i ∈ S.filter (· ∈ p))).2
      exact ⟨⟨⟨hs,ht⟩,hr⟩, Finset.eq_of_subset_of_card_le sub (by rw [pc,hs])⟩
    · rintro ⟨⟨⟨hs,ht⟩,hr⟩,rfl⟩
      exact ⟨⟨hs, by simpa using hs, ht⟩,hr⟩

def emptyFits (s : State n A) :=
  a = none ∧ z = none ∧ Fits s [] []

theorem empty_iff (s : State n A) :
    emptyFits a z s ↔ a = none ∧ z = none ∧ ∀ i, (s i).1.val = 0 := by
  simp [emptyFits, Fits, totals, scoreAt, eq_comm]

end TemporalFiber.EndpointPins
