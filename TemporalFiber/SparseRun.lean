module
public import TemporalFiber.SelectRun
public import TemporalFiber.SparseReach
public import Mathlib.Data.Finset.Sort
public import TemporalFiber.PrefixDecode
public import TemporalFiber.PanelVerifier

@[expose] public section
noncomputable section
namespace TemporalFiber.SparseRun
open SparseReach Finset
open scoped Classical
variable {n q : ℕ} {C : Margins n q} {L : Fin q → ℕ} (p : Costs.Pins n q)

def next (k : ℕ) (s : Option (Key C L)) (b : Bool) : Option (Key C L) := do
  let z ← s
  if h : k < n*q then
    let t := finProdFinEquiv.symm (⟨k,h⟩ : Fin (n*q))
    if allowed C L p t.1 t.2 z b then some (advance C L t.2 z b) else none
  else none

theorem next_at (i : Fin n) (j : Fin q) (s : Key C L) (b : Bool) :
    next p (pos i j) (some s) b =
      if allowed C L p i j s b then some (advance C L j s b) else none := by
  have e : (⟨pos i j,pos_lt i j⟩ : Fin (n*q)) = finProdFinEquiv (i,j) := by
    ext
    simp [finProdFinEquiv,pos,Nat.mul_comm,Nat.add_comm]
  simp only [next,dite_eq_left (pos_lt i j),e,Equiv.symm_apply_apply]
  rfl

def walk : ℕ → Option (Key C L) → List Bool → Option (Key C L)
  | _, s, [] => s
  | k, s, b::bs => walk (k+1) (next p k s b) bs

theorem snoc (xs : List Bool) (b : Bool) (k : ℕ) (s : Option (Key C L)) :
    walk p k s (xs ++ [b]) = next p (k+xs.length) (walk p k s xs) b := by
  induction xs generalizing k s with
  | nil => simp [walk]
  | cons a xs ih =>
    simp only [List.cons_append,walk,List.length_cons,ih]
    rw [show k+1+xs.length = k+(xs.length+1) by omega]

def bits (X : Panel n q) := List.ofFn ((PanelVerifier.rows n q).symm X)

theorem take_next (X : Panel n q) (i : Fin n) (j : Fin q) :
    (bits X).take (pos i j+1) = (bits X).take (pos i j) ++ [X i j] := by
  have e : (finProdFinEquiv (i,j)).val = pos i j := by
    simp [finProdFinEquiv,pos,Nat.mul_comm,Nat.add_comm]
  rw [← e,List.take_add_one]
  simp [bits]
  exact ⟨(finProdFinEquiv (i,j)).isLt,congrFun (congrFun ((PanelVerifier.rows n q).apply_symm_apply X) i) j⟩

theorem walk_iff (X : Panel n q) (k : ℕ) (s : Key C L) (hk : k ≤ n*q) :
    walk p 0 (some (root C L)) ((bits X).take k) = some s ↔ Path C L p X k s := by
  have forward (z : Key C L) (j : ℕ) (h : Path C L p X j z) :
      walk p 0 (some (root C L)) ((bits X).take j) = some z := by
    induction h with
    | start => rfl
    | next i t _ a ih =>
      rw [take_next,snoc,ih,List.length_take,show (bits X).length = n*q by simp [bits],
        min_eq_left (pos_lt i t).le,zero_add,next_at,ite_eq_left a]
  refine ⟨?_,forward s k⟩
  intro h
  clear forward
  induction k generalizing s with
    | zero =>
      simp [walk] at h
      subst s
      exact .start
    | succ k ih =>
      obtain ⟨⟨i,t⟩,e⟩ := finProdFinEquiv.surjective (⟨k,hk⟩ : Fin (n*q))
      have he : pos i t = k := by
        simpa [pos,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using congrArg Fin.val e
      subst k
      rw [take_next,snoc,List.length_take,show (bits X).length = n*q by simp [bits],
        min_eq_left (pos_lt i t).le,zero_add] at h
      cases hz : walk p 0 (some (root C L)) ((bits X).take (pos i t)) with
      | none => rw [hz] at h; contradiction
      | some z =>
        rw [hz,next_at] at h
        split at h
        · rename_i ha
          cases h
          exact .next i t (ih z (by omega) hz) ha
        · contradiction


def good : Option (Key C L) → Prop
  | none => False
  | some s => terminal s

def suffix (k : ℕ) (s : Option (Key C L)) (t : ℕ) (w : Word t) :=
  good (walk p k s (List.ofFn w))

theorem suffix_cons (k : ℕ) (s : Option (Key C L)) (t : ℕ) (b : Bool) :
    (fun w : Word t => suffix p k s (t+1) (Fin.cons b w)) =
      suffix p (k+1) (next p k s b) t := by
  funext w
  simp [suffix,List.ofFn_succ,walk]

theorem suffix_root (X : Panel n q) :
    suffix p 0 (some (root C L)) (n*q) ((PanelVerifier.rows n q).symm X) ↔
      accepts C L p X := by
  have he (s : Key C L) : walk p 0 (some (root C L)) (bits X) = some s ↔
      Path C L p X (n*q) s := by
    have h := walk_iff (C := C) (L := L) p X (n*q) s le_rfl
    rw [List.take_of_length_le (by simp [bits])] at h
    exact h
  change good (walk p 0 (some (root C L)) (bits X)) ↔ ∃ s, Path C L p X (n*q) s ∧ terminal s
  simp only [← he]
  cases walk p 0 (some (root C L)) (bits X) <;> simp [good]

abbrev mass (k : ℕ) (s : Option (Key C L)) (t : ℕ) :=
  (PrefixDecode.ranked (suffix p k s t)).count

theorem mass_step (k : ℕ) (s : Option (Key C L)) (t : ℕ) :
    mass p k s (t+1) = mass p (k+1) (next p k s false) t +
      mass p (k+1) (next p k s true) t := by
  unfold mass
  rw [PrefixDecode.ranked]
  change (PrefixDecode.ranked (fun w : Word t => suffix p k s (t+1) (Fin.cons false w))).count +
    (PrefixDecode.ranked (fun w : Word t => suffix p k s (t+1) (Fin.cons true w))).count = _
  rw [suffix_cons,suffix_cons]

theorem mass_leaf (k : ℕ) (s : Option (Key C L)) :
    mass p k s 0 = if good s then 1 else 0 := by
  unfold mass
  rw [PrefixDecode.ranked]
  have h : suffix p k s 0 default ↔ good s := by simp [suffix,walk]
  unfold RowDP.leaf
  split
  · rename_i ha; rw [ite_eq_left (h.mp ha)]
  · rename_i ha; rw [ite_eq_right (mt h.mpr ha)]; rfl

@[simp] theorem mass_none (k t : ℕ) : mass (C := C) (L := L) p k none t = 0 := by
  induction t generalizing k with
  | zero => simp [mass_leaf,good]
  | succ t ih => rw [mass_step]; exact (congrArg₂ Nat.add (ih _) (ih _)).trans rfl


section Search
variable {α : Type} [LinearOrder α]

/-- Half-open array search. Each successor consumes one comparison,
so the fuel bounds the number of array accesses. -/
def locate (xs : List α) (x : α) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    let mid := (lo + hi) / 2
    if h : mid < xs.length then
      if xs[mid] < x then locate xs x fuel (mid+1) hi
      else locate xs x fuel lo mid
    else lo

theorem locate_eq (xs : List α) (hs : xs.SortedLT) (i : Fin xs.length)
    (fuel lo hi : ℕ) (hl : lo ≤ i.val) (hr : i.val ≤ hi) (bound : hi ≤ xs.length)
    (width : hi-lo < 2^fuel) :
    locate xs (xs.get i) fuel lo hi = i.val := by
  induction fuel generalizing lo hi with
  | zero => simp only [pow_zero] at width; rw [locate]; omega
  | succ fuel ih =>
    rw [pow_succ] at width
    let mid := (lo + hi) / 2
    have hm : mid < xs.length := by unfold mid; omega
    rw [locate,dite_eq_left hm]
    have ord : xs[mid] < xs.get i ↔ mid < i.val :=
      hs.strictMono_get.lt_iff_lt (a := ⟨mid,hm⟩) (b := i)
    split
    · rename_i h
      have lt := ord.mp h
      unfold mid at lt
      exact ih _ _ (by omega) hr bound (by omega)
    · rename_i h
      have le := mt ord.mpr h
      unfold mid at le
      exact ih lo ((lo+hi)/2) hl (by omega) (by omega) (by omega)

def search (xs : List α) (x : α) := locate xs x xs.length.size 0 xs.length

theorem search_get (xs : List α) (hs : xs.SortedLT) (i : Fin xs.length) :
    search xs (xs.get i) = i.val :=
  locate_eq xs hs i _ _ _ (Nat.zero_le _) i.isLt.le le_rfl (by simpa using Nat.lt_size_self xs.length)

theorem search_hit {xs : List α} (hs : xs.SortedLT) {x : α} (hx : x ∈ xs) :
    xs[search xs x]? = some x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  rw [search_get xs hs i,List.getElem?_eq_getElem i.isLt]
  rfl
end Search

def fields (s : Key C L) := s.score :: s.last.toNat :: List.ofFn s.used

theorem fields_inj : Function.Injective (fields (C := C) (L := L)) := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  simp only [fields,List.cons.injEq] at h
  obtain ⟨rfl,hb,ha⟩ := h
  have : a = u := List.ofFn_injective ha
  subst u
  cases b <;> cases v <;> simp_all

theorem next_mem {k : ℕ} {s z : Key C L} (hs : s ∈ layer C L p k) (b : Bool)
    (h : next p k (some s) b = some z) : z ∈ layer C L p (k+1) := by
  by_cases hk : k < n*q
  · obtain ⟨⟨i,j⟩,e⟩ := finProdFinEquiv.surjective (⟨k,hk⟩ : Fin (n*q))
    have he : pos i j = k := by
      simpa [pos,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using congrArg Fin.val e
    subst k
    rw [next_at] at h
    split at h
    · rename_i ha
      cases h
      rw [layer_next]
      exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩⟩
    · contradiction
  · simp [next,hk] at h

theorem predecessor {k : ℕ} {z : Key C L} (hz : z ∈ layer C L p (k+1)) :
    ∃ s ∈ layer C L p k, ∃ b, next p k (some s) b = some z := by
  rw [layer] at hz
  split at hz
  · rename_i hk
    obtain ⟨s,hs,ht⟩ := mem_biUnion.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    have ha := (mem_filter.mp hb).2
    exact ⟨s,hs,b,by simp [next,hk]; exact ha⟩
  · simp at hz

local instance : LinearOrder (Key C L) := LinearOrder.lift' fields fields_inj

def keys (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (k : ℕ) :=
  (layer C L p k).sort (· ≤ ·)

theorem address (k : ℕ) (s : Key C L) (hs : s ∈ layer C L p k) :
    (keys C L p k)[search (keys C L p k) s]? = some s :=
  search_hit (sortedLT_sort _) (by simpa [keys] using hs)


structure Entry where
  count : ℕ
  edge : Bool → Option ℕ

abbrev Bank := List Entry

def read (bank : Bank) (ptr : Option ℕ) : Entry :=
  (ptr.bind fun i => bank[i]?).getD ⟨0,fun _ => none⟩

def pointer (k : ℕ) (s : Option (Key C L)) :=
  s.map (search (keys C L p k))

def fill (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q)
    (k : ℕ) (f : Key C L → Entry) : Bank := (keys C L p k).map f

theorem read_fill {k : ℕ} {s : Key C L} (hs : s ∈ layer C L p k)
    (f : Key C L → Entry) :
    read (fill C L p k f) (pointer p k (some s)) = f s := by
  simp [read,pointer,fill,List.getElem?_map,address p k s hs]

def record (k : ℕ) (child : Bank) (s : Key C L) : Entry :=
  let ptr := fun b => pointer p (k+1) (next p k (some s) b)
  ⟨(read child (ptr false)).count + (read child (ptr true)).count,ptr⟩

def leaves (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (k : ℕ) :=
  fill C L p k (fun s => ⟨if terminal s then 1 else 0,fun _ => none⟩)

/-- The first bank belongs to the current layer and the tail holds
the later layers, in the order in which decoding visits them. -/
inductive Table
  | final (bank : Bank)
  | more (bank : Bank) (child : Table)

def Table.head : Table → Bank
  | .final a | .more a _ => a

def build (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) : ℕ → ℕ → Table
  | k, 0 => .final (leaves C L p k)
  | k, t+1 =>
    let child := build C L p (k+1) t
    .more (fill C L p k (record p k child.head)) child

def Live (k : ℕ) : Option (Key C L) → Prop
  | none => True
  | some s => s ∈ layer C L p k

theorem live_next {k : ℕ} {s : Option (Key C L)} (h : Live p k s) (b : Bool) :
    Live p (k+1) (next p k s b) := by
  cases s with
  | none => trivial
  | some z =>
    cases e : next p k (some z) b with
    | none => trivial
    | some y => exact next_mem p h b e

theorem read_count (t k : ℕ) (s : Option (Key C L)) (h : Live p k s) :
    (read (build C L p k t).head (pointer p k s)).count = mass p k s t := by
  induction t generalizing k s with
  | zero =>
    cases s with
    | none => rw [mass_none]; rfl
    | some z =>
      change z ∈ layer C L p k at h
      rw [build,Table.head,leaves,read_fill p h,mass_leaf]
      by_cases h : terminal z <;> simp [good,h]
  | succ t ih =>
    cases s with
    | none => rw [mass_none]; rfl
    | some z =>
      have hs : z ∈ layer C L p k := h
      simp only [build,Table.head,read_fill p hs,record,mass_step]
      exact congrArg₂ Nat.add (ih _ _ (live_next p h false)) (ih _ _ (live_next p h true))


def decode : Table → Option ℕ → ℕ → List Bool
  | .final _, _, _ => []
  | .more bank child, ptr, rank =>
    let e := read bank ptr
    let left := (read child.head (e.edge false)).count
    if rank < left then false :: decode child (e.edge false) rank
    else true :: decode child (e.edge true) (rank-left)

theorem read_edge (k : ℕ) (s : Option (Key C L)) (h : Live p k s) (child : Bank) (b : Bool) :
    (read (fill C L p k (record p k child)) (pointer p k s)).edge b =
      pointer p (k+1) (next p k s b) := by
  cases s with
  | none => rfl
  | some z =>
    have hs : z ∈ layer C L p k := h
    rw [read_fill p hs]
    rfl

def query (k : ℕ) (s : Option (Key C L)) (t : ℕ) :=
  PrefixDecode.counts (PrefixDecode.ranked (suffix p k s t)) List.ofFn

theorem child_query (k : ℕ) (s : Option (Key C L)) (t : ℕ) (b : Bool) :
    PrefixDecode.child (query p k s (t+1)) b =
      query p (k+1) (next p k s b) t := by
  unfold query
  rw [PrefixDecode.ranked]
  refine Eq.trans (PrefixDecode.children (Q := suffix p k s (t+1))
    (Fin.consEquiv (fun _ : Fin (t+1) => Bool))
    (fun a => PrefixDecode.ranked (fun w => suffix p k s (t+1) (Fin.cons a w)))
    List.ofFn List.ofFn (by intro a w; simp [List.ofFn_succ]) b) ?_
  change PrefixDecode.counts (PrefixDecode.ranked
    (fun w : Word t => suffix p k s (t+1) (Fin.cons b w))) List.ofFn = _
  rw [suffix_cons]

theorem left_query (k : ℕ) (s : Option (Key C L)) (t : ℕ) :
    query p k s (t+1) [false] = mass p (k+1) (next p k s false) t :=
  (congrFun (child_query p k s t false) []).trans (PrefixDecode.root _ _)

theorem decode_eq (t k : ℕ) (s : Option (Key C L)) (h : Live p k s) (i : ℕ) :
    decode (build C L p k t) (pointer p k s) i =
      PrefixDecode.decode t (query p k s t) i := by
  induction t generalizing k s i with
  | zero => rfl
  | succ t ih =>
    rw [build,decode,PrefixDecode.decode]
    dsimp only
    rw [read_edge p k s h,read_edge p k s h,read_count p _ _ _ (live_next p h false),
      left_query,child_query,child_query]
    split
    · exact congrArg (List.cons false) (ih _ _ (live_next p h false) _)
    · exact congrArg (List.cons true) (ih _ _ (live_next p h true) _)

def valid (C : Margins n q) (L : Fin q → ℕ) :=
  MinimumBox.Local C ∧ (∑ i, C.r i = ∑ j, L j * C.c j)

def start (C : Margins n q) (L : Fin q → ℕ) : Option (Key C L) :=
  if valid C L then some (root C L) else none

theorem live_start : Live p 0 (start C L) := by
  unfold start
  split <;> simp [Live,layer]

theorem walk_none (k : ℕ) (xs : List Bool) :
    walk (C := C) (L := L) p k none xs = none := by
  induction xs generalizing k with
  | nil => rfl
  | cons b xs ih => exact ih (k+1)

theorem start_iff (X : Panel n q) :
    suffix p 0 (start C L) (n*q) ((PanelVerifier.rows n q).symm X) ↔ checked C L p X := by
  rw [checked, ← and_assoc]
  change _ ↔ valid C L ∧ accepts C L p X
  unfold start
  split
  · rename_i h
    rw [suffix_root, and_iff_right h]
  · rename_i h
    simp [suffix,walk_none,good,h]

def count (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) :=
  (read (build C L p 0 (n*q)).head (pointer p 0 (start C L))).count

def unrank (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) :=
  decode (build C L p 0 (n*q)) (pointer p 0 (start C L))

theorem ranked_panels :
    ∃ e : Fin (count C L p) ≃ {X // checked C L p X},
      ∀ i, unrank C L p i.val = bits (e i).val := by
  let S := suffix p 0 (start C L) (n*q)
  let E := PanelVerifier.rows n q
  have h : ∀ w, S w ↔ checked C L p (E w) := by
    intro w
    simpa [E,S] using start_iff (C := C) (L := L) p (E w)
  let r := PrefixDecode.ranked S
  let conv : Fin (count C L p) ≃ Fin r.count :=
    finCongr (read_count p _ _ _ (live_start p))
  refine ⟨(conv.trans r.decode).trans (E.subtypeEquiv h),?_⟩
  intro i
  change unrank C L p i.val = List.ofFn (E.symm (E (r.decode (conv i)).val))
  rw [Equiv.symm_apply_apply]
  exact (decode_eq p _ _ _ (live_start p) i.val).trans (PrefixDecode.ranked_correct S (conv i))

theorem entry_width (k t : ℕ) (s : Option (Key C L)) (h : Live p k s) :
    (read (build C L p k t).head (pointer p k s)).count < 2^(t+1) := by
  rw [read_count p t k s h]
  have hw := PrefixDecode.count_width (suffix p k s t) []
  unfold PrefixDecode.query at hw
  rw [← PrefixDecode.counts_actual (PrefixDecode.ranked (suffix p k s t)) List.ofFn [],
    PrefixDecode.root] at hw
  exact hw

open Blocks
variable {T : ℕ} {layout : Layout T q} {M : Margins n T}

def solution (layout : Layout T q) (M : Margins n T) (p : Costs.Pins n q) (X : Panel n q) :=
  realizes (expand layout X) M ∧ ∀ i j, p i j (X i j)

theorem ranked_expand (hm : Matches layout M C) (hq : 0 < q) :
    ∃ e : Fin (count C (len layout) p) ≃ {X // solution layout M p X},
      ∀ i, unrank C (len layout) p i.val = bits (e i).val := by
  obtain ⟨e,he⟩ := ranked_panels (C := C) (L := len layout) p
  exact ⟨e.trans ((Equiv.refl _).subtypeEquiv (fun _ => checked_expand hm hq)), he⟩

theorem count_expand (hm : Matches layout M C) (hq : 0 < q) :
    count C (len layout) p = Nat.card {X // solution layout M p X} := by
  obtain ⟨e,_⟩ := ranked_expand p hm hq
  simpa using Nat.card_congr e

theorem empty_iff (hm : Matches layout M C) (hq : 0 < q) :
    count C (len layout) p = 0 ↔ ¬ ∃ X, solution layout M p X := by
  obtain ⟨e,_⟩ := ranked_expand p hm hq
  constructor
  · rintro h ⟨X,hX⟩
    have := (e.symm ⟨X,hX⟩).isLt
    omega
  · intro h
    by_contra! hn
    exact h ⟨_,(e ⟨0,Nat.pos_of_ne_zero hn⟩).property⟩

theorem uniform (hm : Matches layout M C) (hq : 0 < q)
    (hn : 0 < count C (len layout) p) :
    ∃ e : Fin (count C (len layout) p) ≃ {X // solution layout M p X},
      (∀ i, unrank C (len layout) p i.val = bits (e i).val) ∧
      ∀ t (xs : Fin t → {X // solution layout M p X}),
        HasSum (fun k : Fin t → ℕ => ∏ j, PrefixDecode.mass e (xs j) (k j))
          ((1 / (count C (len layout) p : ℝ))^t) := by
  obtain ⟨e,he⟩ := ranked_expand p hm hq
  exact ⟨e,he,fun _ xs => PrefixDecode.independent hn e xs⟩

open SparseCost Compressed in
theorem search_budget (hl : ∀ j, 0 < L j) (hq : 0 < q) (h : MinimumBox.Local C) (B : ℕ) :
    (∑ k : Fin (n*q+1), (keys C L p k.val).length *
      visit n q B (keys C L p k.val).length.size) ≤
      GL L C * (factor n q * visit n q B (heightBound n q)) ∧
    (∑ k : Fin (n*q+1), (keys C L p k.val).length * (2 * SparseCost.record n q B)) ≤
      GL L C * (factor n q * (2 * SparseCost.record n q B)) := by
  simpa only [keys,Finset.length_sort] using
    (SparseReach.sparse (p := p) hl hq h B (fun k => (layer C L p k.val).card.size)
      (by intro k; omega))

section Merge
variable {α : Type} [LinearOrder α]

/-- Compare adjacent elements once, retaining the last of each run. -/
def unique : List α → List α
  | [] => []
  | [x] => [x]
  | x::y::xs => if x = y then unique (y::xs) else x :: unique (y::xs)

@[simp] theorem mem_unique (a : α) (xs : List α) : a ∈ unique xs ↔ a ∈ xs := by
  induction xs using unique.induct with
  | case1 | case2 => simp [unique]
  | case3 x xs ih => simp [unique,ih]
  | case4 x y xs hn ih => simp [unique,hn,ih]

theorem unique_sorted (xs : List α) (h : xs.Pairwise (· ≤ ·)) :
    (unique xs).Pairwise (· < ·) := by
  induction xs using unique.induct with
  | case1 | case2 => simp [unique]
  | case3 x xs ih => simpa [unique] using ih (List.pairwise_cons.mp h).2
  | case4 x y xs hn ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    rw [unique,ite_eq_right hn]
    ·
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_,ih hb⟩
      have lt := lt_of_le_of_ne (ha y (by simp)) hn
      rcases List.mem_cons.mp ((mem_unique _ _).mp hz) with rfl|hz'
      · exact lt
      · exact lt_of_lt_of_le lt ((List.pairwise_cons.mp hb).1 z hz')

def arrange (xs : List α) := unique (xs.mergeSort (fun a b => decide (a ≤ b)))

theorem arrange_eq (xs : List α) : arrange xs = xs.toFinset.sort (· ≤ ·) := by
  have hs : (arrange xs).SortedLT := by
    apply List.sortedLT_iff_pairwise.mpr
    apply unique_sorted
    simpa using List.pairwise_mergeSort (le := fun a b : α => decide (a ≤ b))
      (fun a b c => by simp; exact le_trans) (fun a b => by simp; exact le_total a b) xs
  have he : (arrange xs).toFinset = xs.toFinset := by ext; simp [arrange]
  rw [← he,hs.sort_toFinset]
end Merge

def candidates (k : ℕ) (xs : List (Key C L)) :=
  xs.flatMap fun s => [false,true].filterMap (next p k (some s))

theorem candidates_length (k : ℕ) (xs : List (Key C L)) :
    (candidates p k xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [candidates]
  | cons s xs ih =>
    unfold candidates at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := List.length_filterMap_le (f := next p k (some s)) (l := [false,true])
    simp only [List.length_cons,List.length_nil] at this
    omega

theorem forward (k : ℕ) :
    arrange (candidates p k (keys C L p k)) = keys C L p (k+1) := by
  rw [arrange_eq]
  unfold keys
  congr 1
  ext z
  simp only [List.mem_toFinset,candidates,List.mem_flatMap,mem_sort,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,b,_,e⟩
    exact next_mem p hs b e
  · intro hz
    obtain ⟨s,hs,b,e⟩ := predecessor p hz
    exact ⟨s,hs,b,by cases b <;> simp,e⟩

/-- Pass the sorted child layer down once and retain it for both child searches. -/
def run (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) :
    ℕ → ℕ → List (Key C L) → Table
  | _, 0, xs => .final (xs.map fun s => ⟨if terminal s then 1 else 0,fun _ => none⟩)
  | k, t+1, xs =>
    let ys := arrange (candidates p k xs)
    let child := run C L p (k+1) t ys
    .more (xs.map fun s =>
      let ptr := fun b => (next p k (some s) b).map (search ys)
      ⟨(read child.head (ptr false)).count + (read child.head (ptr true)).count,ptr⟩) child

theorem run_eq (k t : ℕ) : run C L p k t (keys C L p k) = build C L p k t := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [run,forward]; dsimp only; rw [ih]; rfl

def prepare (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) :=
  run C L p 0 (n*q) [root C L]

theorem prepare_eq : prepare C L p = build C L p 0 (n*q) := by
  simpa [prepare,keys,layer] using run_eq (C := C) (L := L) p 0 (n*q)

open Compressed MinimumBox
theorem volume_pos (C : Margins n q) (L : Fin q → ℕ) : 0 < GL L C := by
  rw [← digits_card]
  exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,by omega⟩⟩

theorem volume_cap (h : Local C) :
    GL L C ≤ (n+1)^(4*q) ∧ (chosen L C).length ≤ 4*q ∧
    ∀ f, target C L f ≤ n := by
  obtain ⟨hr,hd⟩ := Costs.limits C h _ (select_sublist (project L) (ordered C))
  change (Costs.radices C (chosen L C)).length ≤ 4*q at hd
  refine ⟨(RowTableCost.capacity _ n hr).2.trans (Nat.pow_le_pow_right (by omega) hd),
    by simpa [Costs.radices] using hd,?_⟩
  intro f
  have ht := (hr (1 + target C L f) (List.mem_map.mpr ⟨_,List.get_mem (chosen L C) f,rfl⟩)).2
  omega

theorem score_width {k B : ℕ} {s : Key C L} (hs : s ∈ layer C L p k)
    (hr : ∀ i, (C.r i).size ≤ B) : s.score.size ≤ B := by
  cases k with
  | zero => simp [layer] at hs; subst s; simp [root]
  | succ k =>
    obtain ⟨z,_,b,hb⟩ := predecessor p hs
    unfold next at hb
    simp only [Option.bind_eq_bind,Option.bind] at hb
    split at hb
    · split at hb
      · rename_i ha
        cases hb
        simp only [advance]
        split
        · simp
        · exact Nat.size_le.mpr (lt_of_le_of_lt ha.2.1 (Nat.size_le.mp (hr _)))
      · contradiction
    · contradiction

section Selection
open SelectRun SelectionCost
variable (r : List (Request n q))

def pivotOrder (C : Margins n q) := seeds q ++ (ordered C).map tag

theorem pivot_length : (pivotOrder C).length = rowsN q := by
  simp [pivotOrder,seeds,ordered,rowsN,Cell,Boundary,Fintype.card_prod]
  omega

def operations (C : Margins n q) (L : Fin q → ℕ) :=
  (pivotOrder C).length * (columns q).length + (runRows L (pivotOrder C)).length * (5*area q)

theorem pivots {b : ℕ} (hq : 0 < q) (hl : ∀ j, (L j).size ≤ b) :
    Trace (columns q) (width (2*q) b) (area q) (matrix L) 1 (pivotOrder C)
      (runRows L (pivotOrder C)) (operations C L) ∧
    (runRows L (pivotOrder C)).length ≤ 2*q ∧
    (runRows L (pivotOrder C)).filterMap untag = chosen L C := by
  have hi : Function.Injective (Fin.elim0 : Fin 0 → Coord q) := fun i => Fin.elim0 i
  rw [← and_assoc]
  refine ⟨?_,selectCells_eq L (ordered C)⟩
  simpa only [pivotDet,Matrix.det_isEmpty,Fintype.card_fin,Nat.zero_add,
    SelectionCost.dim hq,operations,runRows,freeze_eq] using
    sweep_trace (columns q) columns_all (area q) (matrix_bound L hl)
      (initial (matrix L)) hi (pivotOrder C)

def front (C : Margins n q) (L : Fin q → ℕ) (r : List (Request n q)) :=
  bill r (scale r L C)
    (32*(rowsN q + 2*q + area q + rowsN q * rowsN q + operations C L + 1))
    (selectionSlots q)

theorem front_bound (hq : 0 < q) :
    (front C L r).time ≤ timeBound (scale r L C) ∧
    (front C L r).peak ≤ spaceBound (scale r L C) := by
  obtain ⟨hn,hb,hp,hl,_⟩ := scale_spec r L C
  have hm : rowsN q ≤ 4*scale r L C+2 := by unfold rowsN; omega
  have hd : 2*q ≤ 2*scale r L C := by omega
  have hk := (pivots (C := C) hq hl).2.1.trans hd
  apply bill_bound r hn hb hp
  · unfold operations stepsCap area
    rw [pivot_length,columns_length hq]
    dsimp only
    gcongr
  · exact (selection_cap C L hq hb hl).2
end Selection

open SparseCost
theorem layer_width (hl : ∀ j, 0 < L j) (hq : 0 < q) (h : Local C) (k : ℕ) :
    (keys C L p k).length.size ≤ addr n q := by
  rw [keys,length_sort]
  apply address_width _ (volume_cap (L := L) h).1 le_rfl
  unfold factor
  rw [Nat.mul_assoc]
  exact (layer_card C L p hl hq k).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem expansion_bits (layout : Layout T q) (n : ℕ) :
    ∑ j, n * len layout j = n*T := by
  rw [expansion]
  congr 1
  simpa [len] using Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin T))) (t := univ) (f := layout.block) (by intro x _; simp) |>.symm

section Budget
open SelectRun
variable (r : List (Request n q))

/-- Padded record and scratch addresses use separate layer, slot and field indices. -/
def unitBits (b : ℕ) := SparseCost.word b b b
def rowBits (b : ℕ) := (4*b+16) * unitBits b

theorem sizes {b : ℕ} (hn : n ≤ b) (hq : q ≤ b) :
    addr n q ≤ addr b b ∧ n*q ≤ b*b := by
  unfold addr factor
  constructor <;> gcongr

theorem key_fits (h : Local C) {k : ℕ} {s : Key C L} (hs : s ∈ layer C L p k) :
    let b := scale r L C
    (fields s).length ≤ 4*b+2 ∧ ∀ x ∈ fields s, x.size ≤ unitBits b := by
  obtain ⟨hn,hq,_,_,hr,_⟩ := scale_spec r L C
  obtain ⟨_,hd,hf⟩ := volume_cap (L := L) h
  obtain ⟨_,hp⟩ := layer_path hs
  simp only [fields,List.length_cons,List.length_ofFn,
    List.mem_cons,List.mem_ofFn,unitBits,SparseCost.word]
  refine ⟨by omega,?_⟩
  rintro x (rfl|rfl|⟨i,rfl⟩)
  · have := score_width p hs hr
    omega
  · cases s.last <;> simp
  · have := Nat.size_le.mpr ((hp.bound i).trans_lt ((hf i).trans_lt n.lt_two_pow_self))
    omega

/-- m records, c emitted candidates, d binary-search rounds in the child bank.
Reserve two full merge buffers and a compacted output, with a stack slot per
input. Each merge level reads and writes each candidate once. -/
def stageTime (b m c d : ℕ) :=
  (m * (8*(b*b+4*b+8) + 2*(d+1)*12) + c * (8*(c.size+1)+4)) * rowBits b
def stageSpace (b m c : ℕ) := (2*m + 4*c) * rowBits b

def perNode (b : ℕ) :=
  (8*(b*b+4*b+8) + 2*(addr b b+1)*12 + 2*(8*(addr b b+1+1)+4)) * rowBits b

theorem stage_bound {b m c d : ℕ} (hm : m.size ≤ addr b b)
    (hc : c ≤ 2*m) (hd : d ≤ addr b b) :
    stageTime b m c d ≤ m * perNode b ∧ stageSpace b m c ≤ m * (10 * rowBits b) := by
  have hw : c.size ≤ addr b b+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.size_le.mp hm
    omega
  constructor
  · unfold stageTime perNode
    rw [← Nat.mul_assoc m _ (rowBits b),Nat.mul_add m _ (2*_),
      ← Nat.mul_assoc m 2, Nat.mul_comm m 2]
    gcongr
  · unfold stageSpace
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

def ledger (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q) (b : ℕ)
    (price : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∑ k : Fin (n*q+1), price b (keys C L p k.val).length
    (candidates p k.val (keys C L p k.val)).length (keys C L p (k.val+1)).length.size

theorem ledger_bound {b a : ℕ} (hn : n ≤ b) (hb : q ≤ b)
    (hl : ∀ j, 0 < L j) (hq : 0 < q) (h : Local C)
    (price : ℕ → ℕ → ℕ → ℕ → ℕ)
    (cap : ∀ m c d : ℕ, m.size ≤ addr b b → c ≤ 2*m → d ≤ addr b b → price b m c d ≤ m*a) :
    ledger C L p b price ≤ GL L C * (factor b b * a) := by
  have hw := (sizes hn hb).1
  calc
    _ ≤ ∑ _ : Fin (n*q+1), 2*(b+1)*GL L C * a := by
      apply sum_le_sum
      intro k _
      apply (cap _ _ _ ((layer_width p hl hq h _).trans hw) (candidates_length p _ _)
        ((layer_width p hl hq h _).trans hw)).trans
      rw [keys,length_sort]
      exact Nat.mul_le_mul_right _ ((layer_card C L p hl hq _).trans (by gcongr))
    _ = GL L C * ((n*q+1)*(2*(b+1))*a) := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      ac_rfl
    _ ≤ _ := by unfold factor; gcongr
end Budget

section SortCost
variable {α : Type} (le : α → α → Bool)

/-- The second component counts the lengths of all merge inputs. -/
def mergePass : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | d+1, xs =>
    let m := (xs.length+1)/2
    let a := mergePass d (xs.take m)
    let b := mergePass d (xs.drop m)
    (a.1.merge b.1 le,a.2 + b.2 + a.1.length + b.1.length)

theorem mergePass_spec (d : ℕ) (xs : List α) (h : xs.length ≤ 2^d) :
    (mergePass le d xs).1 = xs.mergeSort le ∧
    (mergePass le d xs).2 ≤ xs.length*d := by
  induction d generalizing xs with
  | zero =>
    rw [pow_zero] at h
    match xs with
    | [] | [_] => simp [mergePass]
    | _::_::_ => simp at h
  | succ d ih =>
    rw [pow_succ] at h
    let m := (xs.length+1)/2
    let a := xs.take m
    let b := xs.drop m
    have ha : a.length = m := by simp [a,m]; omega
    have hb : b.length = xs.length-m := List.length_drop
    have hl : a.length + b.length = xs.length := by rw [ha,hb]; unfold m; omega
    obtain ⟨ea,ca⟩ := ih a (by rw [ha]; unfold m; omega)
    obtain ⟨eb,cb⟩ := ih b (by rw [hb]; unfold m; omega)
    rw [mergePass]
    dsimp only
    rw [ea,eb]
    constructor
    · rw [← List.mergeSort_append a b (by rw [ha,hb]; unfold m; omega)
          (by rw [ha,hb]; unfold m; omega)]
      simp [a,b]
    · rw [List.length_mergeSort,List.length_mergeSort,Nat.mul_succ]
      have ht := Nat.add_le_add ca cb
      rw [← Nat.add_mul,hl] at ht
      rw [Nat.add_assoc _ a.length b.length,hl]
      exact Nat.add_le_add_right ht _

theorem sort_work (xs : List α) :
    (mergePass le xs.length.size xs).1 = xs.mergeSort le ∧
    (mergePass le xs.length.size xs).2 ≤ xs.length * xs.length.size :=
  mergePass_spec le _ _ (Nat.lt_size_self _).le
end SortCost

section Binary
open SelectRun
variable (r : List (Request n q))

def constraints := pins (compilePins r)

def compiled (C : Margins n q) (L : Fin q → ℕ) (r : List (Request n q)) : Table :=
  if valid C L then prepare C L (constraints r) else .final []

def result (t : Table) := (read t.head (some 0)).count

theorem first : pointer p 0 (some (root C L)) = some 0 := by
  let i : Fin (keys C L p 0).length := ⟨0,by simp [keys,layer]⟩
  have he : (keys C L p 0).get i = root C L := by simp [keys,layer,i]
  have h := search_get (keys C L p 0) (sortedLT_sort _) i
  rw [he] at h
  exact congrArg some h

theorem result_eq : result (compiled C L r) = count C L (constraints r) := by
  unfold compiled count start
  split
  · rw [prepare_eq,first]; rfl
  · rfl

theorem binary_rank (hl : ∀ j, 0 < L j) (hq : 0 < q) :
    ∃ e : Fin (result (compiled C L r)) ≃ {X // verify r L C X = true},
      ∀ i, decode (compiled C L r) (some 0) i.val = bits (e i).val := by
  rw [result_eq]
  obtain ⟨e,he⟩ := ranked_panels (C := C) (L := L) (constraints r)
  have h (X : Panel n q) : checked C L (constraints r) X ↔ verify r L C X = true := by
    rw [checked_iff hl hq]
    simp only [verify,decide_eq_true_eq,constraints,pins]
    tauto
  refine ⟨e.trans ((Equiv.refl _).subtypeEquiv h),?_⟩
  intro i
  have hv : valid C L := ⟨(e i).property.1,(e i).property.2.1⟩
  have hi := he i
  unfold unrank start at hi
  rw [ite_eq_left hv,first] at hi
  rw [compiled,ite_eq_left hv,prepare_eq]
  exact hi

def expenses (C : Margins n q) (L : Fin q → ℕ) (r : List (Request n q)) : Charge :=
  let b := scale r L C
  let f := front C L r
  if valid C L then
    ⟨f.time + ledger C L (constraints r) b stageTime,
      f.peak + ledger C L (constraints r) b (fun a m c _ => stageSpace a m c)⟩
  else f

def prepTime (b : ℕ) := timeBound b + factor b b * perNode b
def prepSpace (b : ℕ) := spaceBound b + factor b b * (10 * rowBits b)

theorem preparation (hl : ∀ j, 0 < L j) (hq : 0 < q) :
    (expenses C L r).time ≤ GL L C * prepTime (scale r L C) ∧
    (expenses C L r).peak ≤ GL L C * prepSpace (scale r L C) := by
  obtain ⟨hn,hb,_⟩ := scale_spec r L C
  obtain ⟨ht,hs⟩ := front_bound (C := C) (L := L) r hq
  have ht' := ht.trans (Nat.le_mul_of_pos_left _ (volume_pos C L))
  have hs' := hs.trans (Nat.le_mul_of_pos_left _ (volume_pos C L))
  unfold expenses prepTime prepSpace
  dsimp only
  rw [Nat.mul_add,Nat.mul_add (GL L C) (spaceBound _)]
  split
  · rename_i h
    exact ⟨Nat.add_le_add ht' (ledger_bound _ hn hb hl hq h.1 stageTime
      (fun _ _ _ a b c => (stage_bound a b c).1)),
      Nat.add_le_add hs' (ledger_bound _ hn hb hl hq h.1 (fun a m c _ => stageSpace a m c)
        (fun _ _ _ a b c => (stage_bound a b c).2))⟩
  · exact ⟨ht'.trans (Nat.le_add_right _ _),hs'.trans (Nat.le_add_right _ _)⟩
end Binary

section Extraction
open SelectRun
variable (r : List (Request n q))

theorem binary_count (hl : ∀ j, 0 < L j) (hq : 0 < q) :
    result (compiled C L r) = Nat.card {X // verify r L C X = true} ∧
    (result (compiled C L r) = 0 ↔ ¬ ∃ X, verify r L C X = true) := by
  obtain ⟨e,_⟩ := binary_rank (C := C) r hl hq
  refine ⟨by simpa using Nat.card_congr e,?_⟩
  constructor
  · rintro h ⟨x,hx⟩
    have := (e.symm ⟨x,hx⟩).isLt
    omega
  · intro h
    by_contra! hn
    exact h ⟨_,(e ⟨0,Nat.pos_of_ne_zero hn⟩).property⟩

def depth : Table → ℕ
  | .final _ => 0
  | .more _ t => depth t + 1

theorem depth_build (k t : ℕ) : depth (build C L p k t) = t := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [build,depth,ih]

theorem result_width : (result (compiled C L r)).size ≤ n*q+1 := by
  rw [result_eq]
  exact Nat.size_le.mpr (entry_width _ _ _ _ (live_start _))

/-- Each recursive call reads a parent and a child, compares and subtracts
a rank, advances the address and writes one bit. Include the root read. -/
def decodeBill (b : ℕ) (t : Table) := (depth t+1)*(8*rowBits b+1)
def rankCap (b : ℕ) := (b*b+1)*(8*rowBits b+1)
def drawCap (b : ℕ) := 2*(3*(b*b+1)+2) + rankCap b

theorem rank_bound :
    decodeBill (scale r L C) (compiled C L r) ≤ rankCap (scale r L C) := by
  obtain ⟨hn,hq,_⟩ := scale_spec r L C
  have hd : depth (compiled C L r) ≤ n*q := by
    unfold compiled
    split
    · rw [prepare_eq,depth_build]
    · exact Nat.zero_le _
  unfold decodeBill rankCap
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (hd.trans (Nat.mul_le_mul hn hq)) le_rfl)

open UniformCost in
theorem draws (hl : ∀ j, 0 < L j) (hq : 0 < q) (hn : 0 < result (compiled C L r)) :
    let N := result (compiled C L r)
    let b := scale r L C
    (∃ e : Fin N ≃ {X // verify r L C X = true},
      (∀ i, decode (compiled C L r) (some 0) i.val = bits (e i).val) ∧
      ∀ t (xs : Fin t → {X // verify r L C X = true}),
        HasSum (fun k : Fin t → ℕ => ∏ j, PrefixDecode.mass e (xs j) (k j))
          ((1 / (N : ℝ))^t)) ∧
    HasSum (fun k : ℕ => (1 - accept N)^k * charge N) (charge N / accept N) ∧
    charge N / accept N + decodeBill b (compiled C L r) ≤ (drawCap b : ℝ) := by
  obtain ⟨e,he⟩ := binary_rank (C := C) r hl hq
  obtain ⟨hs,hc⟩ := PrefixDecode.expected_cost hn
  refine ⟨⟨e,he,fun _ xs => PrefixDecode.independent hn e xs⟩,hs,?_⟩
  obtain ⟨ha,hb,_⟩ := scale_spec r L C
  have hw : UniformCost.width (result (compiled C L r)) ≤ scale r L C * scale r L C + 1 := by
    apply Nat.size_le.mpr
    exact lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.size_le.mp ((result_width (C := C) (L := L) r).trans (by gcongr)))
  have hp : charge (result (compiled C L r)) ≤ 3*(scale r L C * scale r L C+1)+2 := by
    unfold charge
    omega
  dsimp only [drawCap]
  push_cast
  apply le_trans (add_le_add hc.le le_rfl)
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left 2 hp) (rank_bound (C := C) (L := L) r)
end Extraction

section Polynomial
open SelectRun ComplexityClasses
local infixl:65 " +ₚ " => Poly.add
local infixl:70 " *ₚ " => Poly.mul

theorem polynomials : FixedPoly prepTime ∧ FixedPoly prepSpace ∧
    FixedPoly rankCap ∧ FixedPoly drawCap := by
  obtain ⟨⟨pt,ht⟩,⟨ps,hs⟩⟩ := preparation_polynomials
  let x := Poly.size
  let c := Poly.const
  let f := (x *ₚ x +ₚ c 1) *ₚ (c 2 *ₚ (x +ₚ c 1))
  let a := f +ₚ x *ₚ (c 4 *ₚ x) +ₚ c 1
  let w := a +ₚ x +ₚ x +ₚ x *ₚ x +ₚ x +ₚ c 4
  let row := (c 4 *ₚ x +ₚ c 16) *ₚ w
  let v := (c 8 *ₚ (x *ₚ x +ₚ c 4 *ₚ x +ₚ c 8) +ₚ c 2 *ₚ (a +ₚ c 1) *ₚ c 12 +ₚ
    c 2 *ₚ (c 8 *ₚ (a +ₚ c 1 +ₚ c 1) +ₚ c 4)) *ₚ row
  let rank := (x *ₚ x +ₚ c 1) *ₚ (c 8 *ₚ row +ₚ c 1)
  refine ⟨⟨pt +ₚ f *ₚ v,?_⟩,⟨ps +ₚ f *ₚ (c 10 *ₚ row),?_⟩,⟨rank,fun _ => rfl⟩,
    ⟨c 2 *ₚ (c 3 *ₚ (x *ₚ x +ₚ c 1) +ₚ c 2) +ₚ rank,fun _ => rfl⟩⟩
  · intro b
    exact congrArg (· + factor b b * perNode b) (ht b)
  · intro b
    exact congrArg (· + factor b b * (10 * rowBits b)) (hs b)

variable (r : List (Request n q))

theorem pointer_fits (hl : ∀ j, 0 < L j) (hq : 0 < q) (h : Local C)
    {k : ℕ} {s : Key C L} (hs : s ∈ layer C L p k) :
    let b := scale r L C
    (search (keys C L p k) s).size ≤ unitBits b ∧
    (candidates p k (keys C L p k)).length.size ≤ unitBits b ∧
    (∑ j, L j).size ≤ unitBits b := by
  obtain ⟨hn,hb,_,hw,_⟩ := scale_spec r L C
  have ha := (layer_width p hl hq h k).trans (sizes hn hb).1
  have hi : search (keys C L p k) s < (keys C L p k).length :=
    List.getElem?_eq_some_iff.mp (address p k s hs) |>.choose
  have hx := Nat.size_le.mpr (hi.trans (Nat.size_le.mp ha))
  have hc : (candidates p k (keys C L p k)).length.size ≤ addr (scale r L C) (scale r L C)+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.size_le.mp ha
    have := candidates_length p k (keys C L p k)
    omega
  have := total_width L _ hw
  dsimp only [unitBits,SparseCost.word]
  omega

theorem compiled_expand (hm : Matches layout M C) (hq : 0 < q) :
    ∃ e : Fin (result (compiled C (len layout) r)) ≃
      {X // realizes (expand layout X) M ∧ Satisfies r X},
      ∀ i, decode (compiled C (len layout) r) (some 0) i.val = bits (e i).val := by
  obtain ⟨e,he⟩ := binary_rank (C := C) r (positive layout) hq
  have h (X : Panel n q) : verify r (len layout) C X = true ↔
      realizes (expand layout X) M ∧ Satisfies r X := by
    rw [verify_layout,expand_iff layout hm]
  exact ⟨e.trans ((Equiv.refl _).subtypeEquiv h),he⟩
end Polynomial

section Meter
abbrev Price := ℕ → ℕ → ℕ → ℕ → ℕ

/-- One projection of the time/space reservation. At the last layer both
candidate and child arrays are empty. Keep all layer reservations live. -/
def metered (p : Costs.Pins n q) (b : ℕ) (price : Price) :
    ℕ → ℕ → List (Key C L) → Table × ℕ
  | k, 0, xs => (run C L p k 0 xs,price b xs.length 0 0)
  | k, t+1, xs =>
    let cs := candidates p k xs
    let ys := unique (mergePass (fun a b => decide (a ≤ b)) cs.length.size cs).1
    let child := metered p b price (k+1) t ys
    let bank := xs.map fun s =>
      let ptr := fun bit => (next p k (some s) bit).map (search ys)
      ⟨(read child.1.head (ptr false)).count + (read child.1.head (ptr true)).count,ptr⟩
    (.more bank child.1,price b xs.length cs.length ys.length.size + child.2)

def reservation (C : Margins n q) (L : Fin q → ℕ) (p : Costs.Pins n q)
    (b : ℕ) (price : Price) (k : ℕ) :=
  price b (keys C L p k).length (candidates p k (keys C L p k)).length
    (keys C L p (k+1)).length.size

theorem metered_eq (b : ℕ) (price : Price) (k t : ℕ) (hk : k+t = n*q) :
    metered p b price k t (keys C L p k) =
      (run C L p k t (keys C L p k),
        ∑ i : Fin (t+1), reservation C L p b price (k+i.val)) := by
  induction t generalizing k with
  | zero =>
    have hx (xs : List (Key C L)) : candidates p k xs = [] := by
      simp [candidates,next,show ¬ k < n*q by omega]
    have hy : keys C L p (k+1) = [] := by
      rw [← forward,hx]
      simp [arrange,unique]
    simp [metered,reservation,hx,hy]
  | succ t ih =>
    have he (xs : List (Key C L)) :
        unique (mergePass (fun a b => decide (a ≤ b)) xs.length.size xs).1 = arrange xs := by
      rw [(sort_work _ _).1]; rfl
    rw [metered,run,Fin.sum_univ_succ]
    dsimp only
    rw [he,forward,ih _ (by omega)]
    have ha (i : Fin (t+1)) : k + i.succ.val = k+1+i.val := by simp; omega
    simp only [ha,Fin.val_zero,Nat.add_zero,reservation]

theorem metered_root (b : ℕ) (price : Price) :
    metered p b price 0 (n*q) [root C L] = (prepare C L p,ledger C L p b price) := by
  have h := metered_eq (C := C) (L := L) p b price 0 (n*q) (by omega)
  rw [show keys C L p 0 = [root C L] by simp [keys,layer]] at h
  simpa only [Nat.zero_add,prepare,ledger,reservation] using h
end Meter

end TemporalFiber.SparseRun
