module
public import TemporalFiber.SelectRun
public import TemporalFiber.Costs
public import TemporalFiber.PrefixDecode

@[expose] public section
noncomputable section
namespace TemporalFiber.DenseRun
open RowTableCost MinimumBox Costs
open scoped Classical

variable {n T : ℕ} (M : Margins n T)

/-- Keep the selected cells in their greedy order. The first residual
is the least significant digit of the mixed-radix address. -/
def residualBox : (xs : List (Cell T)) →
    ((i : Fin xs.length) → Fin (1 + cost M (xs.get i))) ≃ Box (radices M xs)
  | [] => {
      toFun := fun _ => (0 : Fin 1)
      invFun := fun _ i => Fin.elim0 i
      left_inv := by intro x; funext i; exact Fin.elim0 i
      right_inv := by intro x; exact Subsingleton.elim (α := Fin 1) _ _ }
  | x::xs =>
    (Fin.consEquiv (fun i : Fin (xs.length+1) =>
      Fin (1 + cost M ((x::xs).get i)))).symm.trans
      ((Equiv.prodComm _ _).trans ((residualBox xs).prodCongr (Equiv.refl _)))

abbrev Residual := (i : Fin (greedy M).length) → Fin (1 + targets M i)
abbrev State := ((Fin (n*T+1) × Fin (T+1)) × Option Bool) × Residual M
abbrev Addr := Fin (layers n T * Gstar M)

def tag : Option Bool ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun i := if i.val = 0 then none else some (decide (i.val = 2))
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by decide

def addr : State M ≃ Addr M :=
  ((((Equiv.refl _).prodCongr tag).prodCongr (residualBox M (greedy M))).trans
    (address n T (radices M (greedy M))))

def root : State M :=
  (((0,0),none),fun i => ⟨targets M i,by omega⟩)

theorem earlier {a b : ℕ} {x y : Fin a} (h : x < y) (u v : Fin b) :
    finProdFinEquiv (x,u) < finProdFinEquiv (y,v) := by
  change u.val + b*x.val < v.val + b*y.val
  have e := Nat.mul_le_mul_left b (show x.val + 1 ≤ y.val from h)
  rw [Nat.mul_succ] at e
  omega

theorem child_after {s t : State M} (h : s.1.1.1 < t.1.1.1) :
    addr M s < addr M t := by
  exact earlier (earlier (earlier h s.1.1.2 t.1.1.2) (tag s.1.2) (tag t.1.2))
    (pack _ (residualBox M _ s.2)) (pack _ (residualBox M _ t.2))

def sweep := (List.finRange (layers n T * Gstar M)).reverse

theorem once : (sweep M).Nodup ∧ ∀ s : State M, addr M s ∈ sweep M :=
  ⟨by simp [sweep,List.nodup_finRange],fun _ => List.mem_reverse.mpr (List.mem_finRange _)⟩

theorem shape (h : Local M) :
    1 ≤ Gstar M ∧ Gstar M ≤ (n+1)^(greedy M).length ∧ (greedy M).length ≤ 4*T := by
  obtain ⟨hr,hd⟩ := limits M h (greedy M) (select_sublist proj (ordered M))
  have hc := capacity _ _ hr
  rw [radices,List.length_map] at hd
  rw [radices,List.length_map] at hc
  exact ⟨hc.1,hc.2,hd⟩

/-- The one-past-the-end index encodes a rejected branch. -/
def pointer (s : Option (State M)) :=
  match s with
  | none => layers n T * Gstar M
  | some x => (addr M x).val

theorem pointer_width (h : Local M) (s : Option (State M)) :
    (pointer M s).size ≤ width n T := by
  obtain ⟨_,hg,hd⟩ := shape M h
  apply address_width _ hg hd
  cases s with
  | none => exact le_rfl
  | some x => exact (addr M x).isLt.le

def arity (a : Addr M) :=
  if ((addr M).symm a).1.1.1.val = n*T then 0 else 2

def buildCost :=
  ((sweep M).map fun i => slot (greedy M).length (width n T) (arity M i)).sum +
    (transfer (width n T) + width n T)

theorem build_bound (h : Local M) : buildCost M ≤ budget n T * Gstar M := by
  obtain ⟨hg,_,hd⟩ := shape M h
  rw [buildCost,sweep,List.map_reverse,List.sum_reverse,← List.ofFn_eq_map,List.sum_ofFn]
  exact build_time hg hd (arity M) (by intro i; unfold arity; split <;> decide)

theorem space_bound (h : Local M) :
    (sweep M).length * (4 * width n T) + ((greedy M).length+12) * width n T ≤
      (layers n T * (4 * width n T) + (4*T+12) * width n T) * Gstar M := by
  rw [sweep,List.length_reverse,List.length_finRange]
  exact space (shape M h).1 (shape M h).2.2

variable (p : Pins n T)

def pos (s : State M) := s.1.1.1.val

/-- Even unused cells of the rectangular table have a defined transition.
The row counter is reset at a row boundary. -/
def child (s : State M) (b : Bool) : Option (State M) :=
  if h : pos M s < n*T then
    have ht : 0 < T := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    let i : Fin n := ⟨pos M s / T,(Nat.div_lt_iff_lt_mul ht).mpr h⟩
    let j : Fin T := ⟨pos M s % T,Nat.mod_lt _ ht⟩
    let u := s.1.1.2.val + b.toNat
    let d := RowDP.tick (greedy M).get j s.1.2 b
    if ok : p i j b ∧ u ≤ M.r i ∧ M.r i ≤ u + (T-1-j.val) ∧
        (∀ f, d f ≤ (s.2 f).val) ∧ u ≤ T then
      let last := j.val + 1 = T
      let r : Fin (T+1) := if last then 0 else ⟨u,Nat.lt_succ_of_le ok.2.2.2.2⟩
      some (((⟨pos M s + 1,Nat.succ_lt_succ h⟩,r),if last then none else some b),
        fun f => ⟨(s.2 f).val - d f,lt_of_le_of_lt (Nat.sub_le _ _) (s.2 f).isLt⟩)
    else none
  else none

theorem advances {s t : State M} {b : Bool} (e : child M p s b = some t) :
    pos M t = pos M s + 1 ∧ addr M s < addr M t := by
  unfold child at e
  split at e
  · dsimp only at e
    split at e
    · cases e
      exact ⟨rfl,child_after M (Nat.lt_succ_self _)⟩
    · contradiction
  · contradiction


structure Entry where
  zero : ℕ
  one : ℕ
  leftCount : ℕ
  total : ℕ

abbrev Table := Addr M → Entry

def accept (s : State M) := decide (∀ f, (s.2 f).val = 0)

def next (s : Option (State M)) (b : Bool) := s.bind (fun x => child M p x b)

def paths (d : ℕ) := RowTableCost.count (next M p) (fun s => s.any (accept M)) d

theorem rejected (d : ℕ) : paths M p d none = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change paths M p d none + paths M p d none = 0
    rw [ih]

def value (s : State M) := paths M p (n*T-pos M s) (some s)

def fetch (t : Table M) : Option (State M) → ℕ
  | none => 0
  | some s => (t (addr M s)).total

def fill (t : Table M) (s : State M) : Entry :=
  if pos M s = n*T then
    ⟨pointer M none,pointer M none,0,if accept M s then 1 else 0⟩
  else
    let l := child M p s false
    let r := child M p s true
    let a := fetch M t l
    ⟨pointer M l,pointer M r,a,a + fetch M t r⟩

def write (t : Table M) (i : Addr M) :=
  Function.update t i (fill M p t ((addr M).symm i))

def empty : Table M := fun _ => ⟨0,0,0,0⟩
def table := (sweep M).foldl (write M p) (empty M)

def Correct (t : Table M) (s : State M) :=
  let e := t (addr M s)
  e.total = value M p s ∧
    (pos M s < n*T →
      e.zero = pointer M (child M p s false) ∧
      e.one = pointer M (child M p s true) ∧
      e.leftCount = paths M p (n*T-pos M s-1) (child M p s false))

theorem fill_ok (t : Table M) (s : State M)
    (ht : ∀ u, addr M s < addr M u → Correct M p t u) :
    Correct M p (write M p t (addr M s)) s := by
  have rd (b : Bool) : fetch M t (child M p s b) =
      paths M p (n*T-pos M s-1) (child M p s b) := by
    cases e : child M p s b with
    | none => exact (rejected M p _).symm
    | some u =>
      obtain ⟨hu,lt⟩ := advances M p e
      rw [fetch,(ht u lt).1,value,hu,Nat.sub_add_eq]
  simp only [Correct,write,Function.update_self,Equiv.symm_apply_apply]
  by_cases h : pos M s = n*T
  · simp [fill,h,value,paths,RowTableCost.count]
  · have hs : pos M s ≤ n*T := Nat.le_of_lt_succ s.1.1.1.isLt
    simp only [fill,ite_eq_right h,rd]
    refine ⟨?_,by simp⟩
    unfold value
    conv_rhs => rw [show n*T-pos M s = n*T-pos M s-1+1 by omega]
    rfl

theorem sweep_ok (xs : List (Addr M)) (ho : xs.Pairwise (· < ·))
    (hc : ∀ i ∈ xs, ∀ j, i < j → j ∈ xs) :
    ∀ s, addr M s ∈ xs → Correct M p (xs.reverse.foldl (write M p) (empty M)) s := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ho
    have h := ih sorted (by
      intro a ha b hb
      exact (List.mem_cons.mp (hc a (List.mem_cons_of_mem _ ha) b hb)).resolve_left
        (lt_trans (lt a ha) hb).ne')
    intro s hs
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rcases List.mem_cons.mp hs with e|e
    · subst i
      apply fill_ok
      intro u hu
      exact h u ((List.mem_cons.mp (hc _ (by simp) _ hu)).resolve_left hu.ne')
    · unfold Correct write
      rw [Function.update_of_ne (lt _ e).ne']
      exact h s e

theorem table_correct (s : State M) : Correct M p (table M p) s :=
  sweep_ok M p _ (List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))
    (fun _ _ j _ => List.mem_finRange j) s (List.mem_finRange _)

theorem stored_width (hl : Local M) (i : Addr M) :
    let e := table M p i
    e.total.size ≤ width n T ∧ (pos M ((addr M).symm i) < n*T →
      e.zero.size ≤ width n T ∧ e.one.size ≤ width n T ∧ e.leftCount.size ≤ width n T) := by
  obtain ⟨s,rfl⟩ := (addr M).surjective i
  have h := table_correct M p s
  rw [Equiv.symm_apply_apply]
  constructor
  · rw [h.1]
    exact count_width _ _ (Nat.sub_le _ _) _
  · intro hs
    obtain ⟨hz,ho,ha⟩ := h.2 hs
    rw [hz,ho,ha]
    exact ⟨pointer_width M hl _,pointer_width M hl _,
      count_width _ _ ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) _⟩

/-- Acceptance of a suffix, independently of the table layout. -/
def accepts : (d : ℕ) → Option (State M) → Word d → Prop
  | 0, s, _ => s.any (accept M) = true
  | d+1, s, w => accepts d (next M p s (w 0)) (fun i => w i.succ)

theorem cons_accepts (d : ℕ) (s : Option (State M)) (b : Bool) :
    (fun w : Word d => accepts M p (d+1) s (Fin.cons b w)) =
    accepts M p d (next M p s b) := by
  funext w
  simp [accepts]

def ranked (d : ℕ) (s : Option (State M)) := PrefixDecode.ranked (accepts M p d s)

theorem ranked_count (d : ℕ) (s : Option (State M)) :
    (ranked M p d s).count = paths M p d s := by
  induction d generalizing s with
  | zero =>
    unfold ranked
    rw [PrefixDecode.ranked]
    by_cases h : s.any (accept M) = true
    · simp [RowDP.leaf,accepts,h,paths,RowTableCost.count]
    · simp [RowDP.leaf,RowDP.dead,accepts,h,paths,RowTableCost.count]
  | succ d ih =>
    unfold ranked
    rw [PrefixDecode.ranked]
    change (PrefixDecode.ranked (fun w : Word d => accepts M p (d+1) s (Fin.cons false w))).count +
      (PrefixDecode.ranked (fun w : Word d => accepts M p (d+1) s (Fin.cons true w))).count = _
    rw [cons_accepts,cons_accepts]
    exact congrArg₂ Nat.add (ih _) (ih _)

def query (d : ℕ) (s : Option (State M)) :=
  PrefixDecode.counts (ranked M p d s) List.ofFn

theorem query_child (d : ℕ) (s : Option (State M)) (b : Bool) :
    PrefixDecode.child (query M p (d+1) s) b = query M p d (next M p s b) := by
  unfold query ranked
  rw [PrefixDecode.ranked]
  refine (PrefixDecode.children (Q := accepts M p (d+1) s)
    (Fin.consEquiv (fun _ : Fin (d+1) => Bool))
    (fun y => PrefixDecode.ranked (fun w : Word d => accepts M p (d+1) s (Fin.cons y w)))
    List.ofFn List.ofFn (by intro y w; simp [List.ofFn_succ]) b).trans ?_
  exact congrArg (fun P : Word d → Prop => PrefixDecode.counts (PrefixDecode.ranked P) List.ofFn) (cons_accepts M p d s b)

theorem query_left (d : ℕ) (s : Option (State M)) :
    query M p (d+1) s [false] = paths M p d (next M p s false) :=
  (congrFun (query_child M p d s false) []).trans
    ((PrefixDecode.root _ _).trans (ranked_count M p d _))

/-- Three word transfers per transition: both addresses and the left count.
The bit comparison, optional subtraction and output are separate. -/
def decodeBudget (n T : ℕ) : DecodeCost.Budget :=
  let w := width n T
  ⟨w,w,2 * transfer w,0⟩

theorem step_cost (b : Bool) :
    (decodeBudget n T).step b =
      6 * width n T + width n T + (if b then width n T else 0) + (width n T + 1) := by
  simp only [decodeBudget,DecodeCost.Budget.step,transfer]
  omega

def follow (t : Table M) : ℕ → ℕ → ℕ → List Bool × DecodeCost.Usage
  | 0, _, _ => ([],⟨0,0,0⟩)
  | d+1, a, i =>
    if ha : a < layers n T * Gstar M then
      let e := t ⟨a,ha⟩
      let b := decide (e.leftCount ≤ i)
      let z := follow t d (if b then e.one else e.zero)
        (if b then i - e.leftCount else i)
      (b :: z.1,DecodeCost.charge (decodeBudget n T) b z.2)
    else ([],⟨0,0,0⟩)

theorem follow_eq (d : ℕ) (s : Option (State M)) (i : ℕ)
    (hd : ∀ u, s = some u → n*T - pos M u = d) (hi : i < paths M p d s) :
    follow M (table M p) d (pointer M s) i =
      (PrefixDecode.decode d (query M p d s) i,
       PrefixDecode.usage (decodeBudget n T) d (query M p d s) i) := by
  induction d generalizing s i with
  | zero => rfl
  | succ d ih =>
    cases s with
    | none => rw [rejected] at hi; omega
    | some s =>
      have hs := hd s rfl
      have hpos : pos M s < n*T := by omega
      obtain ⟨e0,e1,el⟩ := (table_correct M p s).2 hpos
      rw [hs,Nat.add_sub_cancel] at el
      have hn (b : Bool) : ∀ u, child M p s b = some u → n*T - pos M u = d := by
        intro u e
        rw [(advances M p e).1]; omega
      change i < paths M p d (child M p s false) + paths M p d (child M p s true) at hi
      rw [follow,PrefixDecode.decode,PrefixDecode.usage]
      simp only [pointer,query_left,query_child]
      simp only [next,Option.bind_some] at *
      by_cases h : i < paths M p d (child M p s false)
      · simpa [el,e0,h,Nat.not_le.mpr h] using
          congrArg (fun z : List Bool × DecodeCost.Usage =>
            (false :: z.1,DecodeCost.charge (decodeBudget n T) false z.2))
            (ih _ i (hn false) h)
      · simpa [el,e1,h,Nat.le_of_not_lt h] using
          congrArg (fun z : List Bool × DecodeCost.Usage =>
            (true :: z.1,DecodeCost.charge (decodeBudget n T) true z.2))
            (ih _ (i - paths M p d (child M p s false)) (hn true) (by omega))

def size := (table M p (addr M (root M))).total

theorem size_eq : size M p = paths M p (n*T) (some (root M)) :=
  (table_correct M p (root M)).1

def rankEquiv : Fin (size M p) ≃ {w // accepts M p (n*T) (some (root M)) w} :=
  (finCongr ((size_eq M p).trans (ranked_count M p _ _).symm)).trans
    (ranked M p _ _).decode

def unrank (i : Fin (size M p)) :=
  follow M (table M p) (n*T) (pointer M (some (root M))) i.val

theorem unrank_spec (i : Fin (size M p)) :
    (unrank M p i).1 = List.ofFn (rankEquiv M p i).val ∧
    DecodeCost.Fits (decodeBudget n T) (n*T) (unrank M p i).2 := by
  have hi : i.val < paths M p (n*T) (some (root M)) := (size_eq M p) ▸ i.isLt
  have e := follow_eq M p (n*T) (some (root M)) i.val
    (by intro u hu; cases hu; rfl) hi
  rw [unrank,e]
  exact ⟨PrefixDecode.ranked_correct _ (finCongr
    ((size_eq M p).trans (ranked_count M p _ _).symm) i),PrefixDecode.usage_fits _ _ _ _⟩

theorem zero_iff :
    size M p = 0 ↔ ¬ ∃ w, accepts M p (n*T) (some (root M)) w := by
  rw [size_eq,← ranked_count]
  exact RowDP.Ranked.empty _

theorem uniform (hn : 0 < size M p) (w : {w // accepts M p (n*T) (some (root M)) w}) :
    HasSum (PrefixDecode.mass (rankEquiv M p) w) (1 / (size M p : ℝ)) :=
  PrefixDecode.one_draw hn _ _

theorem draw_bound (i : Fin (size M p)) :
    (unrank M p i).2.branches = n*T ∧
    rankTime (size M p) + ((unrank M p i).2.time : ℝ) ≤
      (retryBound (n*T) : ℝ) + ↑(n*T*(decodeBudget n T).step true) ∧
    (unrank M p i).2.peak ≤ (decodeBudget n T).work := by
  obtain ⟨hb,ht,hw⟩ := (unrank_spec M p i).2
  have hn : size M p ≤ 2^(n*T) := by
    rw [size_eq]
    exact count_le _ _ _ _
  exact ⟨hb,add_le_add (rank_bound hn).1 (Nat.cast_le.mpr ht),hw⟩


/-- Record a bit-operation budget at exactly the writes executed by the sweep. -/
def metered {S I : Type} (writeOne : S → I → S) (bill : I → ℕ)
    (st : S × ℕ) (i : I) := (writeOne st.1 i,st.2 + bill i)

theorem metered_eq {S I : Type} (writeOne : S → I → S) (bill : I → ℕ)
    (xs : List I) (s : S) (initial : ℕ) :
    xs.foldl (metered writeOne bill) (s,initial) =
      (xs.foldl writeOne s,initial + (xs.map bill).sum) := by
  induction xs generalizing s initial with
  | nil => simp
  | cons i xs ih => simp only [List.foldl_cons,metered,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

def build :=
  let w := width n T
  let st := (sweep M).foldl
    (metered (write M p) (fun i => slot (greedy M).length w (arity M i))) (empty M,0)
  (st.1, st.2 + (transfer w + w))

theorem build_eq : build M p = (table M p,buildCost M) := by
  simp [build,metered_eq,table,buildCost]

theorem build_spec (h : Local M) :
    (∀ s, Correct M p (build M p).1 s) ∧ (build M p).2 ≤ budget n T * Gstar M := by
  rw [build_eq]
  exact ⟨table_correct M p,build_bound M h⟩


def reads (s : Option (State M)) (bits : List Bool) :=
  (bits.foldl (next M p) s).any (accept M) = true

theorem reads_none (bits : List Bool) : ¬ reads M p none bits := by
  induction bits with
  | nil => exact Bool.false_ne_true
  | cons b bs ih => exact ih

theorem accepts_iff (d : ℕ) (s : Option (State M)) (w : Word d) :
    accepts M p d s w ↔ reads M p s (List.ofFn w) := by
  induction d generalizing s with
  | zero => simp [accepts,reads]
  | succ d ih =>
    rw [accepts,List.ofFn_succ]
    exact ih _ _

abbrev coord := Fin (greedy M).length
def debit := RowDP.tick (greedy M).get

theorem at_cell (s : State M) (i : Fin n) (j : Fin T)
    (hs : pos M s = i.val*T+j.val) :
    pos M s < n*T ∧ pos M s / T = i.val ∧ pos M s % T = j.val := by
  have ht : 0 < T := Nat.zero_lt_of_lt j.isLt
  have h := Nat.mul_le_mul_right T i.isLt
  rw [Nat.succ_mul] at h
  rw [hs,Nat.add_comm,Nat.mul_comm i.val T]
  exact ⟨by rw [Nat.mul_comm T]; omega,
    by rw [Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt j.isLt,zero_add],
    by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]⟩

theorem row_reads (i : Fin n) (rest : List Bool) (P : Prop) (C : coord M → ℕ)
    (hr : ∀ s : State M, pos M s = (i.val+1)*T → s.1.1.2.val = 0 → s.1.2 = none →
      (reads M p (some s) rest ↔ P ∧ ∀ f, C f = (s.2 f).val))
    {t : ℕ} (cols : Fin t → Fin T) (j : ℕ) (hj : j+t = T)
    (hc : ∀ k, (cols k).val = j+k.val) (w : Word t)
    (s : State M) (hs : pos M s = i.val*T+j) (u : ℕ) (prev : Option Bool)
    (ha : 0 < t → s.1.1.2.val = u ∧ s.1.2 = prev ∧ u ≤ j)
    (hz : t = 0 → s.1.1.2.val = 0 ∧ s.1.2 = none ∧ u = M.r i) :
    reads M p (some s) (List.ofFn w ++ rest) ↔
      RowDP.completions (fun _ : Unit => P) (fun _ => C) (fun k => p i (cols k))
        (fun k => debit M (cols k)) (M.r i) u prev (fun f => (s.2 f).val) (w,()) := by
  induction t generalizing j s u prev with
  | zero =>
    obtain ⟨ha,hb,hu⟩ := hz rfl
    have hp : pos M s = (i.val+1)*T := by rw [Nat.succ_mul]; omega
    simp [RowDP.completions,RowDP.valid,weight,RowDP.spend,hu,hr s hp ha hb]
  | succ t ih =>
    obtain ⟨hu,hv,hub⟩ := ha (by omega)
    have hj0 : (cols 0).val = j := by simpa using hc 0
    obtain ⟨hlt,hi,hj'⟩ := at_cell M s i (cols 0) (by rw [hj0,hs])
    have hstep := RowDP.step (fun _ : Unit => P) (fun _ => C) (fun k => p i (cols k))
      (fun k => debit M (cols k)) (M.r i) u prev (fun f => (s.2 f).val) (w 0)
        ((fun k : Fin t => w k.succ),())
    rw [show Fin.cons (w 0) (fun k : Fin t => w k.succ) = w by
      funext k; cases k using Fin.cases <;> simp] at hstep
    rw [hstep,List.ofFn_succ,List.cons_append]
    change reads M p (child M p s (w 0)) _ ↔ _
    rw [child,dite_eq_left hlt]
    dsimp only
    have ei : ∀ h, (⟨pos M s / T,h⟩ : Fin n) = i := fun _ => Fin.ext hi
    have ej : ∀ h, (⟨pos M s % T,h⟩ : Fin T) = cols 0 := fun _ => Fin.ext hj'
    simp only [ei,ej,hu,hv]
    simp only [hj',hj0,show T-1-j = t by omega]
    have hle : u + (w 0).toNat ≤ T := by have := Bool.toNat_le (w 0); omega
    split
    · next ok =>
      refine (ih (fun k => cols k.succ) (j+1) (by omega)
        (by intro k; rw [hc,Fin.val_succ]; omega) (fun k => w k.succ) _
        (by change pos M s + 1 = _; omega) (u+(w 0).toNat) (some (w 0)) ?_ ?_).trans ?_
      · intro ht
        simp only [ite_eq_right (by omega : ¬ j+1=T)]
        exact ⟨trivial,trivial,by have := Bool.toNat_le (w 0); omega⟩
      · intro ht
        simp only [ite_eq_left (by omega : j+1=T)]
        exact ⟨rfl,trivial,by have := ok.2.1; have := ok.2.2.1; omega⟩
      · apply (and_iff_right _).symm
        exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩
    · next bad =>
      rw [iff_false_intro (reads_none M p _)]
      exact iff_of_false id (fun h => bad ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,hle⟩)

theorem panel_reads (ht : 0 < T) {m : ℕ} (rows : Fin m → Fin n)
    (i : ℕ) (hi : i+m = n) (hr : ∀ k, (rows k).val = i+k.val)
    (X : Panel m T) (s : State M) (hs : pos M s = i*T)
    (hu : s.1.1.2.val = 0) (hv : s.1.2 = none) :
    reads M p (some s) (PrefixDecode.serial X) ↔
      RowDP.rowsOK (fun k => M.r (rows k)) (fun k => p (rows k)) X ∧
        ∀ f, RowDP.used (debit M) X f = (s.2 f).val := by
  induction m generalizing i s with
  | zero =>
    simp [PrefixDecode.serial,reads,accept,RowDP.rowsOK,RowDP.used,eq_comm]
  | succ m ih =>
    let Y : Panel m T := fun k => X k.succ
    have e := row_reads M p (rows 0) (PrefixDecode.serial Y)
      (RowDP.rowsOK (fun k => M.r (rows k.succ)) (fun k => p (rows k.succ)) Y)
      (RowDP.used (debit M) Y)
      (by
        intro t hp hu hv
        rw [hr,Fin.val_zero,Nat.add_zero] at hp
        exact ih (fun k => rows k.succ) (i+1) (by omega)
          (by intro k; rw [hr,Fin.val_succ]; omega) Y t hp hu hv)
      (fun k => k) 0 (by omega) (by simp) (X 0) s (by simp [hr,hs]) 0 none
      (fun _ => ⟨hu,hv,Nat.zero_le _⟩) (by omega)
    unfold PrefixDecode.serial at *
    rw [List.ofFn_succ,List.flatten_cons,e]
    simp only [RowDP.completions,RowDP.rowsOK,Fin.forall_fin_succ,RowDP.used,
      Fin.sum_univ_succ,Nat.zero_add,Y]
    tauto

theorem root_reads (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
    (X : Panel n T) :
    reads M p (some (root M)) (PrefixDecode.serial X) ↔ RowDP.pinned M p X := by
  rw [panel_reads M p (by omega) (fun i => i) 0 (by omega) (by simp) X (root M)
    (by simp [root,pos]) rfl rfl]
  change RowDP.rowsOK M.r p X ∧ (∀ f, RowDP.used (RowDP.tick (greedy M).get) X f =
    targets M f) ↔ _
  simp only [RowDP.spent,RowDP.rowsOK,RowDP.pinned]
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨(sufficient M ht h total X (fun i => (hr i).2)).mpr hc,fun i => (hr i).1⟩
  · rintro ⟨hx,hp⟩
    exact ⟨fun i => ⟨hp i,hx.1 i⟩,(sufficient M ht h total X hx.1).mp hx⟩

def flatten (n T : ℕ) : Panel n T ≃ Word (n*T) where
  toFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun w i j := w (finProdFinEquiv (i,j))
  left_inv X := by funext i j; simp
  right_inv w := by funext k; exact congrArg w (finProdFinEquiv.apply_symm_apply k)

theorem serial (X : Panel n T) :
    PrefixDecode.serial X = List.ofFn (flatten n T X) := by
  rw [List.ofFn_mul]
  unfold PrefixDecode.serial
  congr 2
  funext i
  congr 1
  funext j
  have he : ∀ h, (⟨i.val*T+j.val,h⟩ : Fin (n*T)) = finProdFinEquiv (i,j) := by
    intro h
    apply Fin.ext
    change _ = j.val + T*i.val
    ac_rfl
  simp only [he,flatten,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

variable (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
include ht h total

theorem flat_iff (X : Panel n T) :
    RowDP.pinned M p X ↔ accepts M p (n*T) (some (root M)) (flatten n T X) := by
  rw [accepts_iff,← serial,root_reads M p ht h total]

def solutions (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j) :
    Fin (size M p) ≃ {X // RowDP.pinned M p X} :=
  (rankEquiv M p).trans ((flatten n T).subtypeEquiv (flat_iff M p ht h total)).symm

theorem root_count : size M p = (Costs.direct M ht h total p).count :=
  Fin.equiv_iff_eq.mp ⟨(solutions M p ht h total).trans (Costs.direct M ht h total p).decode.symm⟩

theorem query_eq :
    query M p (n*T) (some (root M)) =
      PrefixDecode.counts (Costs.direct M ht h total p) PrefixDecode.serial := by
  funext bits
  unfold query
  rw [PrefixDecode.counts_actual,PrefixDecode.counts_actual]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Equiv.sum_comp ((flatten n T).subtypeEquiv (flat_iff M p ht h total))]
  apply Finset.sum_congr rfl
  intro x _
  rw [serial]
  rfl

theorem direct_decode (i : Fin (size M p)) :
    (unrank M p i).1 = PrefixDecode.serial
      ((Costs.direct M ht h total p).decode (finCongr (root_count M p ht h total) i)).val := by
  have hi : i.val < paths M p (n*T) (some (root M)) := (size_eq M p) ▸ i.isLt
  rw [unrank,follow_eq M p _ _ _ (by intro u hu; cases hu; rfl) hi,query_eq M p ht h total]
  exact PrefixDecode.direct_correct M _ _ (sufficient M ht h total) p
    (finCongr (root_count M p ht h total) i)

end TemporalFiber.DenseRun

namespace TemporalFiber.DenseRun.Setup
open MinimumBox SelectRun List
variable {n T : ℕ} (M : Margins n T)

/-- Use the same tie order as MinimumBox.ordered. -/
def sorted := sortRun M (Finset.univ.toList : List (Cell T))

theorem orientations {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) : [a,b] <+ l ∨ [b,a] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact Or.inl (.cons_cons _ (List.singleton_sublist.mpr
        ((List.mem_cons.mp hb).resolve_left hne.symm)))
    rcases List.mem_cons.mp hb with rfl|k
    · exact Or.inr (.cons_cons _ (List.singleton_sublist.mpr h))
    exact (ih h k).imp (.cons x) (.cons x)

theorem no_cross {α : Type} {a b : α} {l : List α} (hn : l.Nodup)
    (h : [a,b] <+ l) (g : [b,a] <+ l) : False := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    cases h with
    | cons _ h =>
      cases g with
      | cons _ g => exact ih ht h g
      | cons_cons _ _ => exact hx (h.subset (by simp))
    | cons_cons _ h =>
      cases g with
      | cons _ g => exact hx (g.subset (by simp))
      | cons_cons _ _ => exact hx (h.subset (by simp))

theorem sorted_eq : (sorted M).1 = ordered M := by
  let : Std.Total (cheaper M) := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans _ (cheaper M) := ⟨fun _ _ _ => Nat.le_trans⟩
  rw [sorted,(sort_spec M _).1]
  let xs : List (Cell T) := Finset.univ.toList
  have hp := List.perm_insertionSort (cheaper M) xs
  have hn := hp.nodup_iff.mpr (Finset.nodup_toList _)
  apply List.Perm.eq_of_pairwise (le := fun a b => [a,b] <+ ordered M)
    (fun _ _ _ _ hab hba => (no_cross (Costs.ordered_unique M) hab hba).elim)
  · apply List.pairwise_of_forall_sublist
    intro a b h
    have ne : a ≠ b := (List.nodup_cons.mp (hn.sublist h)).1 ∘ (fun e => by simp [e])
    have hab : cost M a ≤ cost M b :=
      (List.pairwise_insertionSort (cheaper M) xs).forall_sublist h
    rcases orientations (l := xs) (a := a) (b := b) (by simp [xs]) (by simp [xs]) ne with e|e
    · exact List.pair_sublist_mergeSort (le := fun i j => decide (cost M i ≤ cost M j))
        (fun i j k => by simp; omega) (fun i j => by simp; omega) (by simpa using hab) e
    · rcases orientations (ordered_all M a) (ordered_all M b) ne with g|g
      · exact g
      · have hb : cheaper M b a := (ordered_sorted M).forall_sublist g
        exact (no_cross hn h (List.pair_sublist_insertionSort hb e)).elim
  · exact List.pairwise_of_forall_sublist fun e => e
  · exact hp.trans (List.mergeSort_perm _ _).symm
def chosen := selectCells (fun _ : Fin T => 1) (sorted M).1

theorem chosen_eq : chosen M = greedy M := by
  rw [chosen,sorted_eq,selectCells_eq]
  unfold Compressed.project greedy proj
  rw [unit_space]

def sequence := seeds T ++ (sorted M).1.map SelectRun.tag

theorem length_eq : (sequence M).length = rowsN T := by
  simp [sequence,sorted_eq,ordered,seeds,rowsN,Cell,Boundary]
  omega

def ops := (sequence M).length * (columns T).length +
  (runRows (fun _ => 1) (sequence M)).length * (5*area T)

open SelectionCost in
theorem trace {B : ℕ} (ht : 0 < T) (hb : T ≤ B) :
    let l := fun _ : Fin T => 1
    Trace (columns T) (SelectionCost.width (2*T) B) (area T) (matrix l) 1 (sequence M)
      (runRows l (sequence M)) (ops M) ∧ (runRows l (sequence M)).length ≤ 2*T := by
  have hi : Function.Injective (Fin.elim0 : Fin 0 → Coord T) := fun i => Fin.elim0 i
  have hl : ∀ _ : Fin T, Nat.size 1 ≤ B := fun _ => by simp; omega
  simpa only [pivotDet, Matrix.det_isEmpty, Fintype.card_fin, Nat.zero_add,
    SelectionCost.dim ht, ops, runRows, freeze_eq] using
    sweep_trace (columns T) columns_all (area T)
      (matrix_bound (fun _ : Fin T => 1) hl) (initial _) hi (sequence M)

def steps := 32*(rowsN T + 2*T + area T + (sorted M).2 + ops M + 1)

theorem steps_bound {b : ℕ} (ht : 0 < T) (hb : T ≤ b) :
    steps M ≤ stepsCap b ∧ selectionSlots T ≤ slotsCap b := by
  have hm : rowsN T ≤ 4*b+2 := by unfold rowsN; omega
  have hd : 2*T ≤ 2*b := by omega
  have hk := (trace M ht hb).2.trans hd
  have hs : (sorted M).2 ≤ (4*b+2)*(4*b+2) := by
    have h := (sort_spec M (Finset.univ.toList : List (Cell T))).2
    rw [SelectionCost.sort_exact] at h
    have he : (Finset.univ.toList : List (Cell T)).length ≤ 4*b+2 := by
      simp [Cell,Boundary]; omega
    exact h.trans (Nat.mul_le_mul he he)
  constructor
  · unfold steps ops stepsCap area
    rw [length_eq,columns_length ht]
    dsimp only
    gcongr
  · unfold selectionSlots slotsCap area
    gcongr


/-- The pins are already a random-access table. The elimination and the
dense sweep use the identical ordered list of selected coordinates. -/
def setupCost := bill ([] : List (Request n T)) (n+T) (steps M) (selectionSlots T)

theorem setup_bound (ht : 2 ≤ T) :
    (setupCost M).time ≤ timeBound (n+T) ∧ (setupCost M).peak ≤ spaceBound (n+T) := by
  obtain ⟨h₁,h₂⟩ := steps_bound M (by omega) (Nat.le_add_left T n)
  exact bill_bound _ (by omega) (by omega) (by simp) h₁ h₂

def preparation (p : Costs.Pins n T) : Charge :=
  (setupCost M).thenRun ⟨(build M p).2,
    (sweep M).length * (4 * RowTableCost.width n T) +
    ((greedy M).length+12) * RowTableCost.width n T⟩ (setupCost M).peak

theorem preparation_bound (ht : 2 ≤ T) (h : Local M) (p : Costs.Pins n T) :
    let w := RowTableCost.width n T
    (preparation M p).time ≤ (timeBound (n+T) + RowTableCost.budget n T) * Gstar M ∧
    (preparation M p).peak ≤ (spaceBound (n+T) + RowTableCost.layers n T * (4*w) +
      (4*T+12)*w) * Gstar M := by
  have hg := (shape M h).1
  have ht' := (setup_bound M ht).1.trans (Nat.le_mul_of_pos_right _ hg)
  have hs := (setup_bound M ht).2.trans (Nat.le_mul_of_pos_right _ hg)
  dsimp only [preparation,Charge.thenRun]
  rw [Nat.add_mul (timeBound _),Nat.add_assoc (spaceBound _),Nat.add_mul (spaceBound _)]
  exact ⟨Nat.add_le_add ht' (build_spec M p h).2,
    max_le (hs.trans (Nat.le_add_right _ _)) (Nat.add_le_add hs (space_bound M h))⟩

end TemporalFiber.DenseRun.Setup

namespace TemporalFiber.DenseRun
open MinimumBox Costs
open scoped Classical
variable {n T : ℕ} (M : Margins n T) (p : Pins n T)
  (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
include ht h total

theorem empty_iff : size M p = 0 ↔ ¬ ∃ X, RowDP.pinned M p X := by
  rw [root_count M p ht h total]
  exact RowDP.Ranked.empty _

theorem draws {r : ℕ} (hn : 0 < size M p) (xs : Fin r → {X // RowDP.pinned M p X}) :
    HasSum (fun k : Fin r → ℕ =>
      ∏ j, PrefixDecode.mass (solutions M p ht h total) (xs j) (k j))
        ((1 / (size M p : ℝ))^r) :=
  PrefixDecode.independent hn _ _

end TemporalFiber.DenseRun
