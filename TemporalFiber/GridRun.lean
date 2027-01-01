module
public import TemporalFiber.Streaming
public import TemporalFiber.StreamCost
public import TemporalFiber.Costs

@[expose] public section
namespace TemporalFiber.GridRun
open Finset Difference
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℕ)

def loop (step : ℕ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, z => z
  | k+1, z => loop step k (step k z)

def scan (f : (ι → ℕ) → ℤ) : List ι → (ι → ℕ) → ℤ → ℤ
  | [], a, z => z + f a
  | i :: l, a, z => loop (fun k => scan f l (Function.update a i k)) (b i + 1) z

theorem scan_sum (f : (ι → ℕ) → ℤ) (l : List ι) (hl : l.Nodup)
    (a : ι → ℕ) (ha : a ∈ grid b) (z : ℤ) :
    scan b f l a z = z + ∑ x ∈ grid b, if ∀ j, j ∉ l → x j = a j then f x else 0 := by
  induction l generalizing a z with
  | nil =>
    simp [scan, ← funext_iff, ha]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    have aux (k : ℕ) (hk : k ∈ range (b i + 1)) : Function.update a i k ∈ grid b := by
      rw [grid, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst j; simpa using hk
      · rw [Function.update_of_ne hj]; exact Fintype.mem_piFinset.mp ha j
    unfold scan
    generalize hm : b i + 1 = m
    have go (r : ℕ) (hr : r ≤ m) (w : ℤ) :
        loop (fun k => scan b f l (Function.update a i k)) r w =
        w + ∑ k ∈ range r, ∑ x ∈ grid b,
          if ∀ j, j ∉ l → x j = Function.update a i k j then f x else 0 := by
      induction r generalizing w with
      | zero => simp [loop]
      | succ r ihr =>
        rw [loop, ihr (by omega), ih hn _ (aux r (mem_range.mpr (by omega))), sum_range_succ]
        ring
    rw [go m le_rfl, sum_comm]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    have hx' : x i ∈ range m := hm ▸ Fintype.mem_piFinset.mp hx i
    rw [sum_eq_single_of_mem (x i) hx']
    · have eq : (∀ j, j ∉ l → x j = Function.update a i (x i) j) ↔
          (∀ j, j ∉ i :: l → x j = a j) := by
        simp only [List.mem_cons, not_or]
        constructor
        · intro h j hj
          simpa [hj.1] using h j hj.2
        · intro h j hj
          by_cases e : j = i
          · simp [e]
          · rw [Function.update_of_ne e]; exact h j ⟨e,hj⟩
      simp only [eq]
    · intro k _ hk
      apply ite_eq_right
      intro h
      exact hk (by simpa using (h i hi).symm)

theorem full_scan (f : (ι → ℕ) → ℤ) :
    scan b f univ.toList 0 0 = ∑ x ∈ grid b, f x := by
  rw [scan_sum b f _ (nodup_toList _) _ (by simp [grid, Fintype.mem_piFinset])]
  simp

theorem scan_ones :
    scan b (fun _ => 1) univ.toList 0 0 = (↑(∏ i, (b i + 1)) : ℤ) := by
  rw [full_scan]
  simp [grid, Fintype.card_piFinset]

open Streaming
noncomputable section
variable {n T : ℕ} (M : Margins n T) (s : ι → RowDP.Cell T)
    (pins : Fin n → Fin T → Bool → Prop)

open scoped Classical

abbrev Coeff (K : ℕ) := Vector ℤ (K+1)
abbrev Layer (m K : ℕ) := Vector (Coeff K × Coeff K) (m+1)

def read {m K : ℕ} (v : Layer m K) (u : Fin (m+1)) (y : Bool) : Coeff K :=
  if y then v[u].2 else v[u].1

variable (a : ι → ℕ) (K r : ℕ)

/-- A monomial transition reads at most one coefficient per output. -/
def shift (e : ι → ℕ) (q : Fin (K+1) → ℤ) (j : Fin (K+1)) : ℤ :=
  if degree e ≤ j.val then value a e * q ⟨j.val - degree e, by omega⟩ else 0

omit [DecidableEq ι] in
theorem shift_eq (e : ι → ℕ) (q : Fin (K+1) → ℤ) (j : Fin (K+1)) :
    shift a K e q j = convolution (prefixCoeffs K (term a e)) q j := by
  unfold convolution shift
  symm
  by_cases h : degree e ≤ j.val
  · rw [sum_eq_single_of_mem (degree e, j.val - degree e) (mem_antidiagonal.mpr (by dsimp; omega))]
    · simp [h, show degree e ≤ K by omega, show j.val - degree e ≤ K by omega,
        prefixCoeffs, term, Polynomial.coeff_monomial]
    · rintro ⟨u,v⟩ huv hne
      have he : u + v = j.val := mem_antidiagonal.mp huv
      have hu : u ≠ degree e := by
        intro eq
        apply hne
        exact Prod.ext eq (show v = j.val - degree e by omega)
      simp [prefixCoeffs, term, Polynomial.coeff_monomial, hu]
  · rw [ite_eq_right (fun he => (h he).elim)]
    apply sum_eq_zero
    rintro ⟨u,v⟩ huv
    have he : u + v = j.val := mem_antidiagonal.mp huv
    have hu : u ≠ degree e := by omega
    simp [prefixCoeffs, term, Polynomial.coeff_monomial, hu]

def step {m t : ℕ} (pin : Fin (t+1) → Bool → Prop) (d : RowDP.Charge ι (t+1))
    (v : Layer (m+1) K) (p : Option Bool) (u : Fin (m+1)) : Coeff K :=
  Vector.ofFn fun j => ∑ y : Bool, if pin 0 y then
    shift a K (d 0 p y)
      (read v ⟨u.val + y.toNat, by cases y <;> simp; omega⟩ y).get j else 0

/-- After m bits the weight is at most m. Only the next layer is read. -/
def layers : ∀ {t : ℕ}, (Fin t → Bool → Prop) → RowDP.Charge ι t →
    (m : ℕ) → Layer m K
  | 0, _, _, _ => Vector.ofFn fun u =>
    let c := Vector.ofFn (prefixCoeffs K (if u.val = r then 1 else 0))
    (c, c)
  | _+1, pin, d, m =>
    let v := layers (RowDP.tail pin) (RowDP.tail d) (m+1)
    Vector.ofFn fun u => (step a K pin d v (some false) u, step a K pin d v (some true) u)

@[simp] private theorem get_tab {k : ℕ} (f : Fin k → ℤ) (j : Fin k) :
    (Vector.ofFn f).get j = f j := by
  simp [Vector.get]
  rfl

omit [DecidableEq ι] in
theorem layers_eq {t : ℕ} (pin : Fin t → Bool → Prop) (d : RowDP.Charge ι t)
    (m : ℕ) (u : Fin (m+1)) (y : Bool) :
    (read (layers a K r pin d m) u y).get = path a K r pin d (some y) u.val := by
  induction t generalizing m y with
  | zero => funext j; cases y <;> simp [layers, read, path]
  | succ t ih =>
    have e : read (layers a K r pin d m) u y =
        step a K pin d (layers a K r (RowDP.tail pin) (RowDP.tail d) (m+1)) (some y) u := by
      cases y <;> simp [layers, read]
    rw [e]
    funext j
    simp only [step, shift_eq, get_tab, ih, path]

def row : ∀ {t : ℕ}, (Fin t → Bool → Prop) → RowDP.Charge ι t → Coeff K
  | 0, _, _ => Vector.ofFn (prefixCoeffs K (if 0 = r then 1 else 0))
  | _+1, pin, d => step a K pin d (layers a K r (RowDP.tail pin) (RowDP.tail d) 1)
      none (0 : Fin 1)

omit [DecidableEq ι] in
theorem row_eq {t : ℕ} (pin : Fin t → Bool → Prop) (d : RowDP.Charge ι t) :
    (row a K r pin d).get = path a K r pin d none 0 := by
  funext j
  cases t <;> simp [row, step, shift_eq, layers_eq, path]

/-- A row is consumed immediately by the truncated convolution. -/
def rolling (d : RowDP.Charge ι T) : List (Fin n) → Coeff K
  | [] => Vector.ofFn (prefixCoeffs K 1)
  | i :: is =>
    let acc := rolling d is
    let c := row a K (M.r i) (pins i) d
    Vector.ofFn (convolution c.get acc.get)

omit [DecidableEq ι] in
theorem rolling_eq (d : RowDP.Charge ι T) (is : List (Fin n)) :
    (rolling M pins a K d is).get = point a K M pins d is := by
  induction is with
  | nil => funext j; simp [rolling, point]
  | cons i is ih =>
    funext j
    rw [rolling, get_tab, row_eq, ih]
    rfl

/-- Slots for consecutive row layers and both product vectors. The first
    transition (no previous bit) uses just one output vector. -/
theorem adjacent_slots (m : ℕ) (hm : m+1 ≤ T) (hk : K ≤ n*T) :
    (2*(m+1) + 2*(m+2))*(K+1) + 2*(K+1) ≤
      2 * StreamCost.layer n T + 2*(n*T+1) := by
  unfold StreamCost.layer
  rw [← Nat.mul_assoc 2 (2*(T+1)) (n*T+1)]
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
    (Nat.mul_le_mul_left _ (by omega))

def numerator : ℤ :=
  scan b (fun a => signWeight b a *
    (rolling M pins a (degree b) (RowDP.tick s) univ.toList).get ⟨degree b, by omega⟩)
    univ.toList 0 0

theorem numerator_eq (hs : RowDP.Sufficient M s b) :
    numerator b M s pins = scale b * (Nat.card (solutions M pins) : ℤ) := by
  unfold numerator
  simp only [rolling_eq]
  rw [full_scan, ← count_paths, ← Nat.card_congr (stream b M s hs pins),
    Nat.card_fin, recount_eq]

theorem count_eq (hs : RowDP.Sufficient M s b) :
    (numerator b M s pins / scale b).toNat = Nat.card (solutions M pins) := by
  have hp : scale b ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast Nat.factorial_ne_zero (b i)
  rw [numerator_eq b M s pins hs, Int.mul_ediv_cancel_left _ hp, Int.toNat_natCast]

/- Width estimates allow a full carry bit per addition and do not rely on
   cancellation or on reachability of the DP entry. -/
def rowBits (n t K : ℕ) := t * (n*K+1)
def productBits (n T K l : ℕ) := l * (rowBits n T K + K + 1)

omit [DecidableEq ι] in
theorem shift_bound (ha : ∀ i, a i ≤ n) (e : ι → ℕ)
    (q : Fin (K+1) → ℤ) {w : ℕ} (hq : ∀ j, (q j).natAbs ≤ 2^w) (j : Fin (K+1)) :
    (shift a K e q j).natAbs ≤ 2^(n*K+w) := by
  unfold shift
  split
  · rename_i h
    rw [Int.natAbs_mul, pow_add]
    refine Nat.mul_le_mul ?_ (hq _)
    have he : degree e ≤ K := by omega
    calc
      _ = ∏ i, (a i) ^ e i := by unfold value; norm_cast
      _ ≤ ∏ i, (2^n : ℕ) ^ e i :=
        prod_le_prod fun i _ => Nat.pow_le_pow_left ((ha i).trans n.lt_two_pow_self.le) _
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left n he)
  · simp

private theorem unit_bound (P : Prop) [Decidable P] (j : Fin (K+1)) :
    (prefixCoeffs K (if P then 1 else 0) j).natAbs ≤ 1 := by
  split <;> simp [prefixCoeffs, Polynomial.coeff_one]; split <;> simp

omit [DecidableEq ι] in
theorem path_bound (ha : ∀ i, a i ≤ n) {t : ℕ} (pin : Fin t → Bool → Prop)
    (d : RowDP.Charge ι t) (p : Option Bool) (u : ℕ) (j : Fin (K+1)) :
    (path a K r pin d p u j).natAbs ≤ 2^rowBits n t K := by
  induction t generalizing p u j with
  | zero => simpa [path, rowBits] using unit_bound K (u = r) j
  | succ t ih =>
    rw [path]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Bool, 2^(n*K + rowBits n t K) := by
        refine sum_le_sum fun y _ => ?_
        split
        · rw [← shift_eq]
          exact shift_bound a K ha _ _ (ih _ _ _ _) _
        · simp
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_bool, smul_eq_mul]
        rw [show rowBits n (t+1) K = 1 + (n*K + rowBits n t K) by
          unfold rowBits; ring, pow_add _ 1, pow_one]

theorem partial_dot (p q : Fin (K+1) → ℤ) {w v : ℕ}
    (hp : ∀ j, (p j).natAbs ≤ 2^w) (hq : ∀ j, (q j).natAbs ≤ 2^v)
    (j : Fin (K+1)) (S : Finset (ℕ × ℕ)) (hs : S ⊆ antidiagonal j.val) :
    (∑ x ∈ S, if h : x.1 ≤ K ∧ x.2 ≤ K then
      p ⟨x.1,by omega⟩ * q ⟨x.2,by omega⟩ else 0).natAbs ≤ 2^(K+1+(w+v)) := by
  apply (Int.natAbs_sum_le _ _).trans
  rw [pow_add, pow_add _ w v]
  have hc := card_le_card hs
  rw [Nat.card_antidiagonal] at hc
  apply le_trans (b := ∑ _ ∈ S, 2^w * 2^v)
  · refine sum_le_sum fun x _ => ?_
    split
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hp _) (hq _)
    · simp
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_trans (by omega : S.card ≤ K+1) (K+1).lt_two_pow_self.le)

omit [DecidableEq ι] in
theorem rolling_bound (ha : ∀ i, a i ≤ n) (d : RowDP.Charge ι T)
    (is : List (Fin n)) (j : Fin (K+1)) :
    ((rolling M pins a K d is).get j).natAbs ≤ 2^productBits n T K is.length := by
  induction is generalizing j with
  | nil => simpa [rolling, productBits] using unit_bound K True j
  | cons i is ih =>
    rw [rolling, get_tab, row_eq]
    rw [show productBits n T K (i :: is).length =
      K+1+(rowBits n T K + productBits n T K is.length) by
        simp only [List.length_cons, productBits]; ring]
    exact partial_dot K _ _ (path_bound a K _ ha _ _ _ _) ih j _ (Subset.refl _)


def contribution (x : ι → ℕ) : ℤ :=
  signWeight b x *
    (rolling M pins x (degree b) (RowDP.tick s) univ.toList).get ⟨degree b, by omega⟩

/-- Every subset is allowed, hence also every prefix in the mixed-radix order. -/
theorem signed_bound (hb : ∀ i, b i ≤ n) (S : Finset (ι → ℕ)) (hs : S ⊆ grid b) :
    (∑ x ∈ S, contribution b M s pins x).natAbs ≤
      2^(degree b + productBits n T (degree b) n) := by
  rw [pow_add]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ x ∈ S, GridWidth.weight b x * 2^productBits n T (degree b) n := by
      refine sum_le_sum fun x hx => ?_
      have ha (i : ι) : x i ≤ n :=
        (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp (hs hx) i))).trans (hb i)
      have hw : (signWeight b x).natAbs = GridWidth.weight b x := by
        unfold signWeight GridWidth.weight
        rw [Int.natAbs_mul, Int.natAbs_pow]
        simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
        norm_cast
      rw [contribution, Int.natAbs_mul, hw]
      apply Nat.mul_le_mul_left
      simpa using rolling_bound M pins x (degree b) ha (RowDP.tick s) univ.toList
        ⟨degree b, by omega⟩
    _ ≤ _ := by
      rw [← sum_mul]
      apply Nat.mul_le_mul_right
      exact (sum_le_sum_of_subset hs).trans (GridWidth.mass b).le

open MinimumBox

omit [DecidableEq ι] in
/-- The selected coordinates are a subset of the four cells per boundary. -/
theorem box_limits (h : Local M) (inj : Function.Injective s)
    (targets : ∀ i, b i = cost M (s i)) :
    Fintype.card ι ≤ 4*T ∧ degree b ≤ n*(T-1) ∧ ∀ i, b i ≤ n := by
  have hc := Fintype.card_le_of_injective s inj
  simp [RowDP.Cell, Boundary] at hc
  refine ⟨by omega, ?_, ?_⟩
  · calc
      _ = ∑ k ∈ univ.image s, cost M k := by
        rw [sum_image (fun _ _ _ _ e => inj e)]
        simp only [degree, targets]
      _ ≤ ∑ k, cost M k := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        have one (t : Boundary T) : (∑ p : Bool × Bool, cost M (t,p)) = n := by
          obtain ⟨hl,hr,hs⟩ := h t
          simp [Fintype.sum_prod_type, cost]
          omega
        simp [one, Boundary, Nat.mul_comm]
  · intro i
    rw [targets]
    obtain ⟨t,y,z⟩ := s i
    obtain ⟨hl,hr,hs⟩ := h t
    cases y <;> cases z <;> simp [cost] <;> omega

def bits (n T : ℕ) :=
  StreamCost.word n T + n*T + productBits n T (n*T) (n+1) + 2

theorem product_mono {k l L : ℕ} (hk : k ≤ n*T) (hl : l ≤ L) :
    productBits n T k l ≤ productBits n T (n*T) L := by
  unfold productBits rowBits
  gcongr

theorem arithmetic (hb : ∀ i, b i ≤ n) (hk : degree b ≤ n*(T-1)) :
    (∀ S ⊆ grid b, (∑ x ∈ S, contribution b M s pins x).natAbs.size ≤ bits n T) ∧
    (scale b).natAbs.size ≤ bits n T ∧
    ((numerator b M s pins).natAbs / (scale b).natAbs).size ≤ bits n T := by
  have hk' := hk.trans (Nat.mul_le_mul_left n (Nat.sub_le T 1))
  have part (S : Finset (ι → ℕ)) (hs : S ⊆ grid b) :
      (∑ x ∈ S, contribution b M s pins x).natAbs.size ≤ bits n T := by
    have := BitBounds.count_width (signed_bound b M s pins hb S hs)
    have hm := product_mono hk' (show n ≤ n+1 by omega)
    unfold bits
    omega
  refine ⟨part, ?_, ?_⟩
  · have e : (scale b).natAbs = ∏ i, (b i).factorial := by unfold scale; norm_cast
    rw [e]
    have hw := (GridWidth.divisor_width (GridWidth.denominator b
      (show ∑ i, b i = degree b from rfl)).2 n T).trans (StreamCost.data_width hk)
    unfold bits
    omega
  · apply le_trans (Nat.size_le_size (Nat.div_le_self _ _))
    unfold numerator
    rw [full_scan]
    exact part _ (Subset.refl _)


/- Padded random-access schedule. A block charges scalar instructions in
   schoolbook units. The common frame holds pins, the mixed-radix digits,
   their loop counters, the row and column cursors, the signed accumulator
   and arithmetic scratch. Phase-local slots are released by seq. -/
open StreamCost

def frame (n T : ℕ) := n*T + 8*(4*T+1) + 4*(T+n+1) + 64
def slots (n T : ℕ) := frame n T + 2*layer n T + 3*(n*T+1) + 2*(n+1)
def spaceBound (n T : ℕ) := slots n T * bits n T

def block (n T ops localSlots : ℕ) : Cost :=
  ⟨ops * unitCost (bits n T), (frame n T + localSlots) * bits n T⟩

/-- Tabulate the transition degree and value by visiting each cell once
    (tick is binary). Each of the two branches then uses a shift, a
    multiplication and an addition, including index and pin tests. -/
def entryOps (T : ℕ) := 2*(16*(4*T) + 16) + 2
def initCost (n T k : ℕ) := block n T (2*(T+1)*(k+1)) (layer n T + (k+1))
def updateCost (n T k : ℕ) :=
  block n T (2*(T+1)*(k+1)*entryOps T) (2*layer n T + (k+1))
def multiplyCost (n T k : ℕ) := block n T ((k+1)*(8*(k+1)+4)) (3*(k+1))

def rowPlan (n T k : ℕ) : Cost :=
  seq (initCost n T k) (seq (run (updateCost n T k) T) (multiplyCost n T k))

/-- Pascal rows use two buffers. Row products start at one. At the end
    only the signed contribution is added to the common frame. -/
def evalPlan (n T k d l : ℕ) : Cost :=
  seq (run (block n T (digitOps n) (2*(n+1))) d)
    (seq (block n T (k+1) (k+1))
      (seq (run (rowPlan n T k) l) (block n T 8 (k+1))))

def rowTime (n T : ℕ) := (rowPlan n T (n*T)).time
def evalTime (n T : ℕ) := (evalPlan n T (n*T) (4*T) n).time

theorem row_plan_bounds (hk : K ≤ n*T) :
    (rowPlan n T K).time ≤ rowTime n T ∧
    (rowPlan n T K).peak ≤ spaceBound n T := by
  constructor
  · simp only [rowTime, rowPlan, initCost, updateCost, multiplyCost, seq, (run_bounds _ _).1, block]
    gcongr
  · unfold rowPlan initCost updateCost multiplyCost seq
    simp only [max_le_iff]
    refine ⟨?_, ((run_bounds _ _).2.trans ?_), ?_⟩ <;>
      unfold block spaceBound slots <;> apply Nat.mul_le_mul_right <;> omega

theorem eval_plan_bounds (hk : K ≤ n*T) {d l : ℕ} (hd : d ≤ 4*T) (hl : l ≤ n) :
    (evalPlan n T K d l).time ≤ evalTime n T ∧
    (evalPlan n T K d l).peak ≤ spaceBound n T := by
  obtain ⟨ht,hp⟩ := row_plan_bounds K hk
  constructor
  · unfold rowTime at ht
    simp only [evalTime, evalPlan, seq, (run_bounds _ _).1, block]
    gcongr
  · unfold evalPlan seq
    simp only [max_le_iff]
    refine ⟨(run_bounds _ _).2.trans ?_, ?_, (run_bounds _ _).2.trans hp, ?_⟩ <;>
      unfold block spaceBound slots <;> apply Nat.mul_le_mul_right <;> omega

/-- One descent per digit value, including zero. Entering a child
    updates the digit in place. No list of points is constructed. -/
def cursor (n T : ℕ) := block n T 8 0
def walk (leaf : Cost) (n T : ℕ) : List ι → Cost
  | [] => leaf
  | i :: is => run (seq (cursor n T) (walk leaf n T is)) (b i + 1)

def volume (is : List ι) := (is.map fun i => b i + 1).prod

omit [Fintype ι] [DecidableEq ι] in
theorem volume_pos (is : List ι) : 1 ≤ volume b is := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih => exact Nat.mul_pos (Nat.succ_pos _) ih

omit [Fintype ι] [DecidableEq ι] in
theorem walk_bounds (leaf : Cost) (hp : leaf.peak ≤ spaceBound n T) (is : List ι) :
    (walk b leaf n T is).time ≤ volume b is * (leaf.time + is.length*(cursor n T).time) ∧
    (walk b leaf n T is).peak ≤ spaceBound n T := by
  induction is with
  | nil => simpa [walk, volume] using hp
  | cons i is ih =>
    rw [walk]
    obtain ⟨ht,hm⟩ := run_bounds (seq (cursor n T) (walk b leaf n T is)) (b i + 1)
    refine ⟨?_, hm.trans (max_le ?_ ih.2)⟩
    · rw [ht, show volume b (i::is) = (b i+1)*volume b is from rfl, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      simp only [seq, List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
      have hc := Nat.le_mul_of_pos_left (cursor n T).time (volume_pos b is)
      rw [Nat.mul_add (volume b is)]
      omega
    · unfold cursor block spaceBound slots
      apply Nat.mul_le_mul_right
      omega


def chargedLoop (f : ℕ → ℤ → ℤ × Cost) : ℕ → ℤ → ℤ × Cost
  | 0, z => (z, ⟨0,0⟩)
  | k+1, z =>
    let x := f k z
    let y := chargedLoop f k x.1
    (y.1, seq x.2 y.2)

theorem chargedLoop_eq (f : ℕ → ℤ → ℤ × Cost) (g : ℕ → ℤ → ℤ) (c : Cost)
    (h : ∀ k z, f k z = (g k z, c)) (m : ℕ) (z : ℤ) :
    chargedLoop f m z = (loop g m z, run c m) := by
  induction m generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [chargedLoop, h, ih, loop, run, seq]
    rw [Nat.add_comm c.time, max_comm c.peak]

def chargedScan (n T : ℕ) (f : (ι → ℕ) → ℤ × Cost) :
    List ι → (ι → ℕ) → ℤ → ℤ × Cost
  | [], x, z => let y := f x; (z + y.1, y.2)
  | i :: is, x, z => chargedLoop (fun k w =>
      let child := chargedScan n T f is (Function.update x i k) w
      (child.1, seq (cursor n T) child.2)) (b i + 1) z

omit [Fintype ι] in
theorem chargedScan_eq (leaf : Cost) (f : (ι → ℕ) → ℤ) (is : List ι) (x : ι → ℕ) (z : ℤ) :
    chargedScan b n T (fun a => (f a, leaf)) is x z = (scan b f is x z, walk b leaf n T is) := by
  induction is generalizing x z with
  | nil => rfl
  | cons i is ih =>
    rw [chargedScan, scan, walk]
    apply chargedLoop_eq
    intro k w
    simp only [ih]

/-- Products of factorials use one running register. The final eight
    instructions include the exact division and conversion to a count. -/
def closing (n T d : ℕ) : Cost := block n T (d*(n+2)+8) 0
def timeFactor (n T : ℕ) :=
  evalTime n T + 4*T*(cursor n T).time + finishOps n T * unitCost (bits n T)

/-- Width for all rolling products, including partial convolution sums.
    One extra row of padding covers DP entries even when n is zero. -/
theorem register_width (hk : K ≤ n*T) {l : ℕ} (hl : l ≤ n+1)
    {z : ℤ} (hz : z.natAbs ≤ 2^productBits n T K l) :
    z.natAbs.size + 1 ≤ bits n T := by
  have hm := product_mono hk hl
  have hw := BitBounds.count_width hz
  unfold bits
  omega

theorem row_width (hk : K ≤ n*T) {t : ℕ} (ht : t ≤ T)
    {z : ℤ} (hz : z.natAbs ≤ 2^rowBits n t K) :
    z.natAbs.size + 1 ≤ bits n T := by
  apply register_width K hk (show 1 ≤ n+1 by omega)
  apply hz.trans
  apply Nat.pow_le_pow_right (by decide)
  simp only [productBits, one_mul, rowBits]
  exact (Nat.mul_le_mul_right _ ht).trans (by omega)

omit [DecidableEq ι] in
theorem factorial_prefix (hk : degree b ≤ n*(T-1)) (S : Finset ι)
    (r : ι → ℕ) (hr : ∀ i, r i ≤ b i) :
    (∏ i ∈ S, (r i).factorial).size ≤ bits n T := by
  have h : (∏ i ∈ S, (r i).factorial) ≤ ∏ i, (b i).factorial := by
    apply le_trans (prod_le_prod (s := S) (g := fun i => (b i).factorial)
      fun i _ => Nat.factorial_le (hr i))
    exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun i _ _ => Nat.factorial_pos _
  have hw := (GridWidth.divisor_width (h.trans (GridWidth.denominator b
    (show ∑ i, b i = degree b from rfl)).2) n T).trans (StreamCost.data_width hk)
  unfold bits
  omega

omit [DecidableEq ι] in
theorem binomial_prefix (hk : degree b ≤ n*(T-1)) (S : Finset ι) (x : ι → ℕ) :
    (∏ i ∈ S, (b i).choose (x i)).size ≤ bits n T := by
  have h : (∏ i ∈ S, (b i).choose (x i)) ≤ 2^degree b := by
    calc
      _ ≤ ∏ i ∈ S, 2^b i := by
        refine prod_le_prod fun i _ => ?_
        by_cases hi : x i ≤ b i
        · rw [← Nat.sum_range_choose]
          exact single_le_sum (f := (b i).choose) (fun _ _ => Nat.zero_le _)
            (mem_range.mpr (Nat.lt_succ_of_le hi))
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum]
        exact Nat.pow_le_pow_right (by decide) (sum_le_sum_of_subset (subset_univ _))
  have hw := BitBounds.count_width h
  have := hk.trans (Nat.mul_le_mul_left n (Nat.sub_le T 1))
  unfold bits
  omega


/- Proof-only visit order. Neither execute nor its cost recurrence allocates
   this list. The high digit is processed first, as in chargedLoop. -/
def order : List ι → (ι → ℕ) → List (ι → ℕ)
  | [], x => [x]
  | i :: is, x => (List.range (b i+1)).reverse.flatMap fun k =>
      order is (Function.update x i k)

omit [Fintype ι] in
theorem order_sum (f : (ι → ℕ) → ℤ) (is : List ι) (x : ι → ℕ) (z : ℤ) :
    scan b f is x z = z + ((order b is x).map f).sum := by
  induction is generalizing z x with
  | nil => simp [scan, order]
  | cons i is ih =>
    rw [scan, order]
    generalize b i + 1 = m
    induction m generalizing z with
    | zero => simp [loop]
    | succ m hm =>
      rw [loop, hm, ih, List.range_succ]
      simp [add_assoc]

theorem order_spec :
    let xs := order b univ.toList 0
    xs.Nodup ∧ xs.toFinset = grid b := by
  let xs := order b univ.toList 0
  have h (f : (ι → ℕ) → ℤ) : (xs.map f).sum = ∑ x ∈ grid b, f x := by
    simpa [xs, order_sum] using full_scan b f
  have sub : grid b ⊆ xs.toFinset := by
    intro x hx
    by_contra hn
    have no : x ∉ xs := by simpa using hn
    have e := h (fun y => if y = x then 1 else 0)
    have hz : (xs.map (fun y => if y = x then (1 : ℤ) else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      split
      · subst w; contradiction
      · rfl
    simp [hz, hx] at e
  have len : xs.length = (grid b).card := by
    have e := h (fun _ => 1)
    simpa using e
  have eq := eq_of_subset_of_card_le sub ((List.toFinset_card_le xs).trans len.le)
  refine ⟨?_, eq.symm⟩
  change (xs : Multiset (ι → ℕ)).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  exact (congrArg Finset.card eq.symm).trans len.symm

theorem prefix_width (hb : ∀ i, b i ≤ n) (hk : degree b ≤ n*(T-1))
    (p : List (ι → ℕ)) (hp : p <+: order b univ.toList 0) :
    (p.map (contribution b M s pins)).sum.natAbs.size ≤ bits n T := by
  obtain ⟨hn,he⟩ := order_spec b
  rw [← List.sum_toFinset _ (hp.sublist.nodup hn)]
  apply (arithmetic b M s pins hb hk).1
  rw [← he]
  intro x hx
  exact List.mem_toFinset.mpr (hp.subset (List.mem_toFinset.mp hx))


/-- The per-row charge consumes exactly the transitions of the suffix DP.
    The first (no previous bit) transition uses the same padded budget. -/
def timedLayers (n T : ℕ) : ∀ {t : ℕ}, (Fin t → Bool → Prop) → RowDP.Charge ι t →
    (m : ℕ) → Layer m K × Cost
  | 0, pin, d, m => (layers a K r pin d m, initCost n T K)
  | _+1, pin, d, m =>
    let v := timedLayers n T (RowDP.tail pin) (RowDP.tail d) (m+1)
    (Vector.ofFn fun u => (step a K pin d v.1 (some false) u,
      step a K pin d v.1 (some true) u), seq v.2 (updateCost n T K))

private theorem seq_assoc (x y z : Cost) : seq (seq x y) z = seq x (seq y z) := by
  simp [seq, Nat.add_assoc, max_assoc]

private theorem seq_zero (x : Cost) : seq x ⟨0,0⟩ = x := by simp [seq]

omit [DecidableEq ι] in
theorem timedLayers_eq (n T : ℕ) {t : ℕ} (pin : Fin t → Bool → Prop)
    (d : RowDP.Charge ι t) (m : ℕ) :
    timedLayers a K r n T pin d m =
      (layers a K r pin d m, seq (initCost n T K) (run (updateCost n T K) t)) := by
  induction t generalizing m with
  | zero => rw [timedLayers, run, seq_zero]
  | succ t ih =>
    rw [timedLayers, ih, layers, run]
    simp only [seq_assoc]

def timedRow (n : ℕ) : ∀ {t : ℕ}, (Fin t → Bool → Prop) → RowDP.Charge ι t → Coeff K × Cost
  | 0, pin, d => (row a K r pin d, initCost n 0 K)
  | t+1, pin, d =>
    let v := timedLayers a K r n (t+1) (RowDP.tail pin) (RowDP.tail d) 1
    (step a K pin d v.1 none (0 : Fin 1), seq v.2 (updateCost n (t+1) K))

omit [DecidableEq ι] in
theorem timedRow_eq (n : ℕ) (pin : Fin T → Bool → Prop) (d : RowDP.Charge ι T) :
    timedRow a K r n pin d =
      (row a K r pin d, seq (initCost n T K) (run (updateCost n T K) T)) := by
  cases T with
  | zero => rw [timedRow, run, seq_zero]
  | succ t =>
    rw [timedRow, timedLayers_eq, row, run]
    simp only [seq_assoc]

def timedRows (d : RowDP.Charge ι T) : List (Fin n) → Coeff K × Cost
  | [] => (Vector.ofFn (prefixCoeffs K 1), ⟨0,0⟩)
  | i :: is =>
    let acc := timedRows d is
    let c := timedRow a K (M.r i) n (pins i) d
    (Vector.ofFn (convolution c.1.get acc.1.get),
      seq acc.2 (seq c.2 (multiplyCost n T K)))

omit [DecidableEq ι] in
theorem timedRows_eq (d : RowDP.Charge ι T) (is : List (Fin n)) :
    timedRows M pins a K d is =
      (rolling M pins a K d is, run (rowPlan n T K) is.length) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [timedRows, ih, timedRow_eq, rolling, List.length_cons, run]
    simp only [seq_assoc]
    rfl


def timedPoint (x : ι → ℕ) : ℤ × Cost :=
  let k := degree b
  let acc := timedRows M pins x k (RowDP.tick s) univ.toList
  (signWeight b x * acc.1.get ⟨k, by omega⟩,
    seq (run (block n T (digitOps n) (2*(n+1))) (Fintype.card ι))
      (seq (block n T (k+1) (k+1)) (seq acc.2 (block n T 8 (k+1)))))

omit [DecidableEq ι] in
theorem timedPoint_eq :
    timedPoint b M s pins = fun x =>
      (contribution b M s pins x, evalPlan n T (degree b) (Fintype.card ι) n) := by
  funext x
  simp only [timedPoint, timedRows_eq, length_toList, card_univ, Fintype.card_fin]
  rfl

def execute : ℕ × Cost :=
  let result := chargedScan b n T (timedPoint b M s pins) univ.toList 0 0
  ((result.1 / scale b).toNat, seq result.2 (closing n T (Fintype.card ι)))

theorem execute_bounds (hs : RowDP.Sufficient M s b) (hd : Fintype.card ι ≤ 4*T)
    (hk : degree b ≤ n*T) :
    (execute b M s pins).1 = Nat.card (solutions M pins) ∧
    (execute b M s pins).2.time ≤ (grid b).card * timeFactor n T ∧
    (execute b M s pins).2.peak ≤ spaceBound n T := by
  unfold execute
  rw [timedPoint_eq, chargedScan_eq]
  refine ⟨count_eq b M s pins hs, ?_⟩
  obtain ⟨ht,hp⟩ := eval_plan_bounds (degree b) hk hd (le_refl n)
  obtain ⟨wt,wp⟩ := walk_bounds b _ hp univ.toList
  have vol : volume b univ.toList = (grid b).card := by
    rw [volume, prod_map_toList]
    simp [grid, Fintype.card_piFinset]
  have hg := volume_pos b univ.toList
  rw [vol] at hg wt
  simp only [length_toList, card_univ] at wt
  constructor
  · unfold timeFactor
    rw [Nat.mul_add (grid b).card _ (finishOps n T * _)]
    apply Nat.add_le_add
    · apply wt.trans
      gcongr
    · apply le_trans _ (Nat.le_mul_of_pos_left _ hg)
      simp only [closing, block, finishOps]
      gcongr
  · apply max_le wp
    unfold closing block spaceBound slots
    apply Nat.mul_le_mul_right
    omega



/-- Closed expression without run recurrences or a grid-size term. -/
theorem timeFactor_eq (n T : ℕ) :
    let w := unitCost (bits n T)
    let k := n*T+1
    let rowTime' := 2*(T+1)*k*w +
      (T*(2*(T+1)*k*entryOps T*w) + k*(8*k+4)*w)
    timeFactor n T = 4*T*(digitOps n*w) + (k*w + (n*rowTime' + 8*w)) +
      4*T*(8*w) + finishOps n T*w := by
  simp only [timeFactor, evalTime, evalPlan, rowPlan, initCost, updateCost,
    multiplyCost, cursor, seq, (run_bounds _ _).1, block]

/-- A sufficient selection of distinct cells with its prescribed targets.
    No nonemptiness or compatibility condition is required on the pins. -/
theorem selected (h : Local M) (inj : Function.Injective s)
    (targets : ∀ i, b i = cost M (s i)) (hs : RowDP.Sufficient M s b) :
    (execute b M s pins).1 = Nat.card (solutions M pins) ∧
    (execute b M s pins).2.time ≤ (∏ i, (b i + 1)) * timeFactor n T ∧
    (execute b M s pins).2.peak ≤ spaceBound n T ∧
    (∀ p : List (ι → ℕ), p <+: order b univ.toList 0 →
      (p.map (contribution b M s pins)).sum.natAbs.size ≤ bits n T) ∧
    numerator b M s pins = scale b * (Nat.card (solutions M pins) : ℤ) ∧
    (scale b).natAbs.size ≤ bits n T ∧
    ((numerator b M s pins).natAbs / (scale b).natAbs).size ≤ bits n T := by
  obtain ⟨hd,hk,hb⟩ := box_limits b M s h inj targets
  obtain ⟨hc,ht,hp⟩ := execute_bounds b M s pins hs hd
    (hk.trans (Nat.mul_le_mul_left n (Nat.sub_le T 1)))
  rw [← StreamCost.grid_card b]
  exact ⟨hc,ht,hp,prefix_width b M s pins hb hk,numerator_eq b M s pins hs,
    (arithmetic b M s pins hb hk).2⟩

/-- Recount interface for the minimum-box decoder. -/
theorem greedy_bounds (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j) :
    let result := execute (Costs.targets M) M (greedy M).get pins
    result.1 = Nat.card (solutions M pins) ∧
    result.2.time ≤ Gstar M * timeFactor n T ∧
    result.2.peak ≤ spaceBound n T := by
  have nd := (select_sublist proj (ordered M)).nodup (Costs.ordered_unique M)
  obtain ⟨hd,_,_⟩ := box_limits (Costs.targets M) M (greedy M).get h
    (List.nodup_iff_injective_get.mp nd) (fun _ => rfl)
  have res := execute_bounds (Costs.targets M) M (greedy M).get pins
    (Costs.sufficient M ht h total) hd
    ((Costs.degree_bound M h).trans (Nat.mul_le_mul_left n (Nat.sub_le T 1)))
  rw [Costs.grid_size] at res
  exact res

end
end TemporalFiber.GridRun
