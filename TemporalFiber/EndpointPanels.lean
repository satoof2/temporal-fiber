module
public import TemporalFiber.Preprocess
public import TemporalFiber.EndpointPins
public import TemporalFiber.TaggedDP
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace TemporalFiber.EndpointPanels
open Finset Groups Blocks EndpointPins
open scoped Classical
variable {n T k A : ℕ}

def col (w : Word n) := univ.filter fun i => w i = true
@[simp] theorem mem_col (w : Word n) (i : Fin n) : i ∈ col w ↔ w i = true := by simp [col]
theorem eq_col (w : Word n) (p : Finset (Fin n)) :
    col w = p ↔ ∀ i, w i = decide (i ∈ p) := by
  rw [Finset.ext_iff]
  apply forall_congr'
  intro i
  rw [mem_col]
  by_cases hi : i ∈ p <;> cases e : w i <;> simp [hi]

theorem size (w : Word n) : #(col w) = ∑ i, (w i).toNat := by
  rw [col, card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro i _
  cases w i <;> rfl

def cols (Y : Panel n k) := List.ofFn fun j => col (fun i => Y i j)

theorem score (B : Fin k → Block) (Y : Panel n k) (i : Fin n) :
    scoreAt i (List.ofFn B) (cols Y) = weighted (fun j => (B j).L) (Y i) := by
  induction k with
  | zero => simp [cols,scoreAt,weighted]
  | succ k ih =>
    have e := ih (fun j => B j.succ) (fun i j => Y i j.succ)
    unfold cols weighted at *
    rw [List.ofFn_succ,List.ofFn_succ,scoreAt,e,Fin.sum_univ_succ]
    cases h : Y i 0 <;> simp [col,h]

def tailBlocks (C D l : Fin k → ℕ) :=
  List.ofFn fun j => Block.mk (C j) (D j) (l j)

theorem tail_totals (C D l : Fin k → ℕ) (Y : Panel n (k+1)) :
    totals (fun i => Y i 0) (tailBlocks C D l) (cols (fun i (j : Fin k) => Y i j.succ)) ↔
    (∀ j : Fin k, ∑ i, (Y i j.succ).toNat = C j) ∧
    (∀ j : Fin k, ∑ i, (Y i j.castSucc && Y i j.succ).toNat = D j) := by
  induction k with
  | zero => simp [tailBlocks,cols,totals]
  | succ k ih =>
    have e := ih (fun j => C j.succ) (fun j => D j.succ) (fun j => l j.succ)
      (fun i j => Y i j.succ)
    have f : (col (fun i => Y i (Fin.succ 0))).filter (fun i => Y i 0 = true) =
        col (fun i => Y i 0 && Y i (Fin.succ 0)) := by
      ext i
      simp [and_comm]
    have g : (fun i => decide (i ∈ col (fun i => Y i (Fin.succ 0)))) =
        (fun i => Y i (Fin.succ 0)) := by funext i; simp
    unfold tailBlocks cols at *
    rw [List.ofFn_succ,List.ofFn_succ,totals,f,g,size,size,e,Fin.forall_fin_succ,
      Fin.forall_fin_succ (P := fun j => ∑ i, (Y i j.castSucc && Y i j.succ).toNat = D j)]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨a,b,c,d⟩⟩

variable (L : Layout T (k+1)) (C : Margins n (k+1)) (a z : Pin n)
def rest := tailBlocks (fun j : Fin k => C.c j.succ) C.d (fun j => len L j.succ)
def blocks := Block.mk (C.c 0) (overlap (C.c 0) a) (len L 0) :: rest L C

theorem ordinary (r : Fin n → Fin (A+1)) (hr : ∀ i, (r i).val = C.r i)
    (Y : Panel n (k+1)) :
    Fits (initial r) (blocks L C none) (cols Y) ↔ compressed L C Y := by
  let B : Fin (k+1) → Block := Fin.cases ⟨C.c 0,0,len L 0⟩
    (fun j => ⟨C.c j.succ,C.d j,len L j.succ⟩)
  have hb : blocks L C none = List.ofFn B := by rw [List.ofFn_succ]; rfl
  have hl : (fun j => (B j).L) = len L := by funext j; cases j using Fin.cases <;> rfl
  rw [initial_spec]
  have hs (i) : scoreAt i (blocks L C none) (cols Y) = weighted (len L) (Y i) := by
    rw [hb,score,hl]
  simp only [hs,hr,compressed]
  unfold blocks cols
  rw [List.ofFn_succ,totals,size]
  have g : (fun i => decide (i ∈ col (fun i => Y i 0))) = (fun i => Y i 0) := by
    funext i; simp
  have et := tail_totals (fun j : Fin k => C.c j.succ) C.d (fun j => len L j.succ) Y
  unfold cols at et
  rw [g,rest,et,Fin.forall_fin_succ (P := fun j => ∑ i, (Y i j).toNat = C.c j)]
  simp only [Bool.false_eq_true,filter_false,card_empty,overlap,Option.elim,true_and]
  exact ⟨fun ⟨⟨b,c,d⟩,a⟩ => ⟨a,⟨b,c⟩,d⟩,fun ⟨a,⟨b,c⟩,d⟩ => ⟨⟨b,c,d⟩,a⟩⟩

def state (r : Fin n → Fin (A+1)) :=
  TaggedGroups.tagged (start a r) (TaggedGroups.pinTags z)

theorem spec (r : Fin n → Fin (A+1)) (hr : ∀ i, (r i).val = C.r i)
    (hp : ∀ p ∈ a, p.card = C.c 0) (Y : Panel n (k+1)) :
    TaggedGroups.Fits (state a z r) (blocks L C a) (cols Y) ↔
      compressed L C Y ∧ endpoints (by omega) a z Y := by
  have he : Fits (start a r) (blocks L C a) (cols Y) ↔
      compressed L C Y ∧ ∀ p ∈ a, ∀ i, Y i 0 = decide (i ∈ p) := by
    rw [← ordinary L C r hr Y]
    unfold blocks cols
    rw [List.ofFn_succ,start_iff a r _ _ _ _ _ hp]
    simp only [eq_col]
    rfl
  have hn : cols Y ≠ [] := by simp [cols]
  have hz : (cols Y).getLast? = some (col (fun i => Y i (Fin.last k))) := by
    rw [List.getLast?_eq_getLast_of_ne_nil hn]
    exact congrArg some (List.getLast_ofFn_succ (fun j => col (fun i => Y i j)))
  unfold state endpoints
  cases z with
  | none => rw [TaggedGroups.free_fits,he]; simp; intro; rfl
  | some p =>
    rw [TaggedGroups.pinned_fits _ _ _ _ hn,he,hz,Option.some.injEq,eq_col,and_assoc]
    simp
    intro; rfl

theorem fits_length (p : Fin n → Bool) (bs : List Block) (ss : Columns n)
    (h : totals p bs ss) : ss.length = bs.length := by
  induction bs generalizing p ss with
  | nil => cases ss <;> simp_all [totals]
  | cons b bs ih =>
    cases ss with
    | nil => simp [totals] at h
    | cons S ss => simp only [totals] at h; simp [ih _ _ h.2.2]

theorem cols_onto (ss : Columns n) (h : ss.length = k) :
    ∃ Y : Panel n k, cols Y = ss := by
  subst k
  refine ⟨fun i j => decide (i ∈ ss.get j),?_⟩
  unfold cols
  convert List.ofFn_get ss using 2
  funext j
  exact (eq_col _ _).mpr (fun _ => rfl)

theorem cols_inj : Function.Injective (cols (n := n) (k := k)) := by
  intro Y Z h
  unfold cols at h
  have e := List.ofFn_injective h
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [← mem_col (fun i => Y i j),← mem_col (fun i => Z i j),congrFun e j]

def columnEquiv (r : Fin n → Fin (A+1)) (hr : ∀ i, (r i).val = C.r i)
    (hp : ∀ p ∈ a, p.card = C.c 0) :
    {Y // compressed L C Y ∧ endpoints (by omega) a z Y} ≃
    {ss // TaggedGroups.Fits (state a z r) (blocks L C a) ss} := by
  refine Equiv.ofBijective (fun Y => ⟨cols Y.val,(spec L C a z r hr hp _).mpr Y.property⟩) ?_
  constructor
  · intro x y e
    exact Subtype.ext (cols_inj (congrArg Subtype.val e))
  · intro v
    have hl := fits_length _ _ _ v.property.1.1
    have hlen : v.val.length = k+1 := by simpa [blocks,rest,tailBlocks] using hl
    obtain ⟨Y,hy⟩ := cols_onto v.val hlen
    refine ⟨⟨Y,(spec L C a z r hr hp Y).mp (hy.symm ▸ v.property)⟩,Subtype.ext hy⟩

open Preprocess (restrict reduced m)
variable (M : Margins n T) (h : 0 < T)
def shrink (p : Pin n) : Pin (m M) :=
  p.map fun S => col (restrict M (fun i => decide (i ∈ S)))

theorem restrict_pins :
    restrict M (pins h a z) = pins h (shrink M a) (shrink M z) := by
  funext j t b
  cases a <;> cases z <;> simp [Preprocess.restrict,pins,shrink]

def Pass (R : Layout T (k+1)) :=
  Preprocess.Pass M (pins h a z) ∧
  (∀ p ∈ a, p.card = M.c (first h)) ∧ (∀ p ∈ z, p.card = M.c (last h)) ∧
  Checks R h (shrink M a) (shrink M z) (reduced M)

theorem reject (R : Layout T (k+1)) (hc : compatible R (reduced M))
    (bad : ¬ Pass a z M h R) : Preprocess.count M (pins h a z) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  intro x
  obtain ⟨hs,hr⟩ := Preprocess.necessary M _ x.property
  rw [restrict_pins] at hr
  obtain ⟨ha,hz⟩ := (valid_iff h a z x.val).mp x.property.2
  have total (t : Fin T) (p : Finset (Fin n)) (hp : ∀ i, x.val i t = decide (i ∈ p)) :
      p.card = M.c t := by
    rw [← (eq_col (fun i => x.val i t) p).mpr hp,size]
    exact x.property.1.2.1 t
  exact bad ⟨⟨Preprocess.checks _ x.property.1,hs,Preprocess.checks _ hr.1⟩,
    fun p hp => total _ p (ha p hp),fun p hp => total _ p (hz p hp),
    necessary R h _ _ hc hr⟩

variable (R : Layout T (k+1)) (D : Margins (m M) (k+1))
    (r : Fin (m M) → Fin (A+1))
    (hm : Matches R (reduced M) D) (hr : ∀ i, (r i).val = (reduced M).r i)
    (hp : Pass a z M h R)

def problem := blocks R D (shrink M a)
def root := state (shrink M a) (shrink M z) r
def F := TaggedGroups.completions (problem a M R D) (TaggedGroups.hist (root a z M r))

include hm hr hp
def panelEquiv (hm : Matches R (reduced M) D) (hr : ∀ i, (r i).val = (reduced M).r i)
    (hp : Pass a z M h R) :
    {X // RowDP.pinned M (pins h a z) X} ≃
    {ss // TaggedGroups.Fits (root a z M r) (problem a M R D) ss} := by
  have e := Preprocess.fiberEquiv M _ hp.1.2.1
  rw [restrict_pins] at e
  have hc : ∀ p ∈ shrink M a, p.card = D.c 0 := by
    intro p hmem
    rw [hp.2.2.2.1 p hmem,hm.cols,block_first]
    rfl
  exact e.trans ((pinnedEquiv R h _ _ hm).symm.trans
    (columnEquiv R D _ _ r (by rw [← hm.rows]; exact hr) hc))

theorem count_eq : Preprocess.count M (pins h a z) = F a z M R D r :=
  (Fintype.card_congr (panelEquiv a z M h R D r hm hr hp)).trans
    (TaggedGroups.card_fits _ _)

theorem uniform (_pos : 0 < F a z M R D r) (x : {X // RowDP.pinned M (pins h a z) X}) :
    TaggedGroups.probability (problem a M R D) (root a z M r)
      ((TaggedGroups.columnEquiv _ _).symm (panelEquiv a z M h R D r hm hr hp x)) =
    1 / (F a z M R D r : ℚ) :=
  TaggedGroups.uniform_fits _ _ _

theorem no_rows (he : m M = 0) :
    F a z M R D r = if RowDP.pinned M (pins h a z) (fun i _ => Preprocess.bit M i)
      then 1 else 0 := by
  rw [← count_eq a z M h R D r hm hr hp]
  exact Preprocess.no_rows M _ he

omit hm hr hp in
theorem single_conflict (R₁ : Layout T 1) (hc : compatible R₁ (reduced M))
    (p q : Finset (Fin n)) (hne : p ≠ q) :
    Preprocess.count M (pins h (some p) (some q)) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  intro x
  obtain ⟨_,hr'⟩ := Preprocess.necessary M _ x.property
  have ht : R₁.block (first h) = R₁.block (last h) := Subsingleton.elim _ _
  have he := Blocks.constant R₁ hc hr'.1
  obtain ⟨ha,hz⟩ := (valid_iff h _ _ x.val).mp x.property.2
  apply hne
  have same (i : Fin n) : x.val i (first h) = x.val i (last h) := by
    by_cases hi : Preprocess.keep M i
    · obtain ⟨j,hj⟩ := (Preprocess.index M).surjective ⟨i,hi⟩
      simpa only [Preprocess.restrict,hj] using he j _ _ ht
    · rw [Preprocess.forced M x.property.1 i hi,Preprocess.forced M x.property.1 i hi]
  exact ((eq_col _ p).mpr (ha p rfl)).symm.trans
    ((eq_col _ q).mpr (fun i => (same i).trans (hz q rfl i)))

end TemporalFiber.EndpointPanels
