module
public import TemporalFiber.PanelWindows

@[expose] public section
noncomputable section
namespace TemporalFiber.TaggedWindows
open Finset Blocks EndpointPanels EndpointPins
open Preprocess (m reduced restrict)
open ReversalCode (count hits mem_hits Window)
open scoped Classical
variable {n T k : ℕ} (M : Margins n T)

/-- The row index map is a bijection on each set of alternating triples. -/
theorem hits_restrict {X : Panel n T} (hx : realizes X M) (j : Window T) (d : Bool) :
    #(hits (restrict M X) j d) = #(hits X j d) := by
  apply card_bij (fun i _ => (Preprocess.index M i).val)
  · intro i hi
    rw [mem_hits] at hi ⊢
    exact hi
  · intro i _ i' _ e
    exact (Preprocess.index M).injective (Subtype.ext e)
  · intro i hi
    have hk : Preprocess.keep M i := by
      by_contra hn
      have hf := Preprocess.forced M hx i hn
      rw [mem_hits,hf,hf,hf] at hi
      cases d <;> simp_all
    obtain ⟨u,hu⟩ := (Preprocess.index M).surjective ⟨i,hk⟩
    refine ⟨u,?_,congrArg Subtype.val hu⟩
    simpa only [mem_hits,Preprocess.restrict,hu] using hi

theorem count_restrict {X : Panel n T} (hx : realizes X M) (d : Bool) :
    count (restrict M X) d = count X d :=
  sum_congr rfl fun j _ => hits_restrict M hx j d

variable (h : 0 < T) (a z : Pin n) (L : Layout T (k+1)) (D : Margins (m M) (k+1))

def rows (i : Fin (m M)) : Fin ((∑ j, (reduced M).r j) + 1) :=
  ⟨(reduced M).r i,Nat.lt_succ_of_le
    (single_le_sum (f := (reduced M).r) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩

abbrev Input := {X // RowDP.pinned M (pins h a z) X}
abbrev Path := TaggedGroups.Suffix (problem a M L D) (root a z M (rows M))

def shrinkEquiv (hp : Pass a z M h L) : Input M h a z ≃
    {Y // RowDP.pinned (reduced M) (pins h (shrink M a) (shrink M z)) Y} where
  toFun x := ⟨restrict M x.val,by
    rw [← restrict_pins]
    exact (Preprocess.necessary M _ x.property).2⟩
  invFun y := ⟨Preprocess.restore M y.val,Preprocess.restored M _ hp.1.2.1
    (by rw [restrict_pins]; exact y.property)⟩
  left_inv x := Subtype.ext (Preprocess.restore_restrict M x.property.1)
  right_inv y := Subtype.ext (Preprocess.restrict_restore M y.val)

variable (hm : Matches L (reduced M) D) (hp : Pass a z M h L)

def compressedPath (hm : Matches L (reduced M) D) (hp : Pass a z M h L) :
    Path M a z L D ≃ {Y // compressed L D Y ∧
      endpoints (by omega) (shrink M a) (shrink M z) Y} := by
  have hc : ∀ p ∈ shrink M a, p.card = D.c 0 := by
    intro p hmem
    rw [hp.2.2.2.1 p hmem,hm.cols,block_first]
    rfl
  exact (TaggedGroups.columnEquiv _ _).trans
    (EndpointPanels.columnEquiv L D _ _ (rows M) (by rw [← hm.rows]; intro; rfl) hc).symm

def original (hm : Matches L (reduced M) D) (hp : Pass a z M h L) :
    Path M a z L D ≃ Input M h a z :=
  (compressedPath M h a z L D hm hp).trans
    ((pinnedEquiv L h _ _ hm).trans (shrinkEquiv M h a z L hp).symm)

def expanded (v : Path M a z L D) :=
  PanelWindows.repeatCols (List.ofFn (len L))
    (TaggedGroups.columns (problem a M L D) (root a z M (rows M)) v)

include hm hp in
theorem expansion (v : Path M a z L D) :
    expanded M a z L D v =
      JointDecode.columns (restrict M (original M h a z L D hm hp v).val) := by
  let Y := compressedPath M h a z L D hm hp v
  have e : cols Y.val = TaggedGroups.columns (problem a M L D) (root a z M (rows M)) v := by
    have hc : ∀ p ∈ shrink M a, p.card = D.c 0 := by
      intro p hmem
      rw [hp.2.2.2.1 p hmem,hm.cols,block_first]
      rfl
    exact congrArg Subtype.val ((EndpointPanels.columnEquiv L D _ _ (rows M)
      (by rw [← hm.rows]; intro; rfl) hc).apply_symm_apply (TaggedGroups.columnEquiv _ _ v))
  rw [expanded,← e,PanelWindows.expand_panel]
  change _ = JointDecode.columns (restrict M (Preprocess.restore M (expand L Y.val)))
  rw [Preprocess.restrict_restore]

def tally (v : Path M a z L D) :=
  JointReversals.windows (fun _ => false) false ∅ (expanded M a z L D v)

include hm hp in
theorem tally_eq (v : Path M a z L D) (d : Bool) :
    tally M a z L D v d = count (original M h a z L D hm hp v).val d := by
  rw [tally,expansion M h a z L D hm hp,JointDecode.panel_windows]
  exact count_restrict M (original M h a z L D hm hp v).property.1 d


def encoded (v : Path M a z L D) :=
  ReversalCode.code (ReversalCode.U M) (tally M a z L D v true) (tally M a z L D v false)

def frequency (i j : ℕ) :=
  let N := F a z M L D (rows M)
  JointDecode.read N (ReversalCode.U M) ((Reversals.gen (encoded M a z L D)).eval (N+1)) i j

theorem bound (i : ℕ) :
    (Reversals.gen (encoded M a z L D)).coeff i ≤ F a z M L D (rows M) := by
  rw [Reversals.coeff_gen,F,← TaggedGroups.card_suffix]
  exact card_le_univ _

include hm hp in
theorem joint (i j : ℕ) :
    frequency M a z L D i j =
      #{X : Input M h a z | count X.val true = i ∧ count X.val false = j} := by
  by_cases hi : i ≤ ReversalCode.U M
  · simp only [frequency,JointDecode.read,ite_eq_left hi]
    have hd (r : ℕ) :
        let N := F a z M L D (rows M)
        ((Reversals.gen (encoded M a z L D)).eval (N+1) / (N+1)^r) % (N+1) =
          (Reversals.gen (encoded M a z L D)).coeff r := by
      by_cases hn : F a z M L D (rows M) = 0
      · have he := ReversalDigits.empty (fun t => (bound M a z L D t).trans_eq hn)
        simp [he,hn]
      exact ReversalDigits.digit (Nat.pos_of_ne_zero hn) (bound M a z L D) _
    rw [hd,Reversals.coeff_gen]
    simp only [card_eq_sum_ones,sum_filter]
    rw [← Equiv.sum_comp (original M h a z L D hm hp)]
    apply sum_congr rfl
    intro v _
    rw [encoded,tally_eq M h a z L D hm hp,tally_eq M h a z L D hm hp]
    have hb := ReversalCode.count_le (original M h a z L D hm hp v).property.1
    split
    · next e => simp [ReversalCode.injective hb hi e]
    · next e =>
      split
      · next q => exact False.elim (e (by rw [q.1,q.2]))
      · rfl
  · simp only [frequency,JointDecode.read,ite_eq_right hi]
    symm
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun X _ e => hi (e.1 ▸ ReversalCode.count_le X.property.1)

include hm hp in
theorem total (j : ℕ) :
    (Reversals.gen (fun v => tally M a z L D v true + tally M a z L D v false)).coeff j =
      #{X : Input M h a z | count X.val true + count X.val false = j} := by
  rw [Reversals.coeff_gen]
  simp only [card_eq_sum_ones,sum_filter]
  rw [← Equiv.sum_comp (original M h a z L D hm hp)]
  simp only [tally_eq M h a z L D hm hp]

def checked (i j : ℕ) :=
  if Pass a z M h L then frequency M a z L D i j else 0

include hm in
theorem checked_joint (i j : ℕ) :
    checked M h a z L D i j =
      #{X : Input M h a z | count X.val true = i ∧ count X.val false = j} := by
  unfold checked
  split
  · next ok => exact joint M h a z L D hm ok i j
  · next bad =>
    have he := EndpointPanels.reject a z M h L hm.inside bad
    exact (Nat.eq_zero_of_le_zero ((card_le_univ _).trans_eq he)).symm

/-- Convert the bivariate distribution to the single evaluation used
for digit extraction, with the bound from the original margins. -/
theorem substitution :
    JointDecode.subst (ReversalCode.U M) (JointReversals.gen (tally M a z L D)) =
      Reversals.gen (encoded M a z L D) := by
  simp only [JointReversals.gen,Reversals.gen,map_sum,JointDecode.subst_mono,encoded]

def checkedTotal (j : ℕ) :=
  if Pass a z M h L then
    (Reversals.gen (fun v => tally M a z L D v true + tally M a z L D v false)).coeff j
  else 0

include hm in
theorem checked_total (j : ℕ) :
    checkedTotal M h a z L D j =
      #{X : Input M h a z | count X.val true + count X.val false = j} := by
  unfold checkedTotal
  split
  · next ok => exact total M h a z L D hm ok j
  · next bad =>
    have he := EndpointPanels.reject a z M h L hm.inside bad
    exact (Nat.eq_zero_of_le_zero ((card_le_univ _).trans_eq he)).symm

end TemporalFiber.TaggedWindows

namespace TemporalFiber.TaggedWindows.Propagation
open TaggedGroups Finset Windows Polynomial
open Groups (Block remaining)
open JointReversals (Pair Poly gen mono mono_add part liftBit lift_pow mono_sum hits windows diff blanks)
open Reversals (remember local_gen complement)
open scoped Classical
variable {n A : ℕ}

-- Adapt Reversals and JointReversals to groups indexed by the final pin.
def out (h k : Counts A) (g : Group A) := if g.1.2 then h g - k g else k g
def flips (s : State n A) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (s i).1.2 ≠ decide (i ∈ S)

def change (s : State n A) (g : Group A) (V : Finset (Fin n)) :=
  if g.1.2 then members s g \ V else V

theorem local_switch (s : State n A) (g : Group A) (U : Finset (Fin n))
    (v : ℕ) (hv : v ≤ hist s g) :
    Reversals.gen (fun t : ↥((members s g).powersetCard v) =>
      #(change s g t.val ∩ chosen s U g)) =
    B (hist s g) (allocation s U g) (if g.1.2 then hist s g - v else v) := by
  unfold change
  cases hg : g.1.2
  · exact local_gen (chosen_sub s U g) v
  · let e := complement (members s g) v hv
    exact (Equiv.sum_comp e (fun t => (X : ℕ[X]) ^ #(t.val ∩ chosen s U g))).trans
      (local_gen (chosen_sub s U g) _)

theorem partition (s : State n A) (V : Finset (Fin n)) :
    ∑ g, #(chosen s V g) = #V := by
  simp only [chosen,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp

def incoming (h k : Counts A) (L : ℕ) (t : Group A) :=
  ∑ g, if destination L g (!g.1.2) = t then out h k g else 0

theorem incoming_eq (s : State n A) (S : Finset (Fin n)) (L : ℕ) :
    allocation (advance s S L) (flips s S) = incoming (hist s) (allocation s S) L := by
  funext t
  unfold allocation incoming
  rw [← partition s]
  apply sum_congr rfl
  intro g _
  have he : chosen s (chosen (advance s S L) (flips s S) t) g =
      if destination L g (!g.1.2) = t then change s g (chosen s S g) else ∅ := by
    ext i
    by_cases hi : s i = g
    · cases hg : g.1.2 <;> by_cases h : i ∈ S <;>
        simp [chosen,flips,advance,change,members,h,hi,hg] <;> split <;> simp_all
    · split <;> simp [chosen,hi,change,members]; split <;> simp_all
  rw [he]
  split
  · unfold change out
    split
    · rw [card_sdiff_of_subset (chosen_sub s S g)]
      rfl
    · rfl
  · rfl

def history (past : Bool) (L : ℕ) (h k : Counts A) : Counts A :=
  if past = true ∧ L = 1 then incoming h k L else fun _ => 0

theorem history_eq (past : Bool) (s : State n A) (S : Finset (Fin n)) (L : ℕ) :
    allocation (advance s S L) (remember past L (flips s S)) =
      history past L (hist s) (allocation s S) := by
  unfold remember history
  split
  · exact incoming_eq s S L
  · funext g; simp [allocation,chosen]

def column (s : State n A) (i : Fin n) := (s i).1.2
def step (s : State n A) (S U : Finset (Fin n)) :=
  hits (column s) (flips s S ∩ U)

theorem split_step (s : State n A) (S U : Finset (Fin n)) :
    step s S U = ∑ g, part g.1.2 #(change s g (chosen s S g) ∩ chosen s U g) := by
  funext d
  unfold step hits
  rw [← partition s, Finset.sum_apply]
  apply sum_congr rfl
  intro g _
  unfold part
  split
  next hd =>
    congr 1
    ext i
    by_cases hi : s i = g
    · cases hg : g.1.2 <;> simp [chosen,flips,change,members,column,hi,← hd,hg]
    · simp [chosen,hi]
  next hd =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    have hh := (mem_filter.mp hm).2
    exact hd (he ▸ hh : g.1.2 = d)

def factor (h k u : Counts A) : Poly :=
  ∏ g, liftBit g.1.2 (B (h g) (u g) (out h k g))

theorem extension (s : State n A) (U : Finset (Fin n)) (k : Counts A)
    (hk : ∀ g, k g ≤ hist s g) :
    gen (fun v : Realizations s k => step s v.val U) =
      factor (hist s) k (allocation s U) := by
  let f := fun g (t : ↥((members s g).powersetCard (k g))) =>
    mono (part g.1.2 #(change s g t.val ∩ chosen s U g))
  have he (g) : liftBit g.1.2 (B (hist s g) (allocation s U g) (out (hist s) k g)) =
      ∑ t, f g t := by
    unfold out
    rw [← local_switch s g U (k g) (hk g),Reversals.gen,map_sum]
    simp only [lift_pow, f]
  unfold factor
  simp_rw [he]
  rw [Fintype.prod_sum f,← Equiv.sum_comp (choiceEquiv s k)]
  unfold gen
  apply sum_congr rfl
  intro v _
  dsimp only
  rw [split_step, mono_sum]
  rfl

/-- Count the intersection before resetting the history on a long block. -/
def reversals : (bs : List Block) → (s : State n A) → Bool → Finset (Fin n) →
    Suffix bs s → Pair
  | [], _, _, _, _ => 0
  | b::bs, s, past, U, v =>
    let V := flips s v.1.val
    step s v.1.val U + reversals bs (advance s v.1.val b.L) true (remember past b.L V) v.2

/-- Backward evaluation of the arc-pair products. Zero-completion branches
may be included because their entire suffix polynomial is zero. -/
def dp : List Block → Bool → Counts A → Counts A → Poly
  | [], _, h, _ => C (C (terminal h))
  | b::bs, past, h, u =>
    ∑ k : Alloc h b (remaining bs) bs.isEmpty, factor h (digits k) u *
      dp bs true (nextHist h (digits k) b.L) (history past b.L h (digits k))

theorem factor_first (s : State n A) (k : Counts A) (hk : ∀ g, k g ≤ hist s g) :
    factor (hist s) k (allocation s ∅) = C (C (TaggedGroups.multiplicity (hist s) k)) := by
  rw [← extension s ∅ k hk]
  simp [gen,step,hits,mono,card_realizations]

theorem gen_step (b : Block) (bs : List Block) (s : State n A)
    (past : Bool) (U : Finset (Fin n)) :
    gen (reversals (b::bs) s past U) =
    ∑ v : StepSet s b (remaining bs) bs.isEmpty, mono (step s v.val U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val))) := by
  let f (v : StepSet s b (remaining bs) bs.isEmpty) := Suffix bs (advance s v.val b.L)
  let e : (Σ v, f v) ≃ Suffix (b::bs) s := Equiv.refl _
  unfold gen
  rw [← Equiv.sum_comp e,Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← mono_add]
  rfl

theorem dp_correct (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n)) :
    dp bs past (hist s) (allocation s U) = gen (reversals bs s past U) := by
  induction bs generalizing s past U with
  | nil =>
    simp [dp,gen,mono,reversals,card_suffix,completions]
  | cons b bs ih =>
    rw [gen_step,dp]
    let e := splitStep s b (remaining bs) bs.isEmpty
    let f (v : StepSet s b (remaining bs) bs.isEmpty) := mono (step s v.val U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val)))
    conv_rhs => rw [← Equiv.sum_comp e.symm f,Fintype.sum_sigma]
    apply sum_congr rfl
    intro k _
    rw [← extension s U (digits k) k.property.1,gen,sum_mul]
    apply sum_congr rfl
    intro v _
    change _ = mono (step s v.val U) *
      gen (reversals bs (advance s v.val b.L) true (remember past b.L (flips s v.val)))
    rw [← ih,history_eq,hist_advance,v.property]

theorem first_arc (b : Block) (bs : List Block) (s : State n A) :
    dp (b::bs) false (hist s) (allocation s ∅) =
      ∑ k : Alloc (hist s) b (remaining bs) bs.isEmpty, C (C (TaggedGroups.multiplicity (hist s) (digits k))) *
        dp bs true (nextHist (hist s) (digits k) b.L) (fun _ => 0) := by
  rw [dp]
  apply sum_congr rfl
  intro k _
  rw [factor_first s (digits k) k.property.1]
  simp [history]

def expand : (bs : List Block) → (s : State n A) → Suffix bs s → List (Fin n → Bool)
  | [], _, _ => []
  | b::bs, s, v =>
    let t := advance s v.1.val b.L
    List.replicate b.L (column t) ++ expand bs t v.2

theorem windows_eq (bs : List Block) (s : State n A) (past : Bool) (U : Finset (Fin n))
    (v : Suffix bs s) (hl : ∀ b ∈ bs, 0 < b.L) :
    windows (column s) past U (expand bs s v) = reversals bs s past U v := by
  induction bs generalizing s past U with
  | nil => rfl
  | cons b bs ih =>
    have hb := hl b (by simp)
    have ht := ih (advance s v.1.val b.L) true (remember past b.L (flips s v.1.val))
      v.2 (fun c hc => hl c (by simp [hc]))
    have he : diff (column s) (column (advance s v.1.val b.L)) = flips s v.1.val := rfl
    have hr : List.replicate b.L (column (advance s v.1.val b.L)) =
        column (advance s v.1.val b.L) ::
          List.replicate (b.L-1) (column (advance s v.1.val b.L)) := by
      conv_lhs => arg 1; rw [show b.L = b.L-1+1 by omega]
      rw [List.replicate_succ]
    simp only [expand,hr,List.cons_append,windows,he,reversals,step]
    rw [← ht]
    by_cases h : b.L = 1
    · simp [remember,h]
    · rw [show b.L-1 = b.L-2+1 by omega, blanks]
      simp [remember,h]

def counts (bs : List Block) (s : State n A) (v : Suffix bs s) :=
  windows (column s) false ∅ (expand bs s v)

theorem distribution (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) :
    dp bs false (hist s) (allocation s ∅) = gen (counts bs s) := by
  rw [dp_correct]
  exact congrArg gen (funext fun v => (windows_eq bs s false ∅ v hl).symm)

-- The frontier proof follows LivePropagation. The final layer uses
-- TaggedGroups.Alloc with last = true, enforcing the prescribed endpoint.
section Frontier
variable {R : Type} [CommSemiring R]
abbrev Key (A : ℕ) := Counts A × Counts A
abbrev Factor (A : ℕ) (R : Type) := Counts A → Counts A → Counts A → R

structure Layer (A : ℕ) (R : Type) where
  keys : Finset (Key A)
  mass : Key A → R

variable (F : Factor A R)

def weight (past : Bool) (x : Key A) (k : Counts A) : R :=
  if past then F x.1 k x.2 else ↑(TaggedGroups.multiplicity x.1 k)

def target (past : Bool) (b : Block) (x : Key A) (k : Counts A) : Key A :=
  (nextHist x.1 k b.L, history past b.L x.1 k)

abbrev Arc (A : ℕ) (b : Block) (bs : List Block) :=
  Σ x : Key A, Alloc x.1 b (remaining bs) bs.isEmpty

def dest (past : Bool) {b : Block} {bs : List Block} (e : Arc A b bs) :=
  target past b e.1 (digits e.2)

def arcs (_past : Bool) (b : Block) (bs : List Block) (l : Layer A R) :
    Finset (Arc A b bs) :=
  l.keys.sigma fun x => univ.filter fun k : Alloc x.1 b (remaining bs) bs.isEmpty =>
    0 < completions bs (nextHist x.1 (digits k) b.L)

/-- Multiplicity is charged only on the first arc. Later factors already
count labelled choices. Incoming messages with the same (hist,u) are added. -/
def push (past : Bool) (b : Block) (bs : List Block) (l : Layer A R) : Layer A R :=
  let es := arcs past b bs l
  ⟨es.image (dest past), fun y => ∑ e ∈ es with dest past e = y,
    l.mass e.1 * weight F past e.1 (digits e.2)⟩

def run : List Block → Bool → Layer A R → Layer A R
  | [], _, l => l
  | b :: bs, past, l => run bs true (push F past b bs l)

def value : List Block → Bool → Key A → R
  | [], _, x => ↑(terminal x.1)
  | b :: bs, past, x => ∑ k : Alloc x.1 b (remaining bs) bs.isEmpty,
      weight F past x (digits k) * value bs true (target past b x (digits k))

theorem dead (bs : List Block) (past : Bool) (x : Key A)
    (h : completions bs x.1 = 0) : value F bs past x = 0 := by
  induction bs generalizing x past with
  | nil => simp [value,show terminal x.1 = 0 from h]
  | cons b bs ih =>
    rw [completions,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
    rw [value]
    apply sum_eq_zero
    intro k hk
    have hp : TaggedGroups.multiplicity x.1 (digits k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun g _ => (Nat.choose_pos (k.property.1 g)).ne'
    have hz := (Nat.mul_eq_zero.mp (h k hk)).resolve_left hp
    rw [ih true (target past b x (digits k)) hz,mul_zero]

def pairing (l : Layer A R) (f : Key A → R) := ∑ x ∈ l.keys, l.mass x * f x

theorem merge (past : Bool) (b : Block) (bs : List Block) (l : Layer A R)
    (f : Key A → R) :
    pairing (push F past b bs l) f =
      ∑ e ∈ arcs past b bs l, l.mass e.1 * weight F past e.1 (digits e.2) * f (dest past e) := by
  unfold pairing push
  dsimp only
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := dest past)
    (t := (arcs past b bs l).image (dest past)) (fun _ h => mem_image_of_mem _ h) _)
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]

theorem invariant (past : Bool) (b : Block) (bs : List Block) (l : Layer A R) :
    pairing (push F past b bs l) (value F bs true) =
      pairing l (value F (b::bs) past) := by
  rw [merge,arcs,sum_sigma,pairing]
  apply sum_congr rfl
  intro x _
  rw [value,mul_sum,sum_filter]
  apply sum_congr rfl
  intro k _
  dsimp only [dest]
  split
  · rw [mul_assoc]
  · next h =>
    have hz : completions bs (target past b x (digits k)).1 = 0 :=
      Nat.eq_zero_of_not_pos h
    rw [dead F bs true _ hz,mul_zero,mul_zero]

theorem propagate (bs : List Block) (past : Bool) (l : Layer A R) :
    pairing (run F bs past l) (value F [] true) = pairing l (value F bs past) := by
  induction bs generalizing past l with
  | nil => rfl
  | cons b bs ih => rw [run,ih,invariant]

def seed (bs : List Block) (s : State n A) : Layer A R :=
  ⟨if 0 < completions bs (hist s) then {(hist s, allocation s ∅)} else ∅,fun _ => 1⟩

def forward (bs : List Block) (s : State n A) :=
  run F bs false (seed bs s)

theorem live_run (bs : List Block) (past : Bool) (l : Layer A R)
    (hl : ∀ x ∈ l.keys, 0 < completions bs x.1) :
    ∀ x ∈ (run F bs past l).keys, terminal x.1 = 1 := by
  induction bs generalizing past l with
  | nil =>
    intro x hx
    have h := hl x hx
    rw [completions,terminal] at h
    unfold terminal
    split
    · rfl
    · next he => rw [ite_eq_right he] at h; omega
  | cons b bs ih =>
    rw [run]
    apply ih
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (mem_sigma.mp he).2).2

theorem result (bs : List Block) (s : State n A) :
    ∑ x ∈ (forward F bs s).keys, (forward F bs s).mass x =
    value F bs false (hist s,allocation s ∅) := by
  have hl : ∀ x ∈ (seed (R := R) bs s).keys, 0 < completions bs x.1 := by
    intro x hx
    simp only [seed] at hx
    split at hx
    · rwa [mem_singleton.mp hx]
    · simp at hx
  have h := live_run F bs false _ hl
  unfold forward
  calc
    _ = pairing (run F bs false (seed bs s)) (value F [] true) := by
      apply sum_congr rfl
      intro x hx
      rw [value,h x hx,Nat.cast_one,mul_one]
    _ = _ := by
      rw [propagate,pairing]
      by_cases hp : 0 < completions bs (hist s)
      · simp [seed,hp]
      · rw [dead F bs false _ (Nat.eq_zero_of_not_pos hp)]
        simp [seed,hp]

theorem joint_tail (bs : List Block) (x : Key A) :
    value factor bs true x = dp bs true x.1 x.2 := by
  induction bs generalizing x with
  | nil => simp [value,dp]
  | cons b bs ih =>
    rw [value,dp]
    apply sum_congr rfl
    intro k _
    rw [ih]
    rfl

theorem joint (bs : List Block) (s : State n A) (hl : ∀ b ∈ bs, 0 < b.L) :
    ∑ x ∈ (forward factor bs s).keys,
      (forward factor bs s).mass x =
      gen (counts bs s) := by
  rw [result,← distribution bs s hl]
  cases bs with
  | nil => simp [value,dp]
  | cons b bs =>
    rw [value,first_arc]
    apply sum_congr rfl
    intro k _
    rw [joint_tail]
    simp [weight,target,history]

end Frontier
end TemporalFiber.TaggedWindows.Propagation

namespace TemporalFiber.TaggedWindows
open Finset Blocks EndpointPanels EndpointPins Polynomial
open Preprocess (m reduced)
open ReversalCode (count)
open scoped Classical

theorem repeat_eq {n A : ℕ} (bs : List Groups.Block) (s : TaggedGroups.State n A)
    (v : TaggedGroups.Suffix bs s) :
    Propagation.expand bs s v =
      PanelWindows.repeatCols (bs.map Groups.Block.L) (TaggedGroups.columns bs s v) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [Propagation.expand,TaggedGroups.columns,List.map_cons,PanelWindows.repeatCols]
    dsimp only
    rw [ih]
    rfl

variable {n T k : ℕ} (M : Margins n T) (h : 0 < T) (a z : Pin n)
  (L : Layout T (k+1)) (D : Margins (m M) (k+1))

theorem lengths :
    (problem a M L D).map Groups.Block.L = List.ofFn (len L) := by
  rw [List.ofFn_succ]
  simp [problem,blocks,rest,tailBlocks,List.map_ofFn,Function.comp_def]

theorem positive (b : Groups.Block) (hb : b ∈ problem a M L D) : 0 < b.L := by
  have e := List.mem_map_of_mem (f := Groups.Block.L) hb
  rw [lengths,List.mem_ofFn] at e
  obtain ⟨i,hi⟩ := e
  rw [← hi]
  exact Blocks.positive L i

def polynomial :=
  let layer := Propagation.forward Propagation.factor (problem a M L D) (root a z M (rows M))
  ∑ x ∈ layer.keys, layer.mass x

variable (hm : Matches L (reduced M) D)

include hm in
theorem polynomial_eq (hp : Pass a z M h L) :
    polynomial M a z L D = JointReversals.gen (tally M a z L D) := by
  unfold polynomial
  dsimp only
  rw [Propagation.joint _ _ (positive M a L D)]
  apply congrArg JointReversals.gen
  funext v d
  rw [Propagation.counts,repeat_eq,lengths]
  change JointReversals.windows _ false ∅ (expanded M a z L D v) d = _
  rw [expansion M h a z L D hm hp,JointDecode.panel_windows,
    count_restrict M (original M h a z L D hm hp v).property.1,tally_eq M h a z L D hm hp]

/-- Fail before propagating when a pin conflicts with the margins. -/
def runJoint (i j : ℕ) :=
  if Pass a z M h L then
    let N := F a z M L D (rows M)
    JointDecode.read N (ReversalCode.U M)
      ((JointDecode.subst (ReversalCode.U M) (polynomial M a z L D)).eval (N+1)) i j
  else 0

def runTotal (j : ℕ) :=
  if Pass a z M h L then ((polynomial M a z L D).eval X).coeff j else 0

include hm in
theorem runJoint_eq (i j : ℕ) :
    runJoint M h a z L D i j =
      #{P : Input M h a z | count P.val true = i ∧ count P.val false = j} := by
  rw [← checked_joint M h a z L D hm,runJoint,checked]
  split
  · next hp => rw [polynomial_eq M h a z L D hm hp,substitution]; rfl
  · rfl

include hm in
theorem runTotal_eq (j : ℕ) :
    runTotal M h a z L D j =
      #{P : Input M h a z | count P.val true + count P.val false = j} := by
  rw [← checked_total M h a z L D hm,runTotal,checkedTotal]
  split
  · next hp =>
    rw [polynomial_eq M h a z L D hm hp]
    simp only [JointReversals.gen,Reversals.gen,JointReversals.mono,eval_finsetSum,
      eval_mul,eval_C,eval_pow,eval_X,← pow_add]
  · rfl

end TemporalFiber.TaggedWindows
