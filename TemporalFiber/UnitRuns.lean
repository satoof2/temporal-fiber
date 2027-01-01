module
public import TemporalFiber.FiberEquivCount
public import TemporalFiber.PanelVerifier
public import TemporalFiber.Frequencies
public import TemporalFiber.MinimumBox
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace TemporalFiber.UnitRuns
open PanelVerifier Finset
open scoped Classical
variable {n T : ℕ} (M : Margins n T) {X : Panel n T}

namespace Histogram

/-- Check the local constraints before interpreting a nonzero overlap as
continuation of a block. Row totals outside the time axis are impossible. -/
def Valid := (∀ i, M.r i ≤ T) ∧ ∀ j, M.d j ≤ 1

theorem valid_of_realizes (hc : ∀ t, M.c t = 1) (hx : realizes X M) : Valid M :=
  ⟨hx.margin_bounds.1,fun j => (hx.local_bounds j).1.trans_eq (hc _)⟩

theorem invalid_zero (hc : ∀ t, M.c t = 1) (h : ¬ Valid M) :
    Nat.card {Y // realizes Y M} = 0 := by
  have : IsEmpty {Y // realizes Y M} := ⟨fun y => h (valid_of_realizes M hc y.property)⟩
  exact Nat.card_of_isEmpty

theorem gain_loss (hc : ∀ t, M.c t = 1) (hx : realizes X M) (j : Boundary T) :
    transitionCount X j false true = 1 - M.d j ∧
    transitionCount X j true false = 1 - M.d j := by
  obtain ⟨_,hl,hr,_⟩ := hx.transition_sums j
  rw [hc] at hl hr
  omega

def positive := univ.filter (fun i => 0 < M.r i)
def rowLengths := (positive M).val.map M.r
def blockLengths := (labels M).val.map (len M)

theorem block_bounds {k : ℕ} (hk : k ∈ blockLengths M) : 0 < k ∧ k ≤ T := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hk
  obtain ⟨t,_,rfl⟩ := mem_image.mp (show b ∈ labels M from hb)
  unfold len
  exact ⟨card_pos.mpr ⟨t,by simp⟩,by simpa using (card_le_univ (univ.filter fun u => label M u = label M t))⟩

/-- Only the bins 1 through T are needed, including when T is zero. -/
def Match := (∀ i, M.r i ≤ T) ∧ ∀ k : Fin T,
  (rowLengths M).count (k.val+1) = (blockLengths M).count (k.val+1)

theorem match_iff : Match M ↔ rowLengths M = blockLengths M := by
  constructor
  · rintro ⟨hr,h⟩
    apply Multiset.ext.mpr
    intro k
    by_cases hk : 0 < k ∧ k ≤ T
    · simpa [Nat.sub_add_cancel (show 1 ≤ k from hk.1)] using h ⟨k-1,by omega⟩
    have a : k ∉ rowLengths M := by
      intro he
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp he
      exact hk ⟨(mem_filter.mp (show i ∈ positive M from hi)).2,hr i⟩
    rw [Multiset.count_eq_zero_of_notMem a,
      Multiset.count_eq_zero_of_notMem (fun hb => hk (block_bounds M hb))]
  · intro he
    refine ⟨fun i => ?_,fun _ => by rw [he]⟩
    by_cases hi : 0 < M.r i
    · have hm : M.r i ∈ rowLengths M := Multiset.mem_map.mpr
        ⟨i,show i ∈ positive M from mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
      rw [he] at hm
      exact (block_bounds M hm).2
    omega

theorem cardinality (h : Match M) : (labels M).card = (positive M).card := by
  have e := congrArg Multiset.card ((match_iff M).mp h).symm
  simpa [rowLengths,blockLengths] using e

/-- Reject invalid dimensions before comparing the positive length bins. -/
def test : Bool :=
  decide ((∀ j, M.d j ≤ 1) ∧ (∀ i, M.r i ≤ T) ∧ ∀ k : Fin T,
    (rowLengths M).count (k.val+1) = (blockLengths M).count (k.val+1))

theorem test_iff : test M = true ↔
    (∀ j, M.d j ≤ 1) ∧ rowLengths M = blockLengths M := by
  rw [test,decide_eq_true_eq,← match_iff]
  rfl

theorem gains_at_most_one (hc : ∀ t, M.c t = 1) (hx : realizes X M) (j : Boundary T) :
    transitionCount X j false true ≤ 1 ∧ transitionCount X j true false ≤ 1 := by
  rw [(gain_loss M hc hx j).1,(gain_loss M hc hx j).2]
  omega

end Histogram

/-- First column in each maximal block. -/
def starts := univ.filter fun t : Fin T => ∀ u, u < t → label M u ≠ label M t

theorem starts_card : (starts M).card = (labels M).card := by
  apply card_bij (fun t _ => label M t)
  · intro t _
    exact mem_image_of_mem _ (mem_univ _)
  · intro s hs t ht eq
    rcases lt_trichotomy s t with h|h|h
    · exact ((mem_filter.mp ht).2 s h eq).elim
    · exact h
    · exact ((mem_filter.mp hs).2 t h eq.symm).elim
  · intro b hb
    obtain ⟨t,_,rfl⟩ := mem_image.mp hb
    let f := univ.filter fun u => label M u = label M t
    have hf : f.Nonempty := ⟨t,by simp [f]⟩
    have e := (mem_filter.mp (f.min'_mem hf)).2
    refine ⟨f.min' hf,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
    intro u hu he
    exact hu.not_ge (f.min'_le u (mem_filter.mpr ⟨mem_univ _,he.trans e⟩))

theorem cut_iff (j : Boundary T) : right j ∈ starts M ↔ M.d j = 0 := by
  simp only [starts,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    by_contra e
    apply h (left j) (by simp [left,right])
    apply (same_block M (by simp [left,right] : left j ≤ right j)).mpr
    intro k hk ht
    have : k = j := Fin.ext (by simp only [left,right] at hk ht; omega)
    exact this.symm ▸ e
  · intro h u hu he
    have e := (same_block M hu.le).mp he
    simp only [Fin.lt_def,right] at hu
    exact e j (by omega) (Nat.lt_succ_self _) h

theorem sum_starts {m : ℕ} (A : Margins n (m+1)) (f : Fin (m+1) → ℕ) :
    ∑ t ∈ starts A, f t = f 0 + ∑ j : Fin m, if A.d j = 0 then f j.succ else 0 := by
  rw [show starts A = univ.filter (fun t => t ∈ starts A) by ext; simp, sum_filter, Fin.sum_univ_succ]
  have hz : (0 : Fin (m+1)) ∈ starts A := by simp [starts]
  rw [ite_eq_left hz]
  congr 1
  apply sum_congr rfl
  intro j _
  have h : j.succ ∈ starts A ↔ A.d j = 0 := cut_iff A j
  simp only [h]

theorem change_count (h : Restricted M) (ht : 0 < T) :
    MinimumBox.H M = 4*n-2 := by
  cases T with
  | zero => omega
  | succ m =>
    have hc := sum_starts M (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,starts_card,h.2.2.2.2.1] at hc
    have he (j : Boundary (m+1)) :
        MinimumBox.cost M (j,false,true) + MinimumBox.cost M (j,true,false) =
          2 * (if M.d j = 0 then 1 else 0) := by
      simp only [MinimumBox.cost,h.1]
      have := h.2.1 j
      split <;> omega
    unfold MinimumBox.H
    simp only [he,← mul_sum]
    change 2 * (∑ j : Fin m, if M.d j = 0 then 1 else 0) = _
    omega


theorem runs_starts (h : Restricted M) (hx : realizes X M) (i : Fin n) :
    Frequency.runs (X i) = ∑ t ∈ starts M, (X i t).toNat := by
  cases T with
  | zero => simp [Frequency.runs,starts]
  | succ m =>
    rw [Frequency.runs,sum_starts]
    congr 1
    apply sum_congr rfl
    intro j _
    change (!X i (left j) && X i (right j)).toNat =
      if M.d j = 0 then (X i (right j)).toNat else 0
    split
    next e =>
      have z := (hx.2.2 j).trans e
      have a := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z i (mem_univ _)
      cases l : X i (left j) <;> cases r : X i (right j) <;> try rfl
      simp [l,r] at a
    next e =>
      have hd := h.2.1 j
      have hf : Blocks.flat M j := by simp only [Blocks.flat,h.1]; omega
      rw [(Blocks.adjacent hx j).mp hf i]
      cases X i (right j) <;> rfl

def active (w : Word T) := univ.filter fun t => w t = true

theorem active_card (w : Word T) : (active w).card = weight w := by
  rw [active,card_filter,weight]
  apply sum_congr rfl
  intro t _
  cases w t <;> rfl

/-- Follow a row of ones back to the beginning of its block. -/
theorem active_start (h : Restricted M) (hx : realizes X M)
    (i : Fin n) (t : Fin T) (ht : X i t = true) :
    ∃ s ∈ starts M, X i s = true ∧ label M s = label M t := by
  let f := univ.filter fun u => X i u = true ∧ label M u = label M t
  have hf : f.Nonempty := ⟨t,by simp [f,ht]⟩
  let s := f.min' hf
  obtain ⟨hs,he⟩ := (mem_filter.mp (f.min'_mem hf)).2
  refine ⟨s,?_,hs,he⟩
  by_cases hz : s.val = 0
  · exact mem_filter.mpr ⟨mem_univ _,fun u hu => by omega⟩
  let j : Boundary T := ⟨s.val-1,by omega⟩
  have er : right j = s := Fin.ext (by simp [right,j]; omega)
  rw [← er,cut_iff]
  by_contra e
  have hd := h.2.1 j
  have flat : Blocks.flat M j := by simp only [Blocks.flat,h.1]; omega
  have a := (Blocks.adjacent hx j).mp flat
  have b := (adjacent M h hx j).mpr a
  rw [er] at a b
  have le : s ≤ left j := f.min'_le _ (mem_filter.mpr
    ⟨mem_univ _,(a i).trans hs,b.trans he⟩)
  simp only [Fin.le_def,left,j] at le
  omega

theorem runs_ge (h : Restricted M) (hx : realizes X M) (i : Fin n) :
    2 ≤ Frequency.runs (X i) := by
  let a := (starts M).filter fun t => X i t = true
  have ha : a.card = Frequency.runs (X i) := by
    rw [runs_starts M h hx]
    unfold a
    rw [card_filter]
    apply sum_congr rfl
    intro t _
    cases X i t <;> rfl
  by_contra! small
  have one := card_le_one.mp (show a.card ≤ 1 by omega)
  have pos : 0 < (active (X i)).card := by rw [active_card,hx.1]; exact h.2.2.1 i
  obtain ⟨t,ht⟩ := card_pos.mp pos
  obtain ⟨s,hs,es,ls⟩ := active_start M h hx i t (mem_filter.mp ht).2
  have sub : active (X i) ⊆ univ.filter (fun u => label M u = label M t) := by
    intro u hu
    obtain ⟨v,hv,ev,lv⟩ := active_start M h hx i u (mem_filter.mp hu).2
    have e : v = s := one v (mem_filter.mpr ⟨hv,ev⟩) s (mem_filter.mpr ⟨hs,es⟩)
    exact mem_filter.mpr ⟨mem_univ _,lv.symm.trans (e.symm ▸ ls)⟩
  have hh := card_le_card sub
  rw [active_card,hx.1] at hh
  exact (h.2.2.2.2.2.2 _ (mem_image_of_mem _ (mem_univ t)) i).not_ge hh

theorem two_runs (h : Restricted M) (hx : realizes X M) (i : Fin n) :
    Frequency.runs (X i) = 2 := by
  have eq : (∑ j, Frequency.runs (X j)) = 2*n := by
    simp only [runs_starts M h hx]
    rw [sum_comm]
    simp only [hx.2.1,h.1,sum_const,smul_eq_mul,mul_one,starts_card,h.2.2.2.2.1]
  by_contra ne
  have lt := sum_lt_sum (s := univ) (f := fun _ : Fin n => 2)
    (g := fun j => Frequency.runs (X j)) (fun j _ => runs_ge M h hx j)
    ⟨i,mem_univ _,lt_of_le_of_ne (runs_ge M h hx i) (Ne.symm ne)⟩
  simp [eq,Nat.mul_comm] at lt



namespace UnitColumns
abbrev Row := {i // 0 < M.r i}
abbrev Block := ↥(labels M)
abbrev Solution := {X : Panel n T // realizes X M}

def block (t : Fin T) : Block M := ⟨label M t,mem_image_of_mem _ (mem_univ _)⟩

theorem onto : Function.Surjective (block M) := by
  intro b
  obtain ⟨t,_,e⟩ := mem_image.mp b.property
  exact ⟨t,Subtype.ext e⟩

variable (hc : ∀ t, M.c t = 1) (hd : ∀ j, M.d j ≤ 1)
include hc hd in
theorem constant (hx : realizes X M) (i : Fin n) {s t : Fin T}
    (h : block M s = block M t) : X i s = X i t := by
  let rec aux (hc : ∀ t, M.c t = 1) (hd : ∀ j, M.d j ≤ 1) (u v : Fin T) (hu : u ≤ v) (e : label M u = label M v) : X i u = X i v := by
    by_cases he : u = v
    · rw [he]
    let j : Boundary T := ⟨u.val,by omega⟩
    have hn := (same_block M hu).mp e j le_rfl (by simp [j]; omega)
    have hf : Blocks.flat M j := by
      have := hd j
      simp only [Blocks.flat,hc]; omega
    have eq : label M (right j) = label M v :=
      (same_block M (by change u.val+1 ≤ v.val; omega)).mpr
        (fun k hk => (same_block M hu).mp e k (by simp [right,j] at hk; omega))
    exact ((Blocks.adjacent hx j).mp hf i).trans
      (aux hc hd (right j) v (by change u.val+1 ≤ v.val; omega) eq)
  termination_by v.val - u.val
  decreasing_by simp [right]; omega
  rcases le_total s t with a|a
  · exact aux hc hd s t a (congrArg Subtype.val h)
  · exact (aux hc hd t s a (congrArg Subtype.val h.symm)).symm

include hc in
theorem unique (x : Solution M) (t : Fin T) : ∃! i, x.val i t = true := by
  have h : (univ.filter fun i => x.val i t = true).card = 1 := by
    rw [← hc t,← x.property.2.1,card_filter]
    apply sum_congr rfl
    intro i _
    cases x.val i t <;> rfl
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have e (k : Fin n) : x.val k t = true ↔ k = i := by
    simpa using (show k ∈ univ.filter (fun a => x.val a t = true) ↔ k ∈ ({i} : Finset (Fin n)) by rw [hi])
  exact ⟨i,(e i).mpr rfl,fun k => (e k).mp⟩

include hc hd in
theorem owner_exists (x : Solution M) (b : Block M) :
    ∃ i : Row M, ∀ t, block M t = b → x.val i.val t = true := by
  obtain ⟨s,rfl⟩ := onto M b
  obtain ⟨i,hi,_⟩ := unique M hc x s
  have hp : 0 < M.r i := by
    rw [← x.property.1,← active_card,card_pos]
    exact ⟨s,by simp [active,hi]⟩
  exact ⟨⟨i,hp⟩,fun t e => (constant M hc hd x.property i e).trans hi⟩

noncomputable def owner (x : Solution M) (b : Block M) :=
  (owner_exists M hc hd x b).choose

theorem owner_iff (x : Solution M) (t : Fin T) (i : Fin n) :
    x.val i t = true ↔ (owner M hc hd x (block M t)).val = i := by
  have h : x.val (owner M hc hd x (block M t)).val t = true :=
    (owner_exists M hc hd x (block M t)).choose_spec t rfl
  exact ⟨fun e => (unique M hc x t).unique h e,fun e => e ▸ h⟩

theorem owner_onto (x : Solution M) : Function.Surjective (owner M hc hd x) := by
  intro i
  have hp := i.property
  rw [← x.property.1,← active_card,card_pos] at hp
  obtain ⟨t,ht⟩ := hp
  exact ⟨block M t,Subtype.ext ((owner_iff M hc hd x t i.val).mp (mem_filter.mp ht).2)⟩


abbrev Size := Fin (T+1+∑ i, M.r i)
def rowSize (i : Row M) : Size M :=
  ⟨M.r i.val,by
    have h := single_le_sum (f := M.r) (fun _ _ => Nat.zero_le _) (mem_univ i.val)
    omega⟩
def blockSize (b : Block M) : Size M :=
  ⟨len M b.val,by
    have h : len M b.val ≤ T := (card_le_univ _).trans (by simp)
    omega⟩
abbrev Matching := FiberEquivCount.Preserving (blockSize M) (rowSize M)

def paint (e : Block M ≃ Row M) : Panel n T :=
  fun i t => decide ((e (block M t)).val = i)

theorem paint_weight (e : Block M ≃ Row M) (b : Block M) :
    weight (paint M e (e b).val) = len M b.val := by
  rw [← active_card]
  unfold active len
  congr 1
  apply filter_congr
  intro t _
  simp only [paint,decide_eq_true_eq,← Subtype.ext_iff,e.injective.eq_iff]
  exact Subtype.ext_iff

theorem paint_col (e : Block M ≃ Row M) (t : Fin T) :
    ∑ i, (paint M e i t).toNat = 1 := by
  rw [sum_eq_single (e (block M t)).val]
  · simp [paint]
  · intro i _ ne; simp [paint,Ne.symm ne]
  · simp

include hd in
theorem paint_adj (e : Block M ≃ Row M) (j : Boundary T) :
    ∑ i, (paint M e i (left j) && paint M e i (right j)).toNat = M.d j := by
  have eq : block M (left j) = block M (right j) ↔ M.d j ≠ 0 := by
    change (⟨_,_⟩ : Block M) = ⟨_,_⟩ ↔ _
    rw [Subtype.ext_iff]
    change label M (left j) = label M (right j) ↔ _
    rw [same_block M (by simp [left,right])]
    exact ⟨fun h => h j le_rfl (Nat.lt_succ_self _),fun h k a b => by
      have : k = j := Fin.ext (by simp [left,right] at a b; omega)
      rwa [this]⟩
  rw [sum_eq_single (e (block M (left j))).val]
  · have h := hd j
    by_cases z : M.d j = 0
    · have ne : (e (block M (right j))).val ≠ (e (block M (left j))).val :=
        fun a => (eq.mp (e.injective (Subtype.ext a.symm))) z
      simp [paint,ne,z]
    · simp [paint,eq.mpr z,show M.d j = 1 by omega]
  · intro i _ ne; simp [paint,Ne.symm ne]
  · simp

include hc hd in
theorem paint_realizes (e : Matching M) : realizes (paint M e.val) M := by
  refine ⟨fun i => ?_,fun t => (paint_col M e.val t).trans (hc t).symm,paint_adj M hd e.val⟩
  by_cases h : 0 < M.r i
  · obtain ⟨b,hb⟩ := e.val.surjective ⟨i,h⟩
    have a := paint_weight M e.val b
    have c := congrArg Fin.val (e.property b)
    rw [hb] at a c
    exact a.trans c.symm
  · have ne (t : Fin T) : (e.val (block M t)).val ≠ i :=
      fun he => h (he ▸ (e.val (block M t)).property)
    simp [weight,paint,ne,show M.r i = 0 by omega]

variable (hnum : Fintype.card (Block M) = Fintype.card (Row M))

noncomputable def assignment (x : Solution M) : Block M ≃ Row M :=
  Equiv.ofBijective (owner M hc hd x)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨owner_onto M hc hd x,hnum⟩)

theorem recover (x : Solution M) : paint M (assignment M hc hd hnum x) = x.val := by
  funext i t
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (owner_iff M hc hd x t i).symm


noncomputable def correspondence : Solution M ≃ Matching M where
  toFun x := ⟨assignment M hc hd hnum x,fun b => by
    apply Fin.ext
    have a := paint_weight M (assignment M hc hd hnum x) b
    rw [recover,x.property.1] at a
    exact a⟩
  invFun e := ⟨paint M e.val,paint_realizes M hc hd e⟩
  left_inv x := Subtype.ext (recover M hc hd hnum x)
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro b
    obtain ⟨t,rfl⟩ := onto M b
    apply Subtype.ext
    apply (owner_iff M hc hd ⟨paint M e.val,paint_realizes M hc hd e⟩ t _).mp
    exact decide_eq_true rfl

open Histogram

theorem block_count (k : ℕ) :
    Fintype.card {b : Block M // len M b.val = k} = (blockLengths M).count k := by
  rw [blockLengths,Multiset.count_map]
  change _ = ((labels M).filter fun b => k = len M b).card
  rw [← Fintype.card_coe]
  exact Fintype.card_congr {
    toFun := fun b => ⟨b.val.val,mem_filter.mpr ⟨b.val.property,b.property.symm⟩⟩
    invFun := fun b => ⟨⟨b.val,(mem_filter.mp b.property).1⟩,(mem_filter.mp b.property).2.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem row_count (k : ℕ) :
    Fintype.card {i : Row M // M.r i.val = k} = (rowLengths M).count k := by
  rw [rowLengths,Multiset.count_map]
  change _ = ((positive M).filter fun i => k = M.r i).card
  rw [← Fintype.card_coe]
  exact Fintype.card_congr {
    toFun := fun i => ⟨i.val.val,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,i.val.property⟩,i.property.symm⟩⟩
    invFun := fun i => ⟨⟨i.val,(mem_filter.mp (mem_filter.mp i.property).1).2⟩,
      (mem_filter.mp i.property).2.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem lengths_eq (e : Matching M) : rowLengths M = blockLengths M := by
  apply Multiset.ext.mpr
  intro k
  rw [← row_count,← block_count]
  symm
  exact Fintype.card_congr (e.val.subtypeEquiv (fun b => by
    have a : M.r (e.val b).val = len M b.val := congrArg Fin.val (e.property b)
    rw [a]))

theorem block_bin (k : Size M) :
    Fintype.card {b : Block M // blockSize M b = k} = (blockLengths M).count k.val := by
  rw [← block_count]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Fin.ext_iff))

theorem row_bin (k : Size M) :
    Fintype.card {i : Row M // rowSize M i = k} = (rowLengths M).count k.val := by
  rw [← row_count]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Fin.ext_iff))


def factorials := ∏ k : Size M, Nat.factorial ((blockLengths M).count k.val)

theorem matching_card (h : rowLengths M = blockLengths M) :
    Nat.card (Matching M) = factorials M := by
  unfold Matching
  rw [Nat.card_eq_fintype_card,FiberEquivCount.card]
  · exact prod_congr rfl fun k _ => congrArg Nat.factorial (block_bin M k)
  · intro k
    rw [block_bin,row_bin,h]

theorem num_eq (h : (labels M).card = (positive M).card) :
    Fintype.card (Block M) = Fintype.card (Row M) := by
  rw [Fintype.card_coe,h]
  exact (Fintype.card_subtype _).symm

include hc in
/-- The Boolean test includes the local overlap check, so even malformed
unit-column margins are covered. Empty products of assignments count once. -/
theorem count_formula (h : (labels M).card = (positive M).card) :
    Nat.card {Y // realizes Y M} = if test M then factorials M else 0 := by
  split
  next ht =>
    obtain ⟨hd',he⟩ := (test_iff M).mp ht
    exact (Nat.card_congr (correspondence M hc hd' (num_eq M h))).trans (matching_card M he)
  next ht =>
    have : IsEmpty (Solution M) := by
      refine ⟨fun x => ht ((test_iff M).mpr ?_)⟩
      have hd' := (valid_of_realizes M hc x.property).2
      exact ⟨hd',lengths_eq M (correspondence M hc hd' (num_eq M h) x)⟩
    exact Nat.card_of_isEmpty (α := Solution M)

include hc hd in
theorem count_of_match (he : rowLengths M = blockLengths M) :
    Nat.card {Y // realizes Y M} = factorials M := by
  rw [count_formula M hc (cardinality M ((match_iff M).mpr he)),
    ite_eq_left ((test_iff M).mpr ⟨hd,he⟩)]

include hc in
theorem count_of_mismatch (h : (labels M).card = (positive M).card)
    (he : rowLengths M ≠ blockLengths M) : Nat.card {Y // realizes Y M} = 0 := by
  rw [count_formula M hc h,ite_eq_right (fun ht => he ((test_iff M).mp ht).2)]

end UnitColumns
end TemporalFiber.UnitRuns
