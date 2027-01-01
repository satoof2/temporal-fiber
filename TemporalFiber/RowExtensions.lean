module
public import TemporalFiber.DenseRun
public import TemporalFiber.RowTableCost
public import TemporalFiber.RowDP
public import TemporalFiber.MinimumBox

@[expose] public section
namespace TemporalFiber.RowExtensions
noncomputable section
open MinimumBox Submodule
variable {n T : ℕ} (M : Margins n T)

def incoming (T : ℕ) : List (Cell T) :=
  (Finset.univ : Finset (Boundary T)).toList.flatMap fun t => [(t,true,true),(t,false,true)]

theorem right_bit (t : Boundary T) :
    bit (right t) = cell (t,true,true) + cell (t,false,true) := by
  apply Subtype.ext
  funext w
  change (bit _).val w = (cell _).val w + (cell _).val w
  rw [bit_apply,cell_apply,cell_apply]
  cases w (left t) <;> cases w (right t) <;> simp [bitQ,ind]

theorem incoming_span (ht : 2 ≤ T) : spanList proj (incoming T) = ⊤ := by
  let S := spanList proj (incoming T)
  let F := S.mkQ.comp (U T).mkQ
  have mem (t : Boundary T) (b : Bool) : F (cell (t,b,true)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    apply subset_span
    refine ⟨(t,b,true),?_,rfl⟩
    change (t,b,true) ∈ incoming T
    cases b <;> simp [incoming]
  have aff (p) : F (affineScore T p) = 0 := by
    have e : (U T).mkQ (affineScore T p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
    exact (congrArg S.mkQ e).trans (map_zero _)
  have hr (t : Boundary T) : F (bit (right t)) = 0 := by
    rw [right_bit,map_add,mem,mem,add_zero]
  have hb (i : Fin T) : F (bit i) = 0 := by
    have hs := aff (0,1)
    rw [← score_sum,map_sum] at hs
    have other (j : Fin T) (hj : j.val ≠ 0) : F (bit j) = 0 := by
      let t : Boundary T := ⟨j.val-1,by omega⟩
      have e : right t = j := Fin.ext (by simp [right,t]; omega)
      rw [← e,hr]
    by_cases hi : i.val = 0
    · rw [Finset.sum_eq_single i (fun j _ ne => other j (by omega))
        (by simp)] at hs
      exact hs
    exact other i hi
  apply top_unique
  intro y _
  obtain ⟨f,rfl⟩ := (U T).mkQ_surjective y
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply kill_all ht F _ aff f
  intro t
  refine ⟨mem t false,?_⟩
  have e := congrArg F (step_bit t)
  rw [map_sub,map_sub,hb,hb,mem,sub_zero,zero_sub] at e
  exact neg_eq_zero.mp e.symm

variable (hc : ∀ t, M.c t = 1) (hd : ∀ t, M.d t = 0)
include hc hd

theorem switch_volume : Gsw M = 4^(T-1) := by
  simp [Gsw,cost,hc,hd,Boundary]

theorem incoming_volume : boxProd (cost M) (incoming T) = 2^(T-1) := by
  have e (l : List (Boundary T)) :
      boxProd (cost M) (l.flatMap fun t => [(t,true,true),(t,false,true)]) = 2^l.length := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      unfold boxProd at *
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
        List.prod_cons,ih,List.length_cons,pow_succ]
      simp only [cost,hc,hd]
      omega
  simpa [incoming,Boundary] using e (Finset.univ : Finset (Boundary T)).toList

theorem zero_iff (hn : 3 ≤ n) (k : Cell T) : cost M k = 0 ↔ k.2 = (true,true) := by
  obtain ⟨t,a,b⟩ := k
  cases a <;> cases b <;> simp [cost,hc,hd]; omega

theorem zero_bound (hn : 3 ≤ n) :
    (low (cost M) 0 (greedy M)).length ≤ T-1 := by
  have ho : (ordered M).Nodup := by
    unfold ordered
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hg : (greedy M).Nodup := ho.sublist (select_sublist _ _)
  let l := low (cost M) 0 (greedy M)
  have hz (k : Cell T) (hk : k ∈ l) : k.2 = (true,true) :=
    (zero_iff M hc hd hn k).mp (Nat.eq_zero_of_le_zero
      (of_decide_eq_true (List.mem_filter.mp hk).2))
  have hl : l.Nodup := hg.filter _
  have hm : (l.map Prod.fst).Nodup :=
    hl.map_on (fun x hx y hy e => Prod.ext e ((hz x hx).trans (hz y hy).symm))
  have h := Finset.card_le_univ (l.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hm,List.length_map,Fintype.card_fin] at h
  exact h

omit hc hd in
theorem positive_product (l : List (Cell T)) :
    2^(l.length - (low (cost M) 0 l).length) ≤ boxProd (cost M) l := by
  induction l with
  | nil => exact le_rfl
  | cons k l ih =>
    have he : boxProd (cost M) (k::l) = (1+cost M k)*boxProd (cost M) l := rfl
    rw [he,List.length_cons]
    by_cases hz : cost M k = 0
    · simpa [low,hz] using ih
    have h : (low (cost M) 0 l).length ≤ l.length := List.length_filter_le _ _
    have e : low (cost M) 0 (k::l) = low (cost M) 0 l := by simp [low,hz]
    rw [e,show l.length+1-(low (cost M) 0 l).length =
      l.length-(low (cost M) 0 l).length+1 by omega,pow_succ',Nat.mul_comm 2 _]
    rw [Nat.mul_comm (1+cost M k)]
    exact Nat.mul_le_mul ih (by omega)

theorem minimum_volume (hn : 3 ≤ n) (ht : 2 ≤ T) : Gstar M = 2^(T-1) := by
  have h : Local M := by intro t; simp [hc,hd]; omega
  apply le_antisymm
  · rw [← incoming_volume M hc hd]
    exact optimal M ht h (ordered_all M) (ordered_sorted M) cell (cost M) (incoming T)
      (fun k _ => cell_admissible k) (fun k _ => target M h k) (incoming_span ht)
  · apply le_trans _ (positive_product M (greedy M))
    have hl := (theorem_one M ht h).2.1
    have hz := zero_bound M hc hd hn
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem unit_volumes (hn : 3 ≤ n) (ht : 2 ≤ T) :
    Gsw M = 4^(T-1) ∧ Gstar M = 2^(T-1) :=
  ⟨switch_volume M hc hd,minimum_volume M hc hd hn ht⟩

end
end TemporalFiber.RowExtensions

namespace TemporalFiber.RowExtensions
noncomputable section
open RowDP
open scoped Classical
variable {Q F α : Type} {t n T : ℕ}

/-- The reset map may retain a panel-wide statistic. -/
structure Machine (Q : Type) where
  reset : Q → Q
  delta : Q → Bool → Q
  accept : Q → Prop

def run (δ : Q → Bool → Q) : ∀ {t}, Q → Word t → Q
  | 0, q, _ => q
  | _+1, q, w => run δ (δ q (w 0)) (tail w)

@[simp] theorem run_cons (δ : Q → Bool → Q) (q : Q) (b : Bool) (w : Word t) :
    run δ q (Fin.cons b w) = run δ (δ q b) w := by
  rw [run,Fin.cons_zero]
  congr 1

def suffix (P : Q → α → Prop) (C : α → F → ℕ) (pin : Fin t → Bool → Prop)
    (d : Charge F t) (r u : ℕ) (p : Option Bool) (a : F → ℕ)
    (δ : Q → Bool → Q) (q : Q) (z : Word t × α) :=
  completions (P (run δ q z.1)) C pin d r u p a z

theorem product_step (P : Q → α → Prop) (C : α → F → ℕ) (pin : Fin (t+1) → Bool → Prop)
    (d : Charge F (t+1)) (r u : ℕ) (p : Option Bool) (a : F → ℕ)
    (δ : Q → Bool → Q) (q : Q) (b : Bool) (z : Word t × α) :
    suffix P C pin d r u p a δ q (Fin.cons b z.1,z.2) ↔
    allowed pin d r u p a b ∧ suffix P C (tail pin) (tail d) r (u+b.toNat)
      (some b) (fun f => a f - d 0 p b f) δ (δ q b) z := by
  simp only [suffix,run_cons]
  exact RowDP.step _ _ _ _ _ _ _ _ _ _

def productRow (P : Q → α → Prop) (C : α → F → ℕ)
    (next : ∀ q (a : F → ℕ), Ranked (fun x => P q x ∧ ∀ f, C x f = a f))
    (δ : Q → Bool → Q) (r : ℕ) : ∀ {t} (pin : Fin t → Bool → Prop) (d : Charge F t)
      (u : ℕ) (p : Option Bool) (a : F → ℕ) (q : Q), Ranked (suffix P C pin d r u p a δ q)
  | 0, pin, d, u, p, a, q => by
    by_cases h : u = r
    · exact transport (Equiv.uniqueProd α (Word 0)).symm
        (by intro x; simp [suffix,run,completions,valid,weight,spend,h,Equiv.uniqueProd]) (next q a)
    · exact dead fun z => by simp [suffix,completions,weight,h]
  | t+1, pin, d, u, p, a, q => fork _ (prepend t α) fun b => by
    by_cases h : allowed pin d r u p a b
    · exact transport (Equiv.refl _) (fun z =>
        ((product_step P C pin d r u p a δ q b z).trans (and_iff_right h)).symm)
        (productRow P C next δ r (tail pin) (tail d) (u+b.toNat) (some b)
          (fun f => a f - d 0 p b f) (δ q b))
    · exact dead fun z hz => h ((product_step P C pin d r u p a δ q b z).mp hz).1

def accepts (final : Q → Prop) : ∀ {n}, (Fin n → Machine Q) → Q → Panel n T → Prop
  | 0, _, q, _ => final q
  | _+1, m, q, X =>
    let v := run (m 0).delta ((m 0).reset q) (X 0)
    (m 0).accept v ∧ accepts final (tail m) v (tail X)

def productSolve (d : Charge F T) (final : Q → Prop) :
    ∀ {n} (m : Fin n → Machine Q) (r : Fin n → ℕ) (pins : Fin n → Fin T → Bool → Prop)
    (q : Q) (a : F → ℕ), Ranked (fun X => (rowsOK r pins X ∧ accepts final m q X) ∧
      ∀ f, used d X f = a f)
  | 0, _, _, _, _, _ => leaf _
  | n+1, m, r, pins, q, a => by
    let P := fun v (X : Panel n T) =>
      (m 0).accept v ∧ rowsOK (tail r) (tail pins) X ∧ accepts final (tail m) v X
    have next (v : Q) (b : F → ℕ) : Ranked (fun X => P v X ∧ ∀ f, used d X f = b f) := by
      by_cases h : (m 0).accept v
      · exact transport (Equiv.refl _) (by intro X; simp [P,h])
          (productSolve d final (tail m) (tail r) (tail pins) v b)
      · exact dead fun X hx => h hx.1.1
    exact transport (Fin.consEquiv (fun _ : Fin (n+1) => Word T))
      (by
        rintro ⟨w,X⟩
        simp only [suffix,completions,P,Fin.consEquiv_apply,rowsOK,Fin.forall_fin_succ,
          Fin.cons_zero,Fin.cons_succ,used,Fin.sum_univ_succ,accepts,tail,zero_add]
        tauto)
      (productRow P (used d) next (m 0).delta (r 0) (pins 0) d 0 none a ((m 0).reset q))

def restricted (M : Margins n T) (s : F → RowDP.Cell T) (a : F → ℕ)
    (hs : Sufficient M s a) (pins : Fin n → Fin T → Bool → Prop)
    (m : Fin n → Machine Q) (q : Q) (final : Q → Prop) :
    Ranked (fun X => pinned M pins X ∧ accepts final m q X) :=
  transport (Equiv.refl _) (by
    intro X
    simp only [Equiv.refl_apply,pinned,spent,rowsOK]
    constructor
    · rintro ⟨⟨hr,hq⟩,ha⟩
      exact ⟨⟨(hs X (fun i => (hr i).2)).mpr ha,fun i => (hr i).1⟩,hq⟩
    · rintro ⟨⟨hx,hp⟩,hq⟩
      exact ⟨⟨fun i => ⟨hp i,hx.1 i⟩,hq⟩,(hs X hx.1).mp hx⟩)
    (productSolve (tick s) final m M.r pins q a)


abbrev Memory := Option Bool × Option Bool
abbrev Mark := Memory → Bool → Bool
abbrev Counter (B : ℕ) := Memory × Fin (B+1)

def shift (h : Memory) (b : Bool) : Memory := (h.2,some b)

def events (f : Mark) : ∀ {t}, Memory → Word t → ℕ
  | 0, _, _ => 0
  | _+1, h, w => (f h (w 0)).toNat + events f (shift h (w 0)) (tail w)

def tally (f : Mark) (w : Word T) := events f (none,none) w

def advance (f : Mark) (B : ℕ) (q : Counter B) (b : Bool) : Counter B :=
  (shift q.1 b,⟨min B (q.2.val + (f q.1 b).toNat),by omega⟩)

theorem counter_card (B : ℕ) : Fintype.card (Counter B) = 9*(B+1) := by
  simp [Counter,Memory,Fintype.card_prod]

theorem advance_spec (f : Mark) (B : ℕ) (q : Counter B) (w : Word T) :
    (run (advance f B) q w).2.val = min B (q.2.val + events f q.1 w) := by
  induction T generalizing q with
  | zero => simp [run,events,Nat.min_eq_right (Nat.le_of_lt_succ q.2.isLt)]
  | succ T ih =>
    rw [run,events,ih]
    simp only [advance]
    omega

def pairMark (h : Memory) (b : Bool) := h.2 == some true && b
def flipMark : Mark
  | (some a,some b), c => (a != b) && (b != c)
  | _, _ => false

def pairs (w : Word T) :=
  ∑ j : Boundary T, (w (left j) && w (right j)).toNat

def flips (w : Word T) :=
  ∑ j : Fin (T-2), ((w ⟨j.val,by omega⟩ != w ⟨j.val+1,by omega⟩) &&
    (w ⟨j.val+1,by omega⟩ != w ⟨j.val+2,by omega⟩)).toNat

theorem pair_spec (w : Word T) : tally pairMark w = pairs w := by
  induction T with
  | zero => simp [tally,events,pairs,Boundary]
  | succ T ih =>
    cases T with
    | zero => simp [tally,events,pairMark,pairs,Boundary]
    | succ k =>
      have e : pairs w = (w 0 && tail w 0).toNat + pairs (tail w) := by
        unfold pairs
        erw [Fin.sum_univ_succ]
        rfl
      rw [e,← ih (tail w)]
      unfold tally
      rw [events,events,events]
      simp [pairMark,shift]
      cases k <;> rfl

theorem flip_spec (w : Word T) : tally flipMark w = flips w := by
  induction T with
  | zero => simp [tally,events,flips]
  | succ T ih =>
    match T with
    | 0 => simp [tally,events,flipMark,flips]
    | 1 => simp [tally,events,flipMark,flips,shift]
    | k+2 =>
      have e : flips w = ((w 0 != tail w 0) && (tail w 0 != tail (tail w) 0)).toNat +
          flips (tail w) := by
        unfold flips
        erw [Fin.sum_univ_succ]
        rfl
      rw [e,← ih (tail w)]
      simp only [tally,events,shift,flipMark,Bool.toNat_false,Nat.zero_add]

theorem pairs_le (w : Word T) : pairs w ≤ T := by
  calc
    _ ≤ ∑ _j : Boundary T, 1 := Finset.sum_le_sum fun _ _ => Bool.toNat_le _
    _ ≤ T := by simp [Boundary]

theorem flips_le (w : Word T) : flips w ≤ T-2 := by
  calc
    _ ≤ ∑ _j : Fin (T-2), 1 := Finset.sum_le_sum fun _ _ => Bool.toNat_le _
    _ = T-2 := by simp

def origin (B : ℕ) : Counter B := ((none,none),0)

def pairMachine (T k : ℕ) : Machine (Counter T) where
  reset _ := origin T
  delta := advance pairMark T
  accept q := q.2.val = k

theorem pairs_accept (ks : Fin n → ℕ) (q : Counter T) (X : Panel n T) :
    accepts (fun _ => True) (fun i => pairMachine T (ks i)) q X ↔
      ∀ i, pairs (X i) = ks i := by
  induction n generalizing q with
  | zero => simp [accepts]
  | succ n ih =>
    rw [accepts,Fin.forall_fin_succ]
    change (run (advance pairMark T) (origin T) (X 0)).2.val = ks 0 ∧
      accepts _ (fun i => pairMachine T (tail ks i)) _ (tail X) ↔ _
    rw [ih,advance_spec]
    simp only [origin,Fin.val_zero,Nat.zero_add,show events pairMark (none,none) (X 0) = pairs (X 0) from pair_spec _,
      Nat.min_eq_right (pairs_le _),tail]


def totalFlips (X : Panel n T) := ∑ i, flips (X i)

theorem total_bound (X : Panel n T) : totalFlips X ≤ n*(T-2) := by
  calc
    _ ≤ ∑ _i : Fin n, (T-2) := Finset.sum_le_sum fun i _ => flips_le (X i)
    _ = _ := by simp

def flipMachine (B : ℕ) : Machine (Counter B) where
  reset q := ((none,none),q.2)
  delta := advance flipMark B
  accept _ := True

theorem carry (B : ℕ) (q : Counter B) (X : Panel n T) (k : ℕ) :
    accepts (fun v => v.2.val = k) (fun _ => flipMachine B) q X ↔
    min B (q.2.val + totalFlips X) = k := by
  induction n generalizing q with
  | zero => simp [accepts,totalFlips,Nat.min_eq_right (Nat.le_of_lt_succ q.2.isLt)]
  | succ n ih =>
    have e : totalFlips X = flips (X 0) + totalFlips (tail X) := by
      rw [totalFlips,Fin.sum_univ_succ]; rfl
    rw [accepts,e]
    change True ∧ accepts (fun v => v.2.val = k) (fun _ => flipMachine B)
      (run (advance flipMark B) ((none,none),q.2) (X 0)) (tail X) ↔ _
    rw [true_and,ih,advance_spec]
    change min B (min B (q.2.val + tally flipMark (X 0)) + totalFlips (tail X)) = k ↔ _
    rw [flip_spec]
    omega

theorem flip_accept (X : Panel n T) (k : ℕ) :
    accepts (fun v => v.2.val = k) (fun _ => flipMachine (n*(T-2)))
      (origin (n*(T-2))) X ↔ totalFlips X = k := by
  rw [carry]
  simp [origin,Nat.min_eq_right (total_bound X)]

variable (M : Margins n T) (s : F → RowDP.Cell T) (a : F → ℕ)
  (hs : Sufficient M s a) (pins : Fin n → Fin T → Bool → Prop)

def pairRanks (ks : Fin n → ℕ) : Ranked (fun X => pinned M pins X ∧ ∀ i, pairs (X i) = ks i) :=
  transport (Equiv.refl _) (fun X => and_congr_right fun _ => pairs_accept ks _ X)
    (restricted M s a hs pins (fun i => pairMachine T (ks i)) (origin T) (fun _ => True))

def flipRanks (k : ℕ) : Ranked (fun X => pinned M pins X ∧ totalFlips X = k) :=
  transport (Equiv.refl _) (fun X => and_congr_right fun _ => flip_accept X k)
    (restricted M s a hs pins (fun _ => flipMachine (n*(T-2))) (origin _)
      (fun v => v.2.val = k))

def histogram (k : Fin (n*(T-2)+1)) := (flipRanks M s a hs pins k.val).count

theorem bin_count (k : Fin (n*(T-2)+1)) :
    histogram M s a hs pins k =
      Nat.card {X // pinned M pins X ∧ totalFlips X = k.val} := by
  rw [← Nat.card_congr (flipRanks M s a hs pins k.val).decode,Nat.card_fin]
  rfl

abbrev Bin (n T : ℕ) := Fin (n*(T-2)+1)

def grouped : (Σ k : Bin n T, {X // pinned M pins X ∧ totalFlips X = k.val}) ≃
    {X // pinned M pins X} where
  toFun x := ⟨x.2.val,x.2.property.1⟩
  invFun x := ⟨⟨totalFlips x.val,Nat.lt_succ_of_le (total_bound _)⟩,x.val,x.property,rfl⟩
  left_inv := by
    rintro ⟨⟨k,h⟩,X,hx,e⟩
    change totalFlips X = k at e
    subst k
    rfl
  right_inv _ := rfl

theorem histogram_sum :
    ∑ k, histogram M s a hs pins k = Nat.card {X // pinned M pins X} := by
  rw [← Nat.card_congr (grouped M pins),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun k _ => bin_count M s a hs pins k)


/-- Per-row automata with arbitrary initial states ignore the old state. -/
def independent (start : Q) (δ : Q → Bool → Q) (ok : Q → Prop) : Machine Q :=
  ⟨fun _ => start,δ,ok⟩

theorem independent_iff (start : Fin n → Q) (δ : Fin n → Q → Bool → Q)
    (ok : Fin n → Q → Prop) (q : Q) (X : Panel n T) :
    accepts (fun _ => True) (fun i => independent (start i) (δ i) (ok i)) q X ↔
      ∀ i, ok i (run (δ i) (start i) (X i)) := by
  induction n generalizing q with
  | zero => simp [accepts]
  | succ n ih =>
    rw [accepts,Fin.forall_fin_succ]
    exact and_congr_right fun _ =>
      ih (tail start) (tail δ) (tail ok) (run (δ 0) (start 0) (X 0)) (tail X)

open MinimumBox

def digits := (greedy M).map fun k => 1 + cost M k

theorem selected (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j) :
    Sufficient M (greedy M).get (fun i => cost M ((greedy M).get i)) := by
  apply sufficient_of_span M _ _ (fun i => cell ((greedy M).get i)) _ total
  · intro i w; rfl
  · exact fun i => target M h _
  · have e : Set.range (fun i => cell ((greedy M).get i)) =
        cell '' {k | k ∈ greedy M} := by
      ext x
      simp only [Set.mem_range,Set.mem_image,Set.mem_ofPred_eq,List.mem_iff_get]
      constructor
      · exact fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
    rw [e,Set.image_image]
    exact (theorem_one M ht h).1

def automatonRanks (ht : 2 ≤ T) (h : Local M) (total : ∑ i, M.r i = ∑ j, M.c j)
    (start : Fin n → Q) (δ : Fin n → Q → Bool → Q) (ok : Fin n → Q → Prop) (q : Q) :
    Ranked (fun X => pinned M pins X ∧ ∀ i, ok i (run (δ i) (start i) (X i))) :=
  transport (Equiv.refl _) (fun X => and_congr_right fun _ => independent_iff start δ ok q X)
    (restricted M _ _ (selected M ht h total) pins
      (fun i => independent (start i) (δ i) (ok i)) q (fun _ => True))

open RowTableCost

abbrev Slot (Q : Type) :=
  (((Fin (n*T+1) × Fin (T+1)) × Fin 3) × Box (digits M)) × Q

def slotIndex (Q : Type) [Fintype Q] :
    Slot M Q ≃ Fin (layers n T * Gstar M * Fintype.card Q) :=
  ((address n T (digits M)).prodCongr (Fintype.equivFin Q)).trans finProdFinEquiv

theorem slot_count (Q : Type) [Fintype Q] :
    Nat.card (Slot M Q) = layers n T * Gstar M * Fintype.card Q := by
  rw [Nat.card_congr (slotIndex M Q),Nat.card_fin]

theorem histogram_slots :
    Nat.card (Bin n T × Slot M (Counter (n*(T-2)))) =
      (n*(T-2)+1) * (layers n T * Gstar M * (9*(n*(T-2)+1))) := by
  rw [Nat.card_prod,slot_count,counter_card,Nat.card_fin]

theorem slot_width (Q : Type) [Fintype Q] (ht : 2 ≤ T) (h : Local M)
    (i : Slot M Q) :
    (slotIndex M Q i).val.size ≤ width n T + Fintype.card Q := by
  have hg : Gstar M ≤ (n+1)^(digits M).length := by
    apply (capacity (digits M) n _).2
    intro r hr
    obtain ⟨⟨j,b,c⟩,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hl,hr,hs⟩ := h j
    have hc : M.c (left j) ≤ n := by omega
    have hd : M.c (right j) ≤ n := by omega
    cases b <;> cases c <;> simp [cost] <;> omega
  have hd : (digits M).length ≤ 4*T := by
    rw [digits,List.length_map,(theorem_one M ht h).2.1]; omega
  have ha := address_width (le_refl (layers n T * Gstar M)) hg hd
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (slotIndex M Q i).isLt.trans_le (Nat.mul_le_mul
    (Nat.size_le.mp ha).le Nat.lt_two_pow_self.le)


namespace Explicit
variable {k : ℕ}

/-- Four words at each row/state address. The last row stores the final test. -/
structure Entry (k : ℕ) where
  start : Fin k
  zero : Fin k
  one : Fin k
  ok : Bool

abbrev Table (n k : ℕ) := Fin ((n+1)*k) → Entry k

def addr (i : Fin (n+1)) (q : Fin k) := finProdFinEquiv (i,q)

theorem addr_val (i : Fin (n+1)) (q : Fin k) :
    (addr i q).val = q.val + k*i.val := rfl

def pack (e : Q ≃ Fin k) (m : Fin n → Machine Q) (final : Q → Prop) : Table n k :=
  fun j =>
    let (i,q) := finProdFinEquiv.symm j
    if h : i.val < n then
      let r := m ⟨i.val,h⟩
      ⟨e (r.reset (e.symm q)),e (r.delta (e.symm q) false),
        e (r.delta (e.symm q) true),decide (r.accept (e.symm q))⟩
    else ⟨q,q,q,decide (final (e.symm q))⟩

def machine (A : Table n k) (i : Fin n) : Machine (Fin k) where
  reset q := (A (addr i.castSucc q)).start
  delta q b := if b then (A (addr i.castSucc q)).one else (A (addr i.castSucc q)).zero
  accept q := (A (addr i.castSucc q)).ok = true

def terminal (A : Table n k) (q : Fin k) := (A (addr (Fin.last n) q)).ok = true

variable (e : Q ≃ Fin k) (m : Fin n → Machine Q) (final : Q → Prop)

theorem lookup (i : Fin n) (q : Q) :
    pack e m final (addr i.castSucc (e q)) =
    ⟨e ((m i).reset q),e ((m i).delta q false),e ((m i).delta q true),
      decide ((m i).accept q)⟩ := by
  simp [pack,addr,i.isLt]

theorem last_lookup (q : Q) : terminal (pack e m final) (e q) ↔ final q := by
  simp [terminal,pack,addr]

theorem run_map (δ : Q → Bool → Q) (δ' : Fin k → Bool → Fin k)
    (h : ∀ q b, δ' (e q) b = e (δ q b)) (q : Q) (w : Word T) :
    run δ' (e q) w = e (run δ q w) := by
  induction T generalizing q with
  | zero => rfl
  | succ t ih => rw [run,run,h,ih]

theorem accepts_map (m' : Fin n → Machine (Fin k)) (final' : Fin k → Prop)
    (h₀ : ∀ i q, (m' i).reset (e q) = e ((m i).reset q))
    (hδ : ∀ i q b, (m' i).delta (e q) b = e ((m i).delta q b))
    (ha : ∀ i q, (m' i).accept (e q) ↔ (m i).accept q)
    (hf : ∀ q, final' (e q) ↔ final q) (q : Q) (X : Panel n T) :
    accepts final' m' (e q) X ↔ accepts final m q X := by
  induction n generalizing q with
  | zero => exact hf q
  | succ n ih =>
    simp only [accepts,h₀,run_map e _ _ (hδ 0),ha]
    exact and_congr_right fun _ =>
      ih (tail m) (tail m') (fun i => h₀ i.succ) (fun i => hδ i.succ)
        (fun i => ha i.succ) _ (tail X)

theorem pack_correct (q : Q) (X : Panel n T) :
    accepts (terminal (pack e m final)) (machine (pack e m final)) (e q) X ↔
      accepts final m q X := by
  apply accepts_map e m final _ _ _ _ _ (last_lookup e m final)
  · intro i z; simp [machine,lookup]
  · intro i z b; cases b <;> simp [machine,lookup]
  · intro i z; simp [machine,lookup]

def tableRanks (q : Q) :
    Ranked (fun X => pinned M pins X ∧ accepts final m q X) :=
  transport (Equiv.refl _) (fun X => and_congr_right fun _ => pack_correct e m final q X)
    (restricted M s a hs pins (machine (pack e m final)) (e q) (terminal (pack e m final)))

end Explicit


namespace Explicit
variable {k : ℕ}

/-- One row of the shared branch table. At the last column the flags
implement the row acceptance test, including rejection of either child. -/
structure Branches (k : ℕ) where
  zero : Fin k
  one : Fin k
  keepZero : Bool
  keepOne : Bool

def child (r : Branches k) (b : Bool) := if b then r.one else r.zero
def keep (r : Branches k) (b : Bool) := if b then r.keepOne else r.keepZero

/-- Trace each record fetch with its address, in execution order. -/
abbrev Trace (n k : ℕ) (α : Type) := List (Fin ((n+1)*k)) × α

def fetch (A : Table n k) (i : Fin n) (q : Fin k) : Trace n k (Entry k) :=
  let j := addr i.castSucc q
  ([j],A j)

def bindRead {β : Type} (x : Trace n k α) (f : α → Trace n k β) : Trace n k β :=
  let y := f x.2
  (x.1 ++ y.1,y.2)

def prepare (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) :
    Trace n k (Branches k) :=
  bindRead (fetch A i q) fun a =>
  bindRead (fetch A i (if j.val = 0 then a.start else q)) fun r =>
  bindRead (fetch A i r.zero) fun u =>
  bindRead (fetch A i r.one) fun v =>
  ([],⟨r.zero,r.one,decide (j.val+1 < T) || u.ok,decide (j.val+1 < T) || v.ok⟩)

theorem prepare_reads (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) :
    (prepare A i j q).1.length = 4 := rfl

def enter (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) :=
  if j.val = 0 then (machine A i).reset q else q

theorem prepare_child (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) (b : Bool) :
    child (prepare A i j q).2 b = (machine A i).delta (enter A i j q) b := by
  cases b <;> rfl

theorem prepare_keep (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) (b : Bool) :
    keep (prepare A i j q).2 b = true ↔
    j.val+1 < T ∨ (machine A i).accept (child (prepare A i j q).2 b) := by
  cases b <;> simp [keep,child,prepare,bindRead,fetch,machine]

def index (n T k : ℕ) : (Fin n × Fin T) × Fin k ≃ Fin (n*T*k) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem index_val (i : Fin n) (j : Fin T) (q : Fin k) :
    (index n T k ((i,j),q)).val = q.val + k*(j.val + T*i.val) := rfl

def atIndex (A : Table n k) (p : Fin (n*T*k)) : Trace n k (Branches k) :=
  let z := (index n T k).symm p
  prepare A z.1.1 z.1.2 z.2

def cache (T : ℕ) (A : Table n k) : Vector (Branches k) (n*T*k) :=
  Vector.ofFn fun p => (atIndex (T := T) A p).2

def read (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) :=
  (cache T A).get (index n T k ((i,j),q))

theorem read_eq (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) :
    read A i j q = (prepare A i j q).2 := by
  simp [read,cache,atIndex,Vector.get]
  change (prepare A ((index n T k).symm (index n T k ((i,j),q))).1.1
    ((index n T k).symm (index n T k ((i,j),q))).1.2
    ((index n T k).symm (index n T k ((i,j),q))).2).2 = _
  rw [Equiv.symm_apply_apply]

theorem cache_reads (T : ℕ) (A : Table n k) :
    ∑ p : Fin (n*T*k), (atIndex (T := T) A p).1.length = n*T*k*4 := by
  simp [atIndex,prepare_reads]

end Explicit


namespace Explicit
variable {k : ℕ}

/-- A row walk fetches both branches together, once per bit. -/
def walk (A : Table n k) (i : Fin n) :
    ∀ {t}, (Fin t → Fin T) → Fin k → Word t → Fin k × Bool × ℕ
  | 0, _, q, _ => (q,true,0)
  | _+1, cols, q, w =>
    let r := read A i (cols 0) q
    let y := walk A i (tail cols) (child r (w 0)) (tail w)
    (y.1,keep r (w 0) && y.2.1,1+y.2.2)

theorem walk_spec (A : Table n k) (i : Fin n) (cols : Fin (t+1) → Fin T)
    (hc : ∀ j, (cols j).val + (t+1) = T + j.val) (q : Fin k) (w : Word (t+1)) :
    walk A i cols q w =
      let z := run (machine A i).delta (enter A i (cols 0) q) w
      (z,decide ((machine A i).accept z),t+1) := by
  induction t generalizing q with
  | zero =>
    have he : ¬ (cols 0).val+1 < T := by have := hc 0; simp at this; omega
    have h : keep (prepare A i (cols 0) q).2 (w 0) =
        decide ((machine A i).accept (child (prepare A i (cols 0) q).2 (w 0))) := by
      apply Bool.eq_iff_iff.mpr
      rw [prepare_keep,decide_eq_true_eq,or_iff_right he]
    simp only [walk,read_eq,h,prepare_child,run,Bool.and_true,Nat.add_zero,Nat.zero_add]
    rfl
  | succ t ih =>
    have he : (cols 0).val+1 < T := by have := hc 0; simp at this; omega
    have hn : (tail cols 0).val ≠ 0 := by
      have := hc (Fin.succ 0)
      simp only [Fin.val_succ,Fin.val_zero] at this
      unfold tail
      have hz := hc 0
      simp only [Fin.val_zero] at hz
      omega
    have ht (j : Fin (t+1)) : (tail cols j).val + (t+1) = T + j.val := by
      have := hc j.succ
      simp only [Fin.val_succ] at this
      unfold tail
      omega
    have h := (prepare_keep A i (cols 0) q (w 0)).mpr (Or.inl he)
    have eq (v : Fin k) : enter A i (tail cols 0) v = v := ite_eq_right hn
    rw [walk]
    simp only [read_eq,h,prepare_child,ih _ ht,eq,Bool.true_and]
    simp only [run, Nat.add_comm 1 (t+1)]
    rfl

theorem walk_row (A : Table n k) (i : Fin n) (ht : 0 < T) (q : Fin k) (w : Word T) :
    walk A i id q w =
      let z := run (machine A i).delta ((machine A i).reset q) w
      (z,decide ((machine A i).accept z),T) := by
  cases T with
  | zero => omega
  | succ t =>
    exact walk_spec A i id (by intro j; simp [Nat.add_comm]) q w

end Explicit


namespace Explicit
variable {k : ℕ}

/-- Check all rows, retaining the carry even on rejected paths.
The last lookup reads the terminal flag. -/
def checkRows (A : Table n k) : ∀ {r}, (Fin r → Fin n) → Fin k → Panel r T → Bool × ℕ
  | 0, _, q, _ => ((A (addr (Fin.last n) q)).ok,1)
  | _+1, rows, q, X =>
    let w := walk A (rows 0) id q (X 0)
    let y := checkRows A (tail rows) w.1 (tail X)
    (w.2.1 && y.1,w.2.2+y.2)

theorem check_spec (A : Table n k) (ht : 0 < T) {r : ℕ} (rows : Fin r → Fin n)
    (q : Fin k) (X : Panel r T) :
    ((checkRows A rows q X).1 = true ↔
      accepts (terminal A) (fun i => machine A (rows i)) q X) ∧
    (checkRows A rows q X).2 = r*T+1 := by
  induction r generalizing q with
  | zero => simp [checkRows,accepts,terminal]
  | succ r ih =>
    let v := run (machine A (rows 0)).delta ((machine A (rows 0)).reset q) (X 0)
    obtain ⟨h₁,h₂⟩ := ih (tail rows) v (tail X)
    rw [checkRows,walk_row A _ ht,accepts]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · exact and_congr_right (fun _ => h₁)
    · change T + (checkRows A (tail rows) v (tail X)).2 = _
      rw [h₂,Nat.succ_mul]; omega

theorem check_packed (e : Q ≃ Fin k) (m : Fin n → Machine Q) (final : Q → Prop)
    (q : Q) (X : Panel n T) (ht : 0 < T) :
    ((checkRows (pack e m final) id (e q) X).1 = true ↔ accepts final m q X) ∧
    (checkRows (pack e m final) id (e q) X).2 = n*T+1 := by
  obtain ⟨ha,hc⟩ := check_spec (pack e m final) ht id (e q) X
  exact ⟨ha.trans (pack_correct e m final q X),hc⟩

/-- Bind the accepted panels to the concrete lookup predicate. -/
def cachedRanks (A : Table n k) (q : Fin k) (ht : 0 < T) :
    Ranked (fun X => pinned M pins X ∧ (checkRows A id q X).1 = true) :=
  transport (Equiv.refl _) (fun X => and_congr_right fun _ =>
    (check_spec A ht id q X).1.symm) (restricted M s a hs pins (machine A) q (terminal A))

def wordWidth (n T k : ℕ) := width n T + k + (n+1)*k + n*T*k + 1

theorem input_width (T : ℕ) (i : Fin ((n+1)*k)) :
    i.val.size ≤ wordWidth n T k := by
  apply Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  unfold wordWidth
  omega

theorem cache_width (i : Fin (n*T*k)) :
    i.val.size ≤ wordWidth n T k := by
  apply Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  unfold wordWidth
  omega

/-- Per record, two multiply-adds for addressing and four word transfers. -/
def recordCost (w : ℕ) := 2*(w*w+w) + 4*transfer w

/-- Charge the four traced reads, the output write and the comparisons
and selections for the reset and end-of-row flags. -/
def preCost (T : ℕ) (A : Table n k) :=
  let w := wordWidth n T k
  ∑ p : Fin (n*T*k), (((atIndex (T := T) A p).1.length + 1)*recordCost w + 8*w)

theorem pre_cost_eq (T : ℕ) (A : Table n k) :
    preCost T A = n*T*k*(5*recordCost (wordWidth n T k) + 8*wordWidth n T k) := by
  simp [preCost,atIndex,prepare_reads]

def checkCost (A : Table n k) (q : Fin k) (X : Panel n T) :=
  (checkRows A id q X).2 * (recordCost (wordWidth n T k) + 4*wordWidth n T k)

theorem check_cost_eq (A : Table n k) (q : Fin k) (X : Panel n T) (ht : 0 < T) :
    checkCost A q X = (n*T+1)*(recordCost (wordWidth n T k) + 4*wordWidth n T k) := by
  rw [checkCost,(check_spec A ht id q X).2]

end Explicit


namespace Explicit
variable {k : ℕ}

abbrev Result (k : ℕ) := Bool ⊕ Branches k

/-- Position nT is the terminal slot. Earlier positions take a single
shared record, independently of the residual digits and partial score. -/
def visit (A : Table n k) (p : Fin (n*T+1)) (q : Fin k) : Result k :=
  if h : p.val < n*T then
    .inr ((cache T A).get (finProdFinEquiv (⟨p.val,h⟩,q)))
  else .inl (A (addr (Fin.last n) q)).ok

theorem visit_cell (A : Table n k) (i : Fin n) (j : Fin T) (q : Fin k) :
    visit (T := T) A (finProdFinEquiv (i,j)).castSucc q =
      .inr (prepare A i j q).2 := by
  rw [visit,Fin.val_castSucc,dite_eq_left (finProdFinEquiv (i,j)).isLt,← read_eq]
  rfl

theorem visit_end (A : Table n k) (q : Fin k) :
    visit (T := T) A (Fin.last (n*T)) q = .inl (A (addr (Fin.last n) q)).ok := by
  simp [visit]

def capacityQ (M : Margins n T) (k : ℕ) := layers n T * Gstar M * k

def layout (M : Margins n T) (k : ℕ) : Slot M (Fin k) ≃ Fin (capacityQ M k) :=
  ((address n T (digits M)).prodCongr (Equiv.refl _)).trans finProdFinEquiv

def visitAt (A : Table n k) (x : Fin (capacityQ M k)) : Result k :=
  let z := (layout M k).symm x
  visit (T := T) A z.1.1.1.1 z.2

theorem visit_layout (A : Table n k) (z : Slot M (Fin k)) :
    visitAt M A (layout M k z) = visit (T := T) A z.1.1.1.1 z.2 := by
  simp [visitAt]

/-- One record read, one terminal test and two state-digit updates.
The ordinary residual updates are outside this additional charge. -/
def extra (w : ℕ) (r : Result k) :=
  recordCost w + w + match r with
    | .inl _ => 0
    | .inr _ => 2*(w*w+2*w)

def extraMax (w : ℕ) := recordCost w + w + 2*(w*w+2*w)

def extraBuild (A : Table n k) :=
  preCost T A + ∑ x, extra (wordWidth n T k) (visitAt M A x)

theorem extra_bound (A : Table n k) :
    extraBuild M A ≤
      (n*T*k*(5*recordCost (wordWidth n T k) + 8*wordWidth n T k) +
       layers n T * k * extraMax (wordWidth n T k)) * Gstar M := by
  have hg : 1 ≤ Gstar M := by
    unfold Gstar boxProd
    generalize greedy M = l
    induction l with
    | nil => exact le_rfl
    | cons b l ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (by omega) ih
  rw [extraBuild,pre_cost_eq,add_mul]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ hg)
  calc
    _ ≤ ∑ _x : Fin (capacityQ M k), extraMax (wordWidth n T k) := by
      apply Finset.sum_le_sum
      intro x _
      unfold extra extraMax
      cases visitAt M A x <;> simp
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,capacityQ]
      ring

end Explicit


namespace Explicit
variable {k : ℕ}

theorem layout_width (ht : 2 ≤ T) (h : Local M) (x : Fin (capacityQ M k)) :
    x.val.size ≤ wordWidth n T k := by
  have a : ∀ j : Fin (layers n T * Gstar M * Fintype.card (Fin k)),
      j.val.size ≤ width n T + Fintype.card (Fin k) := by
    intro j
    obtain ⟨z,rfl⟩ := (slotIndex M (Fin k)).surjective j
    exact slot_width M _ ht h z
  rw [Fintype.card_fin] at a
  exact (a x).trans (by unfold wordWidth; omega)

/-- Storage for the input and shared cache, in bits, with four padded
words per record. These two tables have no residual-vector dimension. -/
def tableBits (n T k : ℕ) :=
  ((n+1)*k + n*T*k) * (4*wordWidth n T k)

theorem table_storage (T : ℕ) (A : Table n k) :
    (Fintype.card (Fin ((n+1)*k)) + (cache T A).toArray.size) *
      (4*wordWidth n T k) = tableBits n T k := by
  simp [tableBits]

/-- Any sequence of nT bit positions visits exactly nT shared records.
This accounts only for automaton operations, separately from rank arithmetic. -/
def pathExtra (A : Table n k) (path : Fin (n*T) → Fin (capacityQ M k)) :=
  ∑ i, extra (wordWidth n T k) (visitAt M A (path i))

theorem path_bound (A : Table n k) (path : Fin (n*T) → Fin (capacityQ M k)) :
    pathExtra M A path ≤ n*T*extraMax (wordWidth n T k) := by
  calc
    _ ≤ ∑ _i : Fin (n*T), extraMax (wordWidth n T k) := by
      apply Finset.sum_le_sum
      intro i _
      unfold extra extraMax
      cases visitAt M A (path i) <;> simp
    _ = _ := by simp

end Explicit

end
end TemporalFiber.RowExtensions

namespace TemporalFiber.RowExtensions.ProductRun
noncomputable section
open MinimumBox RowTableCost Costs
open scoped Classical
variable {n T k : ℕ} (M : Margins n T) (p : Pins n T) (A : Explicit.Table n k)

abbrev State (k : ℕ) := DenseRun.State M × Fin k
abbrev Addr (k : ℕ) := Fin (Explicit.capacityQ M k)

def addr (k : ℕ) : State M k ≃ Addr M k :=
  ((DenseRun.addr M).prodCongr (Equiv.refl _)).trans finProdFinEquiv

def slotOf (s : State M k) : Slot M (Fin k) :=
  (((s.1.1.1,DenseRun.tag s.1.1.2),DenseRun.residualBox M (greedy M) s.1.2),s.2)

theorem visit (s : State M k) :
    Explicit.visitAt M A (addr M k s) = Explicit.visit (T := T) A s.1.1.1.1 s.2 :=
  Explicit.visit_layout M A (slotOf M s)

def child (s : State M k) (b : Bool) : Option (State M k) :=
  match Explicit.visitAt M A (addr M k s) with
  | .inl _ => none
  | .inr r =>
    if Explicit.keep r b then
      (DenseRun.child M p s.1 b).map fun u => (u,Explicit.child r b)
    else none

theorem step_cell (s : State M k) (i : Fin n) (j : Fin T)
    (he : s.1.1.1.1 = (finProdFinEquiv (i,j)).castSucc) (b : Bool) :
    child M p A s b =
      if Explicit.keep (Explicit.prepare A i j s.2).2 b then
        (DenseRun.child M p s.1 b).map fun u =>
          (u,(Explicit.machine A i).delta (Explicit.enter A i j s.2) b)
      else none := by
  rw [child,visit,he,Explicit.visit_cell,← Explicit.prepare_child]

theorem advances {s t : State M k} {b : Bool} (he : child M p A s b = some t) :
    DenseRun.pos M t.1 = DenseRun.pos M s.1 + 1 ∧ addr M k s < addr M k t := by
  unfold child at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨eq,lt⟩ := DenseRun.advances M p hu
      exact ⟨eq,DenseRun.earlier lt _ _⟩
    · contradiction

def sweep (k : ℕ) := (List.finRange (Explicit.capacityQ M k)).reverse

theorem once :
    (sweep M k).Nodup ∧ ∀ s : State M k, addr M k s ∈ sweep M k :=
  ⟨by simp [sweep,List.nodup_finRange],fun _ => List.mem_reverse.mpr (List.mem_finRange _)⟩

def charge (x : Addr M k) :=
  let w := Explicit.wordWidth n T k
  let i := (addr M k).symm x
  slot (greedy M).length w (DenseRun.arity M (DenseRun.addr M i.1)) +
    Explicit.extra w (Explicit.visitAt M A x)

def cost := Explicit.preCost T A + ((sweep M k).map (charge M A)).sum +
  (transfer (Explicit.wordWidth n T k) + Explicit.wordWidth n T k)

def overhead (n T k : ℕ) :=
  let w := Explicit.wordWidth n T k
  n*T*k*(5*Explicit.recordCost w + 8*w) + layers n T*k*Explicit.extraMax w +
    layers n T*k*slot (4*T) w 2 + (transfer w + w)

theorem cost_bound (hl : Local M) : cost M A ≤ overhead n T k * Gstar M := by
  let w := Explicit.wordWidth n T k
  let steps (x : Addr M k) := DenseRun.arity M (DenseRun.addr M ((addr M k).symm x).1)
  have hd := (DenseRun.shape M hl).2.2
  have hg := (DenseRun.shape M hl).1
  have hs (x) : slot (greedy M).length w (steps x) ≤ slot (4*T) w 2 := by
    have hi : indexCost (greedy M).length w ≤ indexCost (4*T) w :=
      Nat.mul_le_mul_right _ (by omega)
    have hc : candidate (greedy M).length w ≤ candidate (4*T) w :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hi) le_rfl
    have hk : steps x ≤ 2 := by unfold steps DenseRun.arity; split <;> decide
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi
      (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul hk hc)) le_rfl) le_rfl
  have he : (∑ x, slot (greedy M).length w (steps x)) ≤
      layers n T*k*slot (4*T) w 2 * Gstar M := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hs x)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Explicit.capacityQ]
    ring
  rw [cost,sweep,List.map_reverse,List.sum_reverse,← List.ofFn_eq_map,List.sum_ofFn]
  simp only [charge,Finset.sum_add_distrib]
  rw [Nat.add_comm (∑ x, slot (greedy M).length _ (DenseRun.arity M ((DenseRun.addr M) ((addr M k).symm x).1))),← Nat.add_assoc (Explicit.preCost T A)]
  unfold overhead
  rw [Nat.add_mul,Nat.add_mul]
  have ha := Explicit.extra_bound M A
  unfold Explicit.extraBuild at ha
  exact Nat.add_le_add (Nat.add_le_add ha he) (Nat.le_mul_of_pos_right _ hg)

-- Specialize the DenseRun reverse sweep and rank recursion to the product
-- layout. The cache is needed during construction only.
open DenseRun (Entry)

def pointer (s : Option (State M k)) :=
  match s with
  | none => Explicit.capacityQ M k
  | some x => (addr M k x).val

def pos (s : State M k) := DenseRun.pos M s.1
abbrev Table (k : ℕ) := Addr M k → Entry

def accept (s : State M k) := DenseRun.accept M s.1 &&
  match Explicit.visitAt M A (addr M k s) with
  | .inl ok => ok
  | .inr _ => false

def next (s : Option (State M k)) (b : Bool) := s.bind (fun x => child M p A x b)

def paths (d : ℕ) := RowTableCost.count (next M p A) (fun s => s.any (accept M A)) d

theorem rejected (d : ℕ) : paths M p A d none = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change paths M p A d none + paths M p A d none = 0
    rw [ih]

def value (s : State M k) := paths M p A (n*T-pos M s) (some s)

def fetch (t : Table M k) : Option (State M k) → ℕ
  | none => 0
  | some s => (t (addr M k s)).total

def fill (t : Table M k) (s : State M k) : Entry :=
  if pos M s = n*T then
    ⟨pointer M (k := k) none,pointer M (k := k) none,0,if accept M A s then 1 else 0⟩
  else
    let l := child M p A s false
    let r := child M p A s true
    let a := fetch M t l
    ⟨pointer M l,pointer M r,a,a + fetch M t r⟩

def write (t : Table M k) (i : Addr M k) :=
  Function.update t i (fill M p A t ((addr M k).symm i))

def empty (k : ℕ) : Table M k := fun _ => ⟨0,0,0,0⟩
def table := (sweep M k).foldl (write M p A) (empty M k)

def Correct (t : Table M k) (s : State M k) :=
  let e := t (addr M k s)
  e.total = value M p A s ∧
    (pos M s < n*T →
      e.zero = pointer M (child M p A s false) ∧
      e.one = pointer M (child M p A s true) ∧
      e.leftCount = paths M p A (n*T-pos M s-1) (child M p A s false))

theorem fill_ok (t : Table M k) (s : State M k)
    (ht : ∀ u, addr M k s < addr M k u → Correct M p A t u) :
    Correct M p A (write M p A t (addr M k s)) s := by
  have rd (b : Bool) : fetch M t (child M p A s b) =
      paths M p A (n*T-pos M s-1) (child M p A s b) := by
    cases e : child M p A s b with
    | none => exact (rejected M p A _).symm
    | some u =>
      obtain ⟨hu,lt⟩ := advances M p A e
      change pos M u = pos M s + 1 at hu
      rw [fetch,(ht u lt).1,value,hu,Nat.sub_add_eq]
  simp only [Correct,write,Function.update_self,Equiv.symm_apply_apply]
  by_cases h : pos M s = n*T
  · simp [fill,h,value,paths,RowTableCost.count]
  · have hs : pos M s ≤ n*T := Nat.le_of_lt_succ s.1.1.1.1.isLt
    simp only [fill,ite_eq_right h,rd]
    refine ⟨?_,by simp⟩
    unfold value
    conv_rhs => rw [show n*T-pos M s = n*T-pos M s-1+1 by omega]
    rfl

theorem sweep_ok (xs : List (Addr M k)) (ho : xs.Pairwise (· < ·))
    (hc : ∀ i ∈ xs, ∀ j, i < j → j ∈ xs) :
    ∀ s, addr M k s ∈ xs → Correct M p A (xs.reverse.foldl (write M p A) (empty M k)) s := by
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

theorem table_correct (s : State M k) : Correct M p A (table M p A) s :=
  sweep_ok M p A _ (List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))
    (fun _ _ j _ => List.mem_finRange j) s (List.mem_finRange _)

/-- Acceptance of a suffix, independently of the table layout. -/
def accepts : (d : ℕ) → Option (State M k) → Word d → Prop
  | 0, s, _ => s.any (accept M A) = true
  | d+1, s, w => accepts d (next M p A s (w 0)) (fun i => w i.succ)

theorem cons_accepts (d : ℕ) (s : Option (State M k)) (b : Bool) :
    (fun w : Word d => accepts M p A (d+1) s (Fin.cons b w)) =
    accepts M p A d (next M p A s b) := by
  funext w
  simp [accepts]

def ranked (d : ℕ) (s : Option (State M k)) := PrefixDecode.ranked (accepts M p A d s)

theorem ranked_count (d : ℕ) (s : Option (State M k)) :
    (ranked M p A d s).count = paths M p A d s := by
  induction d generalizing s with
  | zero =>
    unfold ranked
    rw [PrefixDecode.ranked]
    by_cases h : s.any (accept M A) = true
    · simp [RowDP.leaf,accepts,h,paths,RowTableCost.count]
    · simp [RowDP.leaf,RowDP.dead,accepts,h,paths,RowTableCost.count]
  | succ d ih =>
    unfold ranked
    rw [PrefixDecode.ranked]
    change (PrefixDecode.ranked (fun w : Word d => accepts M p A (d+1) s (Fin.cons false w))).count +
      (PrefixDecode.ranked (fun w : Word d => accepts M p A (d+1) s (Fin.cons true w))).count = _
    rw [cons_accepts,cons_accepts]
    exact congrArg₂ Nat.add (ih _) (ih _)

def query (d : ℕ) (s : Option (State M k)) :=
  PrefixDecode.counts (ranked M p A d s) List.ofFn

theorem query_child (d : ℕ) (s : Option (State M k)) (b : Bool) :
    PrefixDecode.child (query M p A (d+1) s) b = query M p A d (next M p A s b) := by
  unfold query ranked
  rw [PrefixDecode.ranked]
  refine (PrefixDecode.children (Q := accepts M p A (d+1) s)
    (Fin.consEquiv (fun _ : Fin (d+1) => Bool))
    (fun y => PrefixDecode.ranked (fun w : Word d => accepts M p A (d+1) s (Fin.cons y w)))
    List.ofFn List.ofFn (by intro y w; simp [List.ofFn_succ]) b).trans ?_
  exact congrArg (fun P : Word d → Prop => PrefixDecode.counts (PrefixDecode.ranked P) List.ofFn) (cons_accepts M p A d s b)

theorem query_left (d : ℕ) (s : Option (State M k)) :
    query M p A (d+1) s [false] = paths M p A d (next M p A s false) :=
  (congrFun (query_child M p A d s false) []).trans
    ((PrefixDecode.root _ _).trans (ranked_count M p A d _))

/-- Three word transfers per transition: both addresses and the left count.
The bit comparison, optional subtraction and output are separate. -/
def decodeBudget (n T k : ℕ) : DecodeCost.Budget :=
  let w := Explicit.wordWidth n T k
  ⟨w,w,2 * transfer w,0⟩

theorem step_cost (b : Bool) :
    (decodeBudget n T k).step b =
      6 * Explicit.wordWidth n T k + Explicit.wordWidth n T k + (if b then Explicit.wordWidth n T k else 0) + (Explicit.wordWidth n T k + 1) := by
  simp only [decodeBudget,DecodeCost.Budget.step,transfer]
  omega

def follow (t : Table M k) : ℕ → ℕ → ℕ → List Bool × DecodeCost.Usage
  | 0, _, _ => ([],⟨0,0,0⟩)
  | d+1, a, i =>
    if ha : a < Explicit.capacityQ M k then
      let e := t ⟨a,ha⟩
      let b := decide (e.leftCount ≤ i)
      let z := follow t d (if b then e.one else e.zero)
        (if b then i - e.leftCount else i)
      (b :: z.1,DecodeCost.charge (decodeBudget n T k) b z.2)
    else ([],⟨0,0,0⟩)

theorem follow_eq (d : ℕ) (s : Option (State M k)) (i : ℕ)
    (hd : ∀ u, s = some u → n*T - pos M u = d) (hi : i < paths M p A d s) :
    follow M (table M p A) d (pointer M s) i =
      (PrefixDecode.decode d (query M p A d s) i,
       PrefixDecode.usage (decodeBudget n T k) d (query M p A d s) i) := by
  induction d generalizing s i with
  | zero => rfl
  | succ d ih =>
    cases s with
    | none => rw [rejected] at hi; omega
    | some s =>
      have hs := hd s rfl
      have hpos : pos M s < n*T := by omega
      obtain ⟨e0,e1,el⟩ := (table_correct M p A s).2 hpos
      rw [hs,Nat.add_sub_cancel] at el
      have hn (b : Bool) : ∀ u, child M p A s b = some u → n*T - pos M u = d := by
        intro u e
        have hu : pos M u = pos M s + 1 := (advances M p A e).1
        rw [hu]; omega
      change i < paths M p A d (child M p A s false) + paths M p A d (child M p A s true) at hi
      rw [follow,PrefixDecode.decode,PrefixDecode.usage]
      simp only [pointer,query_left,query_child]
      simp only [next,Option.bind_some] at *
      by_cases h : i < paths M p A d (child M p A s false)
      · simpa [el,e0,h,Nat.not_le.mpr h] using
          congrArg (fun z : List Bool × DecodeCost.Usage =>
            (false :: z.1,DecodeCost.charge (decodeBudget n T k) false z.2))
            (ih _ i (hn false) h)
      · simpa [el,e1,h,Nat.le_of_not_lt h] using
          congrArg (fun z : List Bool × DecodeCost.Usage =>
            (true :: z.1,DecodeCost.charge (decodeBudget n T k) true z.2))
            (ih _ (i - paths M p A d (child M p A s false)) (hn true) (by omega))

variable (q : Fin k)

def root : State M k := (DenseRun.root M,q)

def size := (table M p A (addr M k (root M q))).total

theorem size_eq : size M p A q = paths M p A (n*T) (some (root M q)) :=
  (table_correct M p A (root M q)).1

def rankEquiv : Fin (size M p A q) ≃ {w // accepts M p A (n*T) (some (root M q)) w} :=
  (finCongr ((size_eq M p A q).trans (ranked_count M p A _ _).symm)).trans
    (ranked M p A _ _).decode

def unrank (i : Fin (size M p A q)) :=
  follow M (table M p A) (n*T) (pointer M (some (root M q))) i.val

theorem unrank_spec (i : Fin (size M p A q)) :
    (unrank M p A q i).1 = List.ofFn (rankEquiv M p A q i).val ∧
    DecodeCost.Fits (decodeBudget n T k) (n*T) (unrank M p A q i).2 := by
  have hi : i.val < paths M p A (n*T) (some (root M q)) := (size_eq M p A q) ▸ i.isLt
  have e := follow_eq M p A (n*T) (some (root M q)) i.val
    (by intro u hu; cases hu; rfl) hi
  rw [unrank,e]
  exact ⟨PrefixDecode.ranked_correct _ (finCongr
    ((size_eq M p A q).trans (ranked_count M p A _ _).symm) i),PrefixDecode.usage_fits _ _ _ _⟩

theorem zero_iff :
    size M p A q = 0 ↔ ¬ ∃ w, accepts M p A (n*T) (some (root M q)) w := by
  rw [size_eq,← ranked_count]
  exact RowDP.Ranked.empty _

theorem uniform (hn : 0 < size M p A q) (w : {w // accepts M p A (n*T) (some (root M q)) w}) :
    HasSum (PrefixDecode.mass (rankEquiv M p A q) w) (1 / (size M p A q : ℝ)) :=
  PrefixDecode.one_draw hn _ _

theorem draw_bound (i : Fin (size M p A q)) :
    (unrank M p A q i).2.branches = n*T ∧
    rankTime (size M p A q) + ((unrank M p A q i).2.time : ℝ) ≤
      (retryBound (n*T) : ℝ) + ↑(n*T*(decodeBudget n T k).step true) ∧
    (unrank M p A q i).2.peak ≤ (decodeBudget n T k).work := by
  obtain ⟨hb,ht,hw⟩ := (unrank_spec M p A q i).2
  have hn : size M p A q ≤ 2^(n*T) := by
    rw [size_eq]
    exact count_le _ _ _ _
  exact ⟨hb,add_le_add (rank_bound hn).1 (Nat.cast_le.mpr ht),hw⟩


theorem pointer_width (hl : Local M) (s : Option (State M k)) :
    (pointer M s).size ≤ Explicit.wordWidth n T k := by
  have ha := DenseRun.pointer_width M hl none
  change (layers n T * Gstar M).size ≤ width n T at ha
  have he : pointer M s ≤ layers n T * Gstar M * k := by
    cases s with
    | none => exact le_rfl
    | some x => exact (addr M k x).isLt.le
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt he
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show width n T + k ≤ Explicit.wordWidth n T k by unfold Explicit.wordWidth; omega))
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.size_le.mp ha).le Nat.lt_two_pow_self
    (Nat.two_pow_pos _)

def build :=
  let w := Explicit.wordWidth n T k
  let st := (sweep M k).foldl (DenseRun.metered (write M p A) (charge M A))
    (empty M k,Explicit.preCost T A)
  (st.1, st.2 + (transfer w + w))

theorem build_eq : build M p A = (table M p A,cost M A) := by
  simp only [build,DenseRun.metered_eq,table,cost]

theorem build_spec (hl : Local M) :
    (∀ s, Correct M p A (build M p A).1 s) ∧
      (build M p A).2 ≤ overhead n T k * Gstar M := by
  rw [build_eq]
  exact ⟨table_correct M p A,cost_bound M A hl⟩

theorem storage_bound (hl : Local M) :
    Explicit.tableBits n T k + (sweep M k).length * (4 * Explicit.wordWidth n T k) ≤
      (Explicit.tableBits n T k + layers n T * k * (4 * Explicit.wordWidth n T k)) *
        Gstar M := by
  rw [Nat.add_mul (Explicit.tableBits n T k)]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (DenseRun.shape M hl).1)
  simp only [sweep,List.length_reverse,List.length_finRange,Explicit.capacityQ]
  exact le_of_eq (by ring)


def reads (s : Option (State M k)) (bits : List Bool) :=
  (bits.foldl (next M p A) s).any (accept M A) = true

theorem reads_none (bits : List Bool) : ¬ reads M p A none bits := by
  induction bits with
  | nil => exact Bool.false_ne_true
  | cons b bs ih => exact ih

theorem accepts_iff (d : ℕ) (s : Option (State M k)) (w : Word d) :
    accepts M p A d s w ↔ reads M p A s (List.ofFn w) := by
  induction d generalizing s with
  | zero => simp [accepts,reads]
  | succ d ih =>
    rw [accepts,List.ofFn_succ]
    exact ih _ _

/-- Follow the cached automaton alone on a consecutive interval. -/
def test (T : ℕ) (A : Explicit.Table n k) : ℕ → Fin k → List Bool → Prop
  | _, q, [] => (A (Explicit.addr (Fin.last n) q)).ok = true
  | a, q, b::bs =>
    if ha : a < n*T then
      let i := finProdFinEquiv.symm (⟨a,ha⟩ : Fin (n*T))
      let r := Explicit.read A i.1 i.2 q
      Explicit.keep r b = true ∧ test T A (a+1) (Explicit.child r b) bs
    else False

theorem factor_reads (bits : List Bool) (s : DenseRun.State M) (q : Fin k)
    (hl : DenseRun.pos M s + bits.length = n*T) :
    reads M p A (some (s,q)) bits ↔
      DenseRun.reads M p (some s) bits ∧ test T A (DenseRun.pos M s) q bits := by
  induction bits generalizing s q with
  | nil =>
    have e : s.1.1.1 = Fin.last (n*T) := Fin.ext (by simpa [DenseRun.pos] using hl)
    simp [reads,DenseRun.reads,accept,visit,e,Explicit.visit_end,test]
  | cons b bits ih =>
    have lt : DenseRun.pos M s < n*T := by rw [List.length_cons] at hl; omega
    obtain ⟨⟨i,j⟩,eq⟩ := finProdFinEquiv.surjective (⟨DenseRun.pos M s,lt⟩ : Fin (n*T))
    have he : s.1.1.1 = (finProdFinEquiv (i,j)).castSucc :=
      Fin.ext (congrArg (fun k : Fin (n*T) => k.val) eq.symm)
    change reads M p A (child M p A (s,q) b) bits ↔
      DenseRun.reads M p (DenseRun.child M p s b) bits ∧ _
    rw [child,visit,he,Explicit.visit_cell,test,dite_eq_left lt]
    dsimp only
    rw [← eq,Equiv.symm_apply_apply,Explicit.read_eq]
    cases h : DenseRun.child M p s b with
    | none => simp [DenseRun.reads_none,reads_none]
    | some u =>
      have hu := (DenseRun.advances M p h).1
      have hn : DenseRun.pos M u + bits.length = n*T := by
        rw [List.length_cons] at hl; omega
      split
      · next ok => simp only [Option.map_some,ih _ _ hn,hu,ok,true_and]
      · next bad => simp [reads_none,bad]

theorem test_row (i : Fin n) {t : ℕ} (cols : Fin t → Fin T) (j : ℕ)
    (hj : j+t=T) (hc : ∀ u, (cols u).val = j+u.val)
    (q : Fin k) (w : Word t) (rest : List Bool) :
    test T A (i.val*T+j) q (List.ofFn w ++ rest) ↔
      (Explicit.walk A i cols q w).2.1 = true ∧
      test T A ((i.val+1)*T) (Explicit.walk A i cols q w).1 rest := by
  induction t generalizing j q with
  | zero => simp [Explicit.walk,List.ofFn_zero,show j = T by omega,Nat.succ_mul]
  | succ t ih =>
    have e : (finProdFinEquiv (i,cols 0)).val = i.val*T+j := by
      change (cols 0).val + T*i.val = _
      rw [hc,Nat.mul_comm T]; simp [Nat.add_comm]
    have lt : i.val*T+j < n*T := e ▸ (finProdFinEquiv (i,cols 0)).isLt
    rw [List.ofFn_succ,List.cons_append,test,dite_eq_left lt]
    have eq : (⟨i.val*T+j,lt⟩ : Fin (n*T)) = finProdFinEquiv (i,cols 0) := Fin.ext e.symm
    simp only [eq,Equiv.symm_apply_apply,Explicit.walk,Bool.and_eq_true,and_assoc]
    rw [Nat.add_assoc]
    exact and_congr_right fun _ => ih (RowDP.tail cols) (j+1) (by omega)
      (by intro u; unfold RowDP.tail; rw [hc,Fin.val_succ]; omega) _ _

theorem test_rows {m : ℕ} (rs : Fin m → Fin n) (i : ℕ)
    (hr : ∀ u, (rs u).val = i+u.val) (q : Fin k) (X : Panel m T) :
    test T A (i*T) q (PrefixDecode.serial X) ↔ (Explicit.checkRows A rs q X).1 = true := by
  induction m generalizing i q with
  | zero => simp [test,PrefixDecode.serial,Explicit.checkRows]
  | succ m ih =>
    have e := test_row A (rs 0) (id : Fin T → Fin T) 0 (by simp) (by simp) q (X 0)
      (PrefixDecode.serial (RowDP.tail X))
    rw [hr,Fin.val_zero,Nat.add_zero,Nat.add_zero] at e
    rw [ih (RowDP.tail rs) (i+1) (by intro u; unfold RowDP.tail; rw [hr,Fin.val_succ]; omega)] at e
    unfold PrefixDecode.serial at *
    rw [List.ofFn_succ,List.flatten_cons,Explicit.checkRows]
    simpa only [Bool.and_eq_true,RowDP.tail] using e


variable (ht : 2 ≤ T) (hl : Local M) (tot : ∑ i, M.r i = ∑ j, M.c j)
include ht hl tot

theorem panel_iff (X : Panel n T) :
    RowDP.pinned M p X ∧ (Explicit.checkRows A id q X).1 = true ↔
      accepts M p A (n*T) (some (root M q)) (DenseRun.flatten n T X) := by
  rw [accepts_iff,← DenseRun.serial]
  have he := test_rows A (id : Fin n → Fin n) 0 (by simp) q X
  rw [Nat.zero_mul] at he
  have hs : DenseRun.pos M (DenseRun.root M) + (PrefixDecode.serial X).length = n*T := by
    rw [DenseRun.serial,List.length_ofFn]
    exact Nat.zero_add _
  rw [root,factor_reads M p A _ _ _ hs,DenseRun.root_reads M p ht hl tot]
  exact and_congr_right fun _ => he.symm

variable {Q : Type} (e : Q ≃ Fin k) (machines : Fin n → Machine Q) (final : Q → Prop) (u : Q)

theorem packed_iff (X : Panel n T) :
    RowDP.pinned M p X ∧ RowExtensions.accepts final machines u X ↔
      accepts M p (Explicit.pack e machines final) (n*T) (some (root M (e u)))
        (DenseRun.flatten n T X) := by
  rw [← panel_iff M p _ _ ht hl tot,(Explicit.check_packed e machines final u X (by omega)).1]

def solutions (ht : 2 ≤ T) (hl : Local M) (tot : ∑ i, M.r i = ∑ j, M.c j)
    (e : Q ≃ Fin k) (machines : Fin n → Machine Q) (final : Q → Prop) (u : Q) :
    Fin (size M p (Explicit.pack e machines final) (e u)) ≃
      {X // RowDP.pinned M p X ∧ RowExtensions.accepts final machines u X} :=
  (rankEquiv M p _ _).trans ((DenseRun.flatten n T).subtypeEquiv
    (packed_iff M p ht hl tot e machines final u)).symm

theorem decoded (i : Fin (size M p (Explicit.pack e machines final) (e u))) :
    (unrank M p (Explicit.pack e machines final) (e u) i).1 =
      PrefixDecode.serial (solutions M p ht hl tot e machines final u i).val := by
  rw [(unrank_spec M p _ _ i).1,DenseRun.serial]
  exact congrArg List.ofFn ((DenseRun.flatten n T).apply_symm_apply _).symm


theorem count_eq :
    size M p (Explicit.pack e machines final) (e u) =
      Nat.card {X // RowDP.pinned M p X ∧ RowExtensions.accepts final machines u X} := by
  rw [← Nat.card_congr (solutions M p ht hl tot e machines final u),Nat.card_fin]

def counterIndex (B : ℕ) : Counter B ≃ Fin (9*(B+1)) :=
  (Fintype.equivFin _).trans (finCongr (counter_card B))

def binTable (i : Bin n T) :=
  Explicit.pack (counterIndex (n*(T-2))) (fun _ : Fin n => flipMachine (n*(T-2)))
    (fun x => x.2.val = i.val)

def bins (i : Bin n T) :=
  size M p (binTable i) (counterIndex (n*(T-2)) (origin _))

theorem bin_eq (i : Bin n T) :
    bins M p i = Nat.card {X // RowDP.pinned M p X ∧ totalFlips X = i.val} := by
  rw [bins,binTable,count_eq M p ht hl tot]
  simp only [flip_accept]

theorem bins_sum : ∑ i, bins M p i = Nat.card {X // RowDP.pinned M p X} := by
  rw [← Nat.card_congr (grouped M p),Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => bin_eq M p ht hl tot i

theorem pairs_eq (ks : Fin n → ℕ) :
    size M p (Explicit.pack (counterIndex T) (fun i => pairMachine T (ks i))
      (fun _ => True)) (counterIndex T (origin T)) =
      Nat.card {X // RowDP.pinned M p X ∧ ∀ i, pairs (X i) = ks i} := by
  rw [count_eq M p ht hl tot]
  simp only [pairs_accept]

omit ht tot in
theorem bins_cost :
    (∑ i : Bin n T, (build M p (binTable i)).2) ≤
      ((n*(T-2)+1) * overhead n T (9*(n*(T-2)+1))) * Gstar M := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Bin n T) _ => (build_spec M p (binTable i) hl).2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_assoc]

omit tot in
theorem setup_and_build :
    (DenseRun.Setup.setupCost M).time + (build M p A).2 ≤
      (SelectRun.timeBound (n+T) + overhead n T k) * Gstar M ∧
    (DenseRun.Setup.setupCost M).peak + Explicit.tableBits n T k +
      (sweep M k).length * (4 * Explicit.wordWidth n T k) ≤
      (SelectRun.spaceBound (n+T) + Explicit.tableBits n T k +
        layers n T * k * (4 * Explicit.wordWidth n T k)) * Gstar M := by
  have hg := (DenseRun.shape M hl).1
  obtain ⟨a,b⟩ := DenseRun.Setup.setup_bound M ht
  rw [Nat.add_mul (SelectRun.timeBound _),Nat.add_assoc (DenseRun.Setup.setupCost M).peak,
    Nat.add_assoc (SelectRun.spaceBound _),Nat.add_mul (SelectRun.spaceBound _)]
  exact ⟨Nat.add_le_add (a.trans (Nat.le_mul_of_pos_right _ hg)) (build_spec M p A hl).2,
    Nat.add_le_add (b.trans (Nat.le_mul_of_pos_right _ hg)) (storage_bound M hl)⟩

end
end TemporalFiber.RowExtensions.ProductRun
