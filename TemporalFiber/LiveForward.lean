module
public import TemporalFiber.ReversalWidth
public import TemporalFiber.JointReversals

@[expose] public section
noncomputable section
namespace TemporalFiber.LiveForward
open Groups
open scoped Classical

variable {n A : ℕ}

/-- The unprocessed tail determines the capacity test at every step.
A prefix need not yet have a completion. -/
def Prefix (tail : List Block) : List Block → State n A → Type
  | [], _ => Unit
  | b :: bs, s => Σ v : StepSet s b (remaining (bs ++ tail)),
      Prefix tail bs (advance s v.val b.L)

instance prefixFinite (tail bs : List Block) (s : State n A) :
    Fintype (Prefix tail bs s) := by
  induction bs generalizing s with
  | nil => unfold Prefix; infer_instance
  | cons b bs ih =>
    rw [Prefix]
    letI := ih
    infer_instance

def headState (tail : List Block) : (bs : List Block) → (s : State n A) →
    Prefix tail bs s → State n A
  | [], s, _ => s
  | b :: bs, s, p => headState tail bs (advance s p.1.val b.L) p.2

def labels (tail : List Block) : (bs : List Block) → (s : State n A) →
    Prefix tail bs s → Columns n
  | [], _, _ => []
  | b :: bs, s, p => p.1.val :: labels tail bs (advance s p.1.val b.L) p.2

variable (tail bs : List Block) (s : State n A)

theorem labels_injective : Function.Injective (labels tail bs s) := by
  induction bs generalizing s with
  | nil =>
    rintro ⟨⟩ ⟨⟩ _; rfl
  | cons b bs ih =>
    rintro ⟨v,p⟩ ⟨w,q⟩ h
    change v.val :: labels tail bs (advance s v.val b.L) p = w.val :: labels tail bs (advance s w.val b.L) q at h
    rw [List.cons.injEq] at h
    have e : v = w := Subtype.ext h.1
    subst w
    exact congrArg (Sigma.mk v) (ih _ h.2)

/-- Cutting and reattaching preserve every labelled choice. -/
def cut (t : List Block) : (l : List Block) → (r : State n A) →
    Suffix (l ++ t) r ≃ Σ p : Prefix t l r, Suffix t (headState t l r p)
  | [], r => {
      toFun := fun v => ⟨(),v⟩
      invFun := fun v => v.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩,v⟩; rfl }
  | b :: l, r =>
    (Equiv.sigmaCongrRight fun v : StepSet r b (remaining (l ++ t)) =>
      cut t l (advance r v.val b.L)).trans
      (Equiv.sigmaAssoc (fun v : StepSet r b (remaining (l ++ t)) =>
        fun p : Prefix t l (advance r v.val b.L) =>
          Suffix t (headState t l (advance r v.val b.L) p))).symm

theorem cut_labels (v : Suffix (bs ++ tail) s) :
    labels tail bs s (cut tail bs s v).1 =
      (columns (bs ++ tail) s v).take bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change v.1.val :: labels tail bs _ (cut tail bs (advance s v.1.val b.L) v.2).1 =
      v.1.val :: (columns (bs ++ tail) (advance s v.1.val b.L) v.2).take bs.length
    rw [ih]

def viable (p : Prefix tail bs s) :=
  0 < completions tail (hist (headState tail bs s p))

abbrev Layer := {p : Prefix tail bs s // viable tail bs s p}

theorem viable_iff (p : Prefix tail bs s) :
    viable tail bs s p ↔ ∃ v, (cut tail bs s v).1 = p := by
  rw [viable,← card_suffix,Fintype.card_pos_iff]
  constructor
  · rintro ⟨w⟩
    exact ⟨(cut tail bs s).symm ⟨p,w⟩,by rw [Equiv.apply_symm_apply]⟩
  · rintro ⟨v,rfl⟩
    exact ⟨(cut tail bs s v).2⟩

def extendsTo (p : Layer tail bs s) (v : Suffix (bs ++ tail) s) :=
  (columns (bs ++ tail) s v).take bs.length = labels tail bs s p.val

theorem live : ReversalWidth.Live (extendsTo tail bs s) := by
  constructor
  · intro p
    obtain ⟨v,h⟩ := (viable_iff tail bs s p.val).mp p.property
    exact ⟨v,by unfold extendsTo; rw [← cut_labels,h]⟩
  · intro p q v hp hq
    exact Subtype.ext (labels_injective tail bs s (hp.symm.trans hq))

theorem layer_bound :
    Fintype.card (Layer tail bs s) ≤ completions (bs ++ tail) (hist s) := by
  rw [← card_suffix]
  exact ReversalWidth.live_card (live tail bs s)

def project (v : Suffix (bs ++ tail) s) : Layer tail bs s :=
  ⟨(cut tail bs s v).1, (viable_iff tail bs s _).mpr ⟨v,rfl⟩⟩

theorem project_surjective : Function.Surjective (project tail bs s) := by
  intro p
  obtain ⟨v,h⟩ := (viable_iff tail bs s _).mp p.property
  exact ⟨v,Subtype.ext h⟩

/-- At the final layer the residual choice is unique, even for zero blocks. -/
def finalEquiv : Suffix (bs ++ []) s ≃ Layer [] bs s := by
  refine Equiv.ofBijective (project [] bs s) ⟨?_,project_surjective [] bs s⟩
  intro x y h
  apply (cut [] bs s).injective
  have e : (cut [] bs s x).1 = (cut [] bs s y).1 := congrArg Subtype.val h
  generalize cut [] bs s x = a, cut [] bs s y = b at e ⊢
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  change p = q at e
  subst q
  have hu : u = v := by
    apply Fin.ext
    have i := u.isLt
    have j := v.isLt
    unfold terminal at i j
    split at i <;> split at j <;> omega
  rw [hu]

open Finset ReversalWidth
variable {K : Type} [DecidableEq K]

/-- Enumerate precisely keys witnessed by a reachable prefix with a continuation. -/
def keys (key : Layer tail bs s → K) := univ.image key

theorem mem_keys (key : Layer tail bs s → K) (k : K) :
    k ∈ keys tail bs s key ↔ ∃ v, key (project tail bs s v) = k := by
  simp only [keys,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨v,rfl⟩ := project_surjective tail bs s p
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,rfl⟩

theorem key_bound (key : Layer tail bs s → K) :
    (keys tail bs s key).card ≤ completions (bs ++ tail) (hist s) :=
  card_image_le.trans (by rw [card_univ]; exact layer_bound tail bs s)

theorem width (key : Layer tail bs s → K) (vs : Layer tail bs s → Columns n)
    {T : ℕ} (ht : ∀ p, (vs p).length ≤ T) (ps : Finset (Layer tail bs s)) (ks : Finset K) :
    let b := completions (bs ++ tail) (hist s) + 1
    let v := (∑ k ∈ ks, message key (fun p => Reversals.windows ∅ (vs p)) ps k).eval b
    v < b^(n*T+1) ∧ v.size ≤ (n*T+1)*b.size := by
  rw [← card_suffix]
  exact merge_width (live tail bs s) key vs ht ps ks

open Reversals JointReversals

/-- Accumulate only the processed part. The flag prevents the fictitious
initial column from contributing a reversal. -/
def score (t : List Block) : (l : List Block) → (r : State n A) → Bool →
    Finset (Fin n) → Prefix t l r → Pair
  | [], _, _, _, _ => 0
  | b::l, r, past, U, p =>
    JointReversals.step r p.1.val U +
      score t l (advance r p.1.val b.L) true (remember past b.L (flips r p.1.val)) p.2

theorem final_score (past : Bool) (U : Finset (Fin n)) (v : Suffix (bs ++ []) s) :
    score [] bs s past U (cut [] bs s v).1 =
      JointReversals.reversals (bs ++ []) s past U v := by
  induction bs generalizing s past U with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg (JointReversals.step s v.1.val U + ·)
      (ih (advance s v.1.val b.L) true (remember past b.L (flips s v.1.val)) v.2)

def tally (p : Layer [] bs s) := score [] bs s false ∅ p.val

theorem final_joint :
    JointReversals.gen (tally bs s) =
      JointReversals.dp bs false (hist s) (allocation s ∅) := by
  have e : JointReversals.gen (tally bs s) =
      JointReversals.dp (bs ++ []) false (hist s) (allocation s ∅) := by
    rw [JointReversals.dp_correct]
    unfold JointReversals.gen
    rw [← Equiv.sum_comp (finalEquiv bs s)]
    apply sum_congr rfl
    intro v _
    exact congrArg JointReversals.mono (final_score bs s false ∅ v)
  simpa using e

theorem final_total (key : Layer [] bs s → K) :
    ∑ k ∈ keys [] bs s key, message key
      (fun p => tally bs s p true + tally bs s p false) univ k =
      Reversals.dp bs false (hist s) (allocation s ∅) := by
  rw [keys,gen_merge]
  have e : Reversals.gen (fun p => tally bs s p true + tally bs s p false) =
      Reversals.dp (bs ++ []) false (hist s) (allocation s ∅) := by
    rw [Reversals.dp_correct]
    unfold Reversals.gen
    rw [← Equiv.sum_comp (finalEquiv bs s)]
    apply sum_congr rfl
    intro v _
    have h : tally bs s (finalEquiv bs s v) =
        JointReversals.reversals (bs ++ []) s false ∅ v := final_score bs s false ∅ v
    simp only [h,diagonal_count]
  simpa using e


/-- Separate the last allocation without changing the capacity checks of
earlier steps. The pending block is part of the earlier prefix's tail. -/
def reassocStep (r : State n A) (a : Block) {i j : ℕ} (h : i = j) :
    StepSet r a i ≃ StepSet r a j :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by subst j; rfl)

def snoc (t : List Block) (b : Block) : (l : List Block) → (r : State n A) →
    Prefix t (l ++ [b]) r ≃
      Σ p : Prefix (b::t) l r, StepSet (headState (b::t) l r p) b (remaining t)
  | [], r => {
      toFun := fun p => ⟨(),p.1⟩
      invFun := fun p => ⟨p.2,()⟩
      left_inv := by rintro ⟨v,⟨⟩⟩; rfl
      right_inv := by rintro ⟨⟨⟩,v⟩; rfl }
  | a :: l, r =>
    (Equiv.sigmaCongr (reassocStep r a (i := remaining ((l ++ [b]) ++ t))
      (j := remaining (l ++ b::t)) (by simp))
      (fun v : StepSet r a (remaining ((l ++ [b]) ++ t)) =>
      snoc t b l (advance r v.val a.L))).trans
      (Equiv.sigmaAssoc (fun v : StepSet r a (remaining (l ++ b::t)) =>
        fun p : Prefix (b::t) l (advance r v.val a.L) =>
          StepSet (headState (b::t) l (advance r v.val a.L) p) b (remaining t))).symm


variable (b : Block)

theorem snoc_labels (p : Prefix tail (bs ++ [b]) s) :
    labels tail (bs ++ [b]) s p =
    labels (b::tail) bs s (snoc tail b bs s p).1 ++ [(snoc tail b bs s p).2.val] := by
  induction bs generalizing s with
  | nil => rfl
  | cons a l ih =>
    exact congrArg (List.cons p.1.val) (ih (advance s p.1.val a.L) p.2)

theorem snoc_head (p : Prefix tail (bs ++ [b]) s) :
    headState tail (bs ++ [b]) s p =
    advance (headState (b::tail) bs s (snoc tail b bs s p).1)
      (snoc tail b bs s p).2.val b.L := by
  induction bs generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (advance s p.1.val a.L) p.2

theorem prev_viable (p : Layer tail (bs ++ [b]) s) :
    viable (b::tail) bs s (snoc tail b bs s p.val).1 := by
  have h := p.property
  rw [viable,snoc_head,← card_suffix,Fintype.card_pos_iff] at h
  obtain ⟨u⟩ := h
  rw [viable,← card_suffix,Fintype.card_pos_iff]
  exact ⟨⟨(snoc tail b bs s p.val).2,u⟩⟩

def prev (p : Layer tail (bs ++ [b]) s) : Layer (b::tail) bs s :=
  ⟨_,prev_viable tail bs s b p⟩


/-- Keys distinguish allocations even when two steps have the same target. -/
abbrev Arc (A : ℕ) := Counts A × Counts A

def arc (p : Layer tail (bs ++ [b]) s) : Arc A :=
  let z := snoc tail b bs s p.val
  let r := headState (b::tail) bs s z.1
  (hist r, allocation r z.2.val)

def dest (e : Arc A) := nextHist e.1 e.2 b.L

def edges := keys tail (bs ++ [b]) s (arc tail bs s b)

theorem mem_edges (e : Arc A) :
    e ∈ edges tail bs s b ↔ ∃ v, arc tail bs s b (project tail (bs ++ [b]) s v) = e :=
  mem_keys _ _ _ _ _

theorem arc_head (p : Layer tail (bs ++ [b]) s) :
    hist (headState tail (bs ++ [b]) s p.val) = dest b (arc tail bs s b p) := by
  rw [snoc_head,hist_advance]
  rfl

def allowed (e : Arc A) :=
  Valid e.1 e.2 b.C b.D b.L (remaining tail) ∧ 0 < completions tail (dest b e)

theorem allowed_of_mem {e : Arc A} (he : e ∈ edges tail bs s b) :
    allowed tail b e := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  refine ⟨(legal_iff_valid _ _).mp (snoc tail b bs s p.val).2.property,?_⟩
  rw [← arc_head]
  exact p.property

/-- A live outgoing allocation extends every prefix with the same histogram.
The labelled subsets realizing it are retained, rather than chosen uniquely. -/
def extend (p : Layer (b::tail) bs s)
    (v : StepSet (headState (b::tail) bs s p.val) b (remaining tail))
    (h : 0 < completions tail (hist (advance (headState (b::tail) bs s p.val) v.val b.L))) :
    Layer tail (bs ++ [b]) s := by
  refine ⟨(snoc tail b bs s).symm ⟨p.val,v⟩,?_⟩
  rw [viable,snoc_head,Equiv.apply_symm_apply]
  exact h

theorem extend_exists (p : Layer (b::tail) bs s) (e : Arc A)
    (hs : hist (headState (b::tail) bs s p.val) = e.1) (he : allowed tail b e) :
    ∃ q : Layer tail (bs ++ [b]) s, prev tail bs s b q = p ∧ arc tail bs s b q = e := by
  let r := headState (b::tail) bs s p.val
  have hr : hist r = e.1 := hs
  obtain ⟨v,hv⟩ := exists_choice r e.2 (by rw [hr]; exact he.1.2.1)
  have hl : Legal r v b.C b.D b.L (remaining tail) := by
    rw [legal_iff_valid,hr,hv]
    exact he.1
  have hc : 0 < completions tail (hist (advance r v b.L)) := by
    rw [hist_advance,hr,hv]
    exact he.2
  refine ⟨extend tail bs s b p ⟨v,hl⟩ hc,?_,?_⟩
  · apply Subtype.ext
    simp only [prev,extend,Equiv.apply_symm_apply]
  · unfold arc extend
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact Prod.ext hs hv

variable (c : Block)

def pairKey (p : Layer tail ((bs ++ [b]) ++ [c]) s) : Arc A × Arc A :=
  (arc (c::tail) bs s b (prev tail (bs ++ [b]) s c p),arc tail (bs ++ [b]) s c p)

def pairs := keys tail ((bs ++ [b]) ++ [c]) s (pairKey tail bs s b c)

/-- The enumerated consecutive pairs are exactly the composable live edges. -/
theorem mem_pairs (e f : Arc A) :
    (e,f) ∈ pairs tail bs s b c ↔
      e ∈ edges (c::tail) bs s b ∧ f ∈ edges tail (bs ++ [b]) s c ∧ dest b e = f.1 := by
  constructor
  · intro hp
    obtain ⟨p,_,h⟩ := mem_image.mp hp
    unfold pairKey at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _),
      (arc_head (c::tail) bs s b _).symm⟩
  · rintro ⟨he,hf,eq⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,ha⟩ := extend_exists tail (bs ++ [b]) s c p f
      ((arc_head _ _ _ _ _).trans eq) (allowed_of_mem _ _ _ _ hf)
    exact mem_image.mpr ⟨q,mem_univ _,by rw [pairKey,hq,ha]⟩

theorem edges_bound : (edges tail bs s b).card ≤ completions ((bs ++ [b]) ++ tail) (hist s) :=
  key_bound _ _ _ _

theorem pairs_bound :
    (pairs tail bs s b c).card ≤ completions (((bs ++ [b]) ++ [c]) ++ tail) (hist s) :=
  key_bound _ _ _ _



abbrev Extensions (p : Layer (b::tail) bs s) (e : Arc A) :=
  {q : Layer tail (bs ++ [b]) s // prev tail bs s b q = p ∧ arc tail bs s b q = e}

def selected (q : Layer tail (bs ++ [b]) s) : Finset (Fin n) :=
  (snoc tail b bs s q.val).2.val

theorem last_unique {q r : Layer tail (bs ++ [b]) s}
    (hp : prev tail bs s b q = prev tail bs s b r)
    (hv : selected tail bs s b q = selected tail bs s b r) : q = r := by
  apply Subtype.ext
  apply labels_injective
  rw [snoc_labels,snoc_labels]
  exact congrArg₂ List.append (congrArg (labels (b::tail) bs s) (congrArg Subtype.val hp))
    (congrArg (fun x => [x]) hv)

variable (p : Layer (b::tail) bs s) (e : Arc A)

def selection (q : Extensions tail bs s b p e) :
    Realizations (headState (b::tail) bs s p.val) e.2 := by
  refine ⟨selected tail bs s b q.val,?_⟩
  exact (congrArg (fun r : Layer (b::tail) bs s =>
    allocation (headState (b::tail) bs s r.val) (selected tail bs s b q.val))
    q.property.1.symm).trans (congrArg Prod.snd q.property.2)

theorem selection_bijective (hs : hist (headState (b::tail) bs s p.val) = e.1)
    (he : allowed tail b e) : Function.Bijective (selection tail bs s b p e) := by
  constructor
  · intro u v h
    exact Subtype.ext (last_unique tail bs s b (u.property.1.trans v.property.1.symm)
      (congrArg Subtype.val h))
  · rintro ⟨v,hv⟩
    let r := headState (b::tail) bs s p.val
    have hl : Legal r v b.C b.D b.L (remaining tail) := by
      unfold r
      rw [legal_iff_valid,hs,hv]
      exact he.1
    have hc : 0 < completions tail (hist (advance r v b.L)) := by
      unfold r
      rw [hist_advance,hs,hv]
      exact he.2
    let q := extend tail bs s b p ⟨v,hl⟩ hc
    have hq : snoc tail b bs s q.val = ⟨p.val,⟨v,hl⟩⟩ := Equiv.apply_symm_apply _ _
    have hprev : prev tail bs s b q = p := Subtype.ext (congrArg Sigma.fst hq)
    have ha : arc tail bs s b q = e := by
      unfold arc
      rw [hq]
      exact Prod.ext hs hv
    refine ⟨⟨q,hprev,ha⟩,Subtype.ext ?_⟩
    change (snoc tail b bs s q.val).2.val = v
    rw [hq]

/-- Fixing the labelled predecessor and a live allocation gives exactly W
extensions. Different intermediate label choices are not identified. -/
def extensionEquiv (hs : hist (headState (b::tail) bs s p.val) = e.1)
    (he : allowed tail b e) :
    Extensions tail bs s b p e ≃ Realizations (headState (b::tail) bs s p.val) e.2 :=
  Equiv.ofBijective _ (selection_bijective tail bs s b p e hs he)

theorem extension_card (hs : hist (headState (b::tail) bs s p.val) = e.1)
    (he : allowed tail b e) :
    Fintype.card (Extensions tail bs s b p e) = multiplicity e.1 e.2 := by
  rw [Fintype.card_congr (extensionEquiv tail bs s b p e hs he),card_realizations,hs]


theorem edges_iff :
    e ∈ edges tail bs s b ↔ allowed tail b e ∧
      ∃ r : Layer (b::tail) bs s, hist (headState (b::tail) bs s r.val) = e.1 := by
  constructor
  · intro h
    refine ⟨allowed_of_mem tail bs s b h,?_⟩
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact ⟨prev tail bs s b q,rfl⟩
  · rintro ⟨h,r,hr⟩
    obtain ⟨q,_,hq⟩ := extend_exists tail bs s b r e hr h
    exact mem_image.mpr ⟨q,mem_univ _,hq⟩

theorem dead_edge (h : completions tail (dest b e) = 0) :
    e ∉ edges tail bs s b := fun he => (allowed_of_mem tail bs s b he).2.ne' h

end TemporalFiber.LiveForward
