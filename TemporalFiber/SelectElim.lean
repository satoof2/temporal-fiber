module
public import TemporalFiber.SelectionCost
public import TemporalFiber.Compressed

@[expose] public section
namespace TemporalFiber.SelectRun
open SelectionCost Submodule MinimumBox

section Scan
variable {I J K : Type} (cols : List J) (cache : Matrix I J ℤ → Matrix I J ℤ)

/-- Scan each row once, retaining the indices of successful pivots. -/
def sweep (R : Matrix I J ℤ) (d : ℤ) : List I → List I
  | [] => []
  | i :: is =>
    match cols.find? (fun j => R i j != 0) with
    | none => sweep R d is
    | some j => i :: sweep (cache (update R i j d)) (R i j) is

variable [Fintype K] [DecidableEq K] {A R : Matrix I J ℤ} {r : K → I} {c : K → J}

open scoped Classical in
theorem sweep_spec (hc : ∀ j, j ∈ cols) (he : ∀ B, cache B = B)
    (h : Stage A r c R) (s xs : List I)
    (hs : (rowQ A '' {x | x ∈ s}) = Set.range (rowQ A ∘ r)) :
    s ++ sweep cols cache R (pivotDet A r c) xs =
      xs.foldl (fun t i =>
        if rowQ A i ∈ spanList (rowQ A) t then t else t ++ [i]) s := by
  classical
  induction xs generalizing K R s with
  | nil => simp [sweep]
  | cons i xs ih =>
    rw [sweep,List.foldl_cons]
    have hd : rowQ A i ∈ spanList (rowQ A) s ↔ ∀ j, R i j = 0 := by
      rw [spanList,hs,h.dependent]
    split
    next hn =>
      have hz : ∀ j, R i j = 0 := by
        intro j
        simpa using List.find?_eq_none.mp hn j (hc j)
      rw [ite_eq_left (hd.mpr hz)]
      exact ih h s hs
    next j hj =>
      have hp : R i j ≠ 0 := by simpa using List.find?_some hj
      rw [ite_eq_right (fun hm => hp (hd.mp hm j)),he]
      have ht : rowQ A '' {x | x ∈ s ++ [i]} = Set.range (rowQ A ∘ extend r i) := by
        have e : {x | x ∈ s ++ [i]} = {x | x ∈ s} ∪ {i} := by ext; simp [or_comm]
        rw [e, Set.image_union, hs, Set.image_singleton]
        ext y
        simp [Set.mem_range, Sum.exists, extend, eq_comm, or_comm]
      have e := ih (h.advance i j hp).2 (s ++ [i]) ht
      rw [show pivotDet A (extend r i) (extend c j) = R i j from (h.entry i j).symm] at e
      simpa using e

theorem sweep_eq (hc : ∀ j, j ∈ cols) (he : ∀ B, cache B = B)
    (B : Matrix I J ℤ) (xs : List I) :
    sweep cols cache B 1 xs = select (rowQ B) xs := by
  simpa [pivotDet, select] using
    sweep_spec cols cache hc he (initial B) [] xs (by ext; simp)

end Scan

section Storage
/-- Materialize finite functions, including the nested sums indexing the matrix. -/
class Store (α : Type) where
  save : {β : Type} → (α → β) → α → β
  spec : ∀ {β : Type} (f : α → β), save f = f

instance (k : ℕ) : Store (Fin k) where
  save f := let v := Vector.ofFn f; fun i => v[i]
  spec f := by funext i; simp

instance : Store Unit where
  save f := let v := f (); fun _ => v
  spec f := by funext i; cases i; rfl

instance : Store Bool where
  save f := let a := f false; let b := f true; fun i => if i then b else a
  spec f := by funext i; cases i <;> rfl

variable {α β : Type} [Store α] [Store β]

instance : Store (α ⊕ β) where
  save f := Sum.elim (Store.save (f ∘ Sum.inl)) (Store.save (f ∘ Sum.inr))
  spec f := by simp only [Store.spec]; funext i; cases i <;> rfl

instance : Store (α × β) where
  save f :=
    let v := Store.save fun i => Store.save fun j => f (i,j)
    fun p => v p.1 p.2
  spec f := by simp only [Store.spec]

def freeze (A : Matrix α β ℤ) : Matrix α β ℤ :=
  Matrix.of (Store.save fun i => Store.save (A i))

theorem freeze_eq (A : Matrix α β ℤ) : freeze A = A := by
  simp only [freeze, Store.spec]
  rfl

end Storage

variable {q n : ℕ}
def columns (q : ℕ) : List (Coord q) :=
  .inl () :: ((List.finRange q).map (fun j => .inr (.inl j)) ++
    (List.finRange (q-1)).map (fun j => .inr (.inr j)))

theorem columns_all (j : Coord q) : j ∈ columns q := by
  rcases j with _ | j | j <;> simp [columns]

def runRows (l : Fin q → ℕ) (xs : List (Candidate q)) :=
  sweep (columns q) freeze (freeze (matrix l)) 1 xs

theorem runRows_eq (l : Fin q → ℕ) (xs : List (Candidate q)) :
    runRows l xs = select (rowQ (matrix l)) xs := by
  rw [runRows,freeze_eq,sweep_eq _ _ columns_all freeze_eq]

noncomputable section
open Compressed
def interpret (q : ℕ) : (Coord q → ℚ) →ₗ[ℚ] V q :=
  (featureEquiv q).toLinearMap.comp (show (Coord q → ℚ) →ₗ[ℚ] FeatureCoeffs q from {
    toFun := fun v => (v (.inl ()),fun i => v (.inr (.inl i)),fun j => v (.inr (.inr j)))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl })

theorem interpret_inj : Function.Injective (interpret q) := by
  intro x y h
  unfold interpret at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  have e := (featureEquiv q).injective h
  change (_,_,_) = (_,_,_) at e
  obtain ⟨a,b,c⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  funext i
  rcases i with u | j | j
  · cases u; exact a
  · exact congrFun b j
  · exact congrFun c j

theorem interpret_eval (v : Coord q → ℤ) (w : Word q) :
    (interpret q (fun j => (v j : ℚ))).val w = (evalRow v w : ℚ) := by
  change features q (_,_,_) w = _
  simp [features,evalRow,bitQ]

end
def tag (k : Cell q) : Candidate q := .inr (.inr k)
def seeds (q : ℕ) : List (Candidate q) := [.inl (),.inr (.inl ())]
noncomputable section
open Compressed

variable (l : Fin q → ℕ)

theorem interpret_cell (k : Cell q) :
    interpret q (rowQ (matrix l) (tag k)) = cell k := by
  obtain ⟨t,a,b⟩ := k
  apply Subtype.ext
  funext w
  change (interpret q (fun j => (cellRow t a b j : ℚ))).val w = _
  rw [interpret_eval,eval_cell,cell_apply]
  simp [ind]

theorem seed_span :
    (spanList (rowQ (matrix l)) (seeds q)).map (interpret q) = W l := by
  let f := rowQ (matrix l)
  have a : interpret q (f (.inl ())) = affine l (1,0) := by
    apply Subtype.ext
    funext w
    change (interpret q (fun j => (constRow q j : ℚ))).val w = _
    rw [interpret_eval,eval_const,affine_apply]
    simp
  have b : interpret q (f (.inr (.inl ()))) = affine l (0,1) := by
    apply Subtype.ext
    funext w
    change (interpret q (fun j => (scoreRow l j : ℚ))).val w = _
    rw [interpret_eval,eval_score,affine_apply]
    simp [Blocks.weighted]
  have e : {x | x ∈ seeds q} = {Sum.inl (),Sum.inr (Sum.inl ())} := by ext; simp [seeds]
  change (spanList f _).map _ = _
  rw [spanList,e,map_span,Set.image_insert_eq,Set.image_singleton,
    Set.image_insert_eq,Set.image_singleton,a,b]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ (rfl|h)
    · exact ⟨_,rfl⟩
    · rw [Set.mem_singleton_iff] at h
      subst_vars
      exact ⟨_,rfl⟩
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    rw [show (x,y) = x • ((1,0) : ℚ × ℚ) + y • (0,1) by ext <;> simp,
      map_add,map_smul,map_smul]
    exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))

theorem dependency (xs : List (Cell q)) (k : Cell q) :
    rowQ (matrix l) (tag k) ∈ spanList (rowQ (matrix l)) (seeds q ++ xs.map tag) ↔
    project l k ∈ spanList (project l) xs := by
  let S := spanList cell xs
  have ht : (spanList (rowQ (matrix l)) (seeds q ++ xs.map tag)).map (interpret q) =
      W l ⊔ S := by
    have he : {x | x ∈ seeds q ++ xs.map tag} =
        {x | x ∈ seeds q} ∪ tag '' {x | x ∈ xs} := by ext; simp
    unfold spanList
    rw [he,Set.image_union,span_union,Submodule.map_sup]
    refine congrArg₂ (· ⊔ ·) (seed_span l) ?_
    rw [map_span,Set.image_image,Set.image_image]
    simp only [interpret_cell]
    rfl
  have hp : spanList (project l) xs = S.map (W l).mkQ := by
    unfold S spanList
    rw [map_span,Set.image_image]
    rfl
  have inj (x : Coord q → ℚ) (P : Submodule ℚ (Coord q → ℚ)) :
      x ∈ P ↔ interpret q x ∈ P.map (interpret q) := by
    rw [Submodule.mem_map]
    exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,h,e⟩ => interpret_inj e ▸ h⟩
  rw [inj,ht,interpret_cell,hp]
  change cell k ∈ W l ⊔ S ↔ cell k ∈ comap (W l).mkQ (S.map (W l).mkQ)
  rw [comap_map_eq,ker_mkQ,sup_comm]

end

def untag : Candidate q → Option (Cell q)
  | .inr (.inr k) => some k
  | _ => none

def selectCells (l : Fin q → ℕ) (xs : List (Cell q)) :=
  (runRows l (seeds q ++ xs.map tag)).filterMap untag

theorem selectCells_eq (l : Fin q → ℕ) (xs : List (Cell q)) :
    selectCells l xs = select (Compressed.project l) xs := by
  classical
  unfold selectCells
  rw [runRows_eq]
  induction xs using List.reverseRecOn with
  | nil =>
    have h := select_sublist (rowQ (matrix l)) (seeds q)
    simp only [List.map_nil,List.append_nil]
    have he := h.filterMap untag
    change List.Sublist _ [] at he
    exact List.eq_nil_of_sublist_nil he
  | append_singleton xs k ih =>
    rw [List.map_append,List.map_singleton,← List.append_assoc,select_append,
      select_append,span_select,span_select,dependency]
    split
    · exact ih
    · rw [List.filterMap_append,ih]; rfl

def cells (q : ℕ) : List (Cell q) :=
  (List.finRange (q-1)).flatMap fun t =>
    [(t,false,false),(t,false,true),(t,true,false),(t,true,true)]

variable (M : Margins n q)

def cheaper (i j : Cell q) := cost M i ≤ cost M j
instance (i j : Cell q) : Decidable (cheaper M i j) := by unfold cheaper; infer_instance

/-- Comparisons and copied cells, including the final insertion. -/
def insertRun (i : Cell q) : List (Cell q) → List (Cell q) × ℕ
  | [] => ([i],1)
  | j :: js =>
    if cheaper M i j then (i :: j :: js,2)
    else
      let a := insertRun i js
      (j :: a.1,a.2 + 2)

theorem insert_spec (i : Cell q) (xs : List (Cell q)) :
    (insertRun M i xs).1 = xs.orderedInsert (cheaper M) i ∧
    (insertRun M i xs).2 ≤ 2*xs.length+1 := by
  induction xs with
  | nil => simp [insertRun]
  | cons j js ih =>
    rw [insertRun,List.orderedInsert_cons]
    split <;> simp only [ih.1,List.length_cons, true_and] <;> omega

def sortRun : List (Cell q) → List (Cell q) × ℕ
  | [] => ([],0)
  | i :: xs =>
    let a := sortRun xs
    let b := insertRun M i a.1
    (b.1,a.2+b.2)

theorem sort_spec (xs : List (Cell q)) :
    (sortRun M xs).1 = xs.insertionSort (cheaper M) ∧ (sortRun M xs).2 ≤ sortOps xs.length := by
  induction xs with
  | nil => simp [sortRun,sortOps]
  | cons i xs ih =>
    rw [List.insertionSort_cons,sortRun,List.length_cons,sortOps]
    simp only [ih.1]
    refine ⟨(insert_spec M i _).1, Nat.add_le_add ih.2 ?_⟩
    simpa using (insert_spec M i (xs.insertionSort (cheaper M))).2

def sortedCells := (sortRun M (cells q)).1

theorem sorted_all (k : Cell q) : k ∈ sortedCells M := by
  obtain ⟨t,a,b⟩ := k
  cases a <;> cases b <;> simp [sortedCells,(sort_spec M _).1,cells]

theorem sorted_length : (sortedCells M).length = 4*(q-1) := by
  have h (xs : List (Boundary q)) :
      (xs.flatMap fun t => [(t,false,false),(t,false,true),(t,true,false),(t,true,true)]).length =
        4*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil,ih]; omega
  simp only [sortedCells,(sort_spec M _).1,List.length_insertionSort,cells,h,List.length_finRange]

theorem sorted_order : WeightSorted (cost M) (sortedCells M) := by
  let : Std.Total (cheaper M) := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans _ (cheaper M) := ⟨fun _ _ _ => Nat.le_trans⟩
  rw [sortedCells,(sort_spec M _).1]
  exact List.pairwise_insertionSort (cheaper M) _

def chooseCells (l : Fin q → ℕ) := selectCells l (sortedCells M)

open Compressed
variable (l : Fin q → ℕ)

theorem choose_span (hl : ∀ j, 0 < l j) (hq : 0 < q) :
    spanList (project l) (chooseCells M l) = ⊤ := by
  rw [chooseCells,selectCells_eq,span_select]
  have h := full l hl hq M
  rw [chosen,span_select] at h
  have e : {k | k ∈ sortedCells M} = {k | k ∈ ordered M} := by
    ext k; simp [sorted_all,ordered_all]
  rwa [spanList,e]

theorem choose_volume (hl : ∀ j, 0 < l j) (hq : 0 < q) :
    boxProd (cost M) (chooseCells M l) = GL l M := by
  have a := choose_span M l hl hq
  have b := full l hl hq M
  rw [chooseCells,selectCells_eq,span_select] at a
  rw [chosen,span_select] at b
  have e (u : ℕ) : spanList (project l) (low (cost M) u (sortedCells M)) =
      spanList (project l) (low (cost M) u (ordered M)) := by
    unfold spanList
    congr 2
    ext k; simp [low,sorted_all,ordered_all]
  rw [chooseCells,selectCells_eq,GL,chosen]
  exact le_antisymm
    (boxProd_mono _ _ (select_weights _ _ _ _ (sorted_order M) (ordered_sorted M) a b
      (fun u => (e u).ge)))
    (boxProd_mono _ _ (select_weights _ _ _ _ (ordered_sorted M) (sorted_order M) b a
      (fun u => (e u).le)))

theorem unit_space : W (fun _ : Fin q => 1) = U q := by
  have e : affine (fun _ : Fin q => 1) = affineScore q := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext w
    simp [Compressed.affine_apply,affineScore_apply,Blocks.weighted,weight]
  unfold W U
  rw [e]

theorem unit_selection :
    chooseCells M (fun _ => 1) = select proj (sortedCells M) := by
  rw [chooseCells,selectCells_eq]
  unfold project proj
  rw [unit_space]

theorem explicit_optimal (hq : 2 ≤ q) (h : Local M) :
    let S := chooseCells M (fun _ => 1)
    spanList proj S = ⊤ ∧ S.length = 2*q-2 ∧ boxProd (cost M) S = Gstar M ∧
    ∀ B : List (V q), (∀ f ∈ B, Admissible f) →
      spanList (U q).mkQ B = ⊤ → boxProd (cost M) S ≤ boxProd (counter M) B := by
  have e := choose_volume M (fun _ => 1) (fun _ => by decide) (by omega)
  unfold GL chosen project at e
  rw [unit_space] at e
  change boxProd _ _ = Gstar M at e
  have hs := minimum_box M hq h (sorted_all M) (sorted_order M)
  dsimp only
  refine ⟨by rw [unit_selection]; exact hs.1,by rw [unit_selection]; exact hs.2.1,e,?_⟩
  rw [e]
  exact (theorem_one M hq h).2.2.2.2

theorem choose_length (hl : ∀ j, 0 < l j) (hq : 0 < q) :
    (chooseCells M l).length = 2*q-2 := by
  have hs := choose_span M l hl hq
  rw [chooseCells,selectCells_eq,span_select] at hs
  rw [chooseCells,selectCells_eq,← finrank_select,hs,finrank_top,Compressed.dim hq hl]

open Blocks
variable {C : Margins n q}

/-- Transfer the margin test to the actual sorted stream. Equal-cost ties may
give a different list from the noncomputable ordering in Compressed.decode. -/
theorem choose_decode (hl : ∀ i, 0 < l i) (hq : 0 < q)
    (h : Local C) (ht : ∑ i, C.r i = ∑ j, l j * C.c j)
    (Y : Panel n q) (hr : ∀ i, weighted l (Y i) = C.r i) :
    ((∀ j, ∑ i, (Y i j).toNat = C.c j) ∧
      ∀ j : Boundary q, ∑ i, (Y i (left j) && Y i (right j)).toNat = C.d j) ↔
    ∀ k ∈ chooseCells C l, rowAggregate Y (cell k) = cost C k := by
  let A : Margins n q := { C with r := fun i => weight (Y i) }
  have eq : D A = D C := rfl
  have agg : realizes Y A ↔ rowAggregate Y = D C :=
    (realizes_iff_aggregate (M := A) (X := Y) (fun _ => rfl)).trans (by rw [eq])
  constructor
  · intro hy k _
    rw [agg.mp ⟨fun _ => rfl,hy⟩,target C h]
  intro hy
  let S := cell '' {k | k ∈ chooseCells C l}
  have hs : span ℚ ((W l).mkQ '' S) = ⊤ := by
    unfold S
    rw [Set.image_image]
    exact choose_span C l hl hq
  have E := congrArg (Submodule.comap (W l).mkQ) hs
  rw [← Submodule.map_span,Submodule.comap_map_eq,Submodule.ker_mkQ,Submodule.comap_top] at E
  have hk : span ℚ S ⊔ W l ≤ LinearMap.ker (rowAggregate Y - D C) := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((hy k hk).trans (target C h k).symm))
    · rintro _ ⟨p,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      change (∑ i, (affine l p).val (Y i)) =
        D C (featureEquiv q (p.1,fun j => p.2 * l j,0))
      rw [D_features]
      simp [affine_apply,hr,Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum,ht,
        mul_assoc,mul_comm (n : ℚ)]
      exact Or.inl (by simp)
  rw [E] at hk
  exact (agg.mpr (sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk)))).2

end TemporalFiber.SelectRun
