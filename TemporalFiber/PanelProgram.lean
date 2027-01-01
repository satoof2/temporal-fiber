module
public import TemporalFiber.NumericProgram
public import TemporalFiber.Hardness
public import TemporalFiber.PanelCodec

@[expose] public section
namespace TemporalFiber.PanelProgram
open ComplexityClasses MatchingBounds NumericProgram BitPrograms
open NumericProgram.Check (total sum_program liftRN counter eqBit eqRN)

def target := number 0
def size := number 1
def block (t : ℕ) (s : Code) := rest^[size s * t] (rest^[2] s)
def item (t : ℕ) (s : Code) (i : ℕ) := number i (block t s)

theorem skip_column {n : ℕ} (f : Fin n → ℕ) (s : Code) :
    rest^[n] (column f ++ s) = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [column,List.append_assoc,Function.iterate_succ_apply]
    simpa only [rest,split_unary] using ih (fun i => f i.succ)

theorem read_item {n : ℕ} (f : Fin n → ℕ) (s : Code) (k : Fin n) :
    number k.val (column f ++ s) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero => simp [number,column,List.append_assoc]
    | succ k =>
      rw [column,List.append_assoc,number,Fin.val_succ,Function.iterate_succ_apply]
      simpa only [number,rest,split_unary] using ih (fun i => f i.succ) k

@[simp] theorem target_inst (d : Input) : target (inst d) = d.B := by
  simp [target,inst,number,List.append_assoc]

@[simp] theorem size_inst (d : Input) : size (inst d) = d.n := by
  simp [size,inst,number,List.append_assoc,rest]

theorem items (d : Input) (k : Fin d.n) :
    item 0 (inst d) k = d.X k ∧ item 1 (inst d) k = d.Y k ∧ item 2 (inst d) k = d.Z k := by
  have h : rest^[2] (inst d) = column d.X ++ (column d.Y ++ column d.Z) := by
    simp [inst,Function.iterate_succ_apply',rest,List.append_assoc]
  simp only [item,block,size_inst,h,Nat.mul_zero,Nat.mul_one,Nat.mul_two,
    Function.iterate_add_apply,Function.iterate_zero_apply,skip_column,read_item]
  simpa using read_item d.Z [] k

variable {x : Code → Code} {i j k : Code → ℕ}

theorem size_program (hx : Reusable x) : RN (fun s => size (x s)) :=
  (RN.const 1).lookup hx

theorem item_program (t : ℕ) (hx : Reusable x) (hi : RN i) :
    RN (fun s => item t (x s) (i s)) :=
  hi.lookup (((size_program hx).mul (.const t)).seek ((RN.const 2).seek hx))

/-- Count initial prefixes with no hit. For a missing hit the result is n. -/
def first (n : ℕ) (f : ℕ → ℕ) := total n (fun i => 1 - total (i+1) f)

theorem first_eq {n : ℕ} {f : ℕ → ℕ} (p : Fin n)
    (hit : f p.val ≠ 0) (least : ∀ t : Fin n, f t.val ≠ 0 → p ≤ t) :
    first n f = p.val := by
  have step (t : Fin n) : 1 - total (t.val+1) f = if t < p then 1 else 0 := by
    split
    next h =>
      have he : total (t.val+1) f = 0 := by
        apply Check.total_zero.mpr
        intro a
        by_contra hn
        have : p.val ≤ a.val := least ⟨a.val,by omega⟩ hn
        omega
      rw [he,Nat.sub_zero]
    next h =>
      have he : total (t.val+1) f ≠ 0 := fun he =>
        hit (Check.total_zero.mp he ⟨p.val,by omega⟩)
      omega
  unfold first total
  change (∑ t : Fin n, (1 - total (t.val+1) f)) = _
  simp_rw [step]
  have he : (Finset.univ.filter fun t : Fin n => t < p) = Finset.Iio p := by
    ext; simp
  simp [Finset.sum_boole,he]

theorem first_program {f : Code → ℕ → ℕ} (hi : RN i)
    (hf : RN (fun s => f (rest s) (splitTime s).1)) :
    RN (fun s => first (i s) (f s)) := by
  unfold first
  refine sum_program hi _ ?_
  refine RN.sub (.const 1) (sum_program (counter.add (.const 1)) _ ?_)
  have ht := Reusable.tailCode.comp Reusable.tailCode
  apply Reusable.congr ((Reusable.time counter ht).comp hf)
  intro s
  simp [rest]

def eligible (s : Code) (j k : ℕ) :=
  1 - total (size s) (fun i => eqBit (item 0 s i + item 1 s j + item 2 s k) (target s))

def candidates (s : Code) (j : ℕ) := total (size s) (eligible s j)
def pickY (s : Code) := first (size s) (candidates s)
def pickZ (s : Code) := first (size s) (eligible s (pickY s))

theorem eligible_program (hx : Reusable x) (hj : RN j) (hk : RN k) :
    RN (fun s => eligible (x s) (j s) (k s)) := by
  unfold eligible
  refine RN.sub (.const 1) (sum_program (size_program hx) _ ?_)
  have ht := Reusable.tailCode.comp hx
  exact eqRN (((item_program 0 ht counter).add
    (item_program 1 ht (liftRN hj))).add (item_program 2 ht (liftRN hk)))
    ((RN.const 0).lookup ht)

theorem candidates_program (hx : Reusable x) (hj : RN j) :
    RN (fun s => candidates (x s) (j s)) := by
  unfold candidates
  refine sum_program (size_program hx) _ ?_
  exact eligible_program (Reusable.tailCode.comp hx) (liftRN hj) counter

theorem pickY_program : RN pickY :=
  first_program (f := candidates) (size_program Reusable.self)
    (candidates_program Reusable.tailCode counter)

theorem pickZ_program : RN pickZ :=
  first_program (f := fun s => eligible s (pickY s)) (size_program Reusable.self)
    (eligible_program Reusable.tailCode (liftRN pickY_program) counter)

theorem eligible_iff (d : Input) (u v : Fin d.n) :
    eligible (inst d) u v ≠ 0 ↔ MatchingTransport.bad d u v := by
  rw [eligible,size_inst]
  rw [show ∀ n : ℕ, 1 - n ≠ 0 ↔ n = 0 from fun n => by omega,Check.total_zero]
  unfold MatchingTransport.bad
  apply forall_congr'
  intro t
  rw [(items d t).1,(items d u).2.1,(items d v).2.2,target_inst,Check.bit_eq]
  split <;> simp_all

theorem candidates_iff (d : Input) (u : Fin d.n) :
    candidates (inst d) u ≠ 0 ↔ ∃ v, MatchingTransport.bad d u v := by
  simp only [candidates,size_inst,Ne,Check.total_zero,not_forall,eligible_iff]

theorem pickY_inst (d : Input) (h : d.Ready) :
    pickY (inst d) = (MatchingTransport.search d h).val.1.val := by
  rw [pickY,size_inst]
  apply first_eq
  · exact (candidates_iff _ _).mpr ⟨_,(MatchingTransport.search d h).property⟩
  intro t ht
  have e := (candidates_iff d t).mp ht
  unfold MatchingTransport.search
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t,e⟩)

theorem pickZ_inst (d : Input) (h : d.Ready) :
    pickZ (inst d) = (MatchingTransport.search d h).val.2.val := by
  rw [pickZ,size_inst,pickY_inst d h]
  apply first_eq
  · exact (eligible_iff _ _ _).mpr (MatchingTransport.search d h).property
  intro t ht
  have e := (eligible_iff d (MatchingTransport.search d h).val.1 t).mp ht
  unfold MatchingTransport.search
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t,e⟩)

/-- Arithmetic form of the transposition, also valid for equal endpoints. -/
def exchange (a b i : ℕ) :=
  eqBit i a * b + (1 - eqBit i a) * (eqBit i b * a + (1 - eqBit i b) * i)

theorem exchange_program (hi : RN i) (hj : RN j) (hk : RN k) :
    RN (fun s => exchange (i s) (j s) (k s)) := by
  have a := eqRN hk hi
  have b := eqRN hk hj
  exact (a.mul hj).add (((RN.const 1).sub a).mul
    ((b.mul hi).add (((RN.const 1).sub b).mul hk)))

theorem exchange_fin {n : ℕ} (a b t : Fin n) :
    exchange a b t = (Equiv.swap a b t).val := by
  by_cases ha : t = a
  · subst t; simp [exchange,Check.bit_eq]
  by_cases hb : t = b
  · subst t; simp [exchange,Check.bit_eq,Fin.val_inj,ha]
  simp [exchange,Check.bit_eq,Fin.val_inj,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

def permY (s : Code) := exchange (size s - 1) (pickY s)
def permZ (s : Code) := exchange 0 (pickZ s)

theorem permY_program : Check.Vec permY := by
  intro x k hx hk
  exact exchange_program ((size_program hx).sub (.const 1)) (hx.comp pickY_program) hk

theorem permZ_program : Check.Vec permZ := by
  intro x k hx hk
  exact exchange_program (.const 0) (hx.comp pickZ_program) hk

theorem permY_inst (d : Input) (h : d.Ready) (t : Fin d.n) :
    permY (inst d) t = (MatchingTransport.p d h t).val := by
  rw [permY,size_inst,pickY_inst d h,MatchingTransport.p,← exchange_fin]

theorem permZ_inst (d : Input) (h : d.Ready) (t : Fin d.n) :
    permZ (inst d) t = (MatchingTransport.q d h t).val := by
  rw [permZ,pickZ_inst d h,MatchingTransport.q,← exchange_fin]

open Matching
open MatchingTransport (data)

def scale (s : Code) := 4 * target s + 1
def rowSum (s : Code) (i : ℕ) := 3 * scale s + target s - item 0 s i

def ltBit (a b : ℕ) := 1 - (a+1-b)
theorem ltBit_eq (a b : ℕ) : ltBit a b = if a < b then 1 else 0 := by
  unfold ltBit; split <;> omega

def width (s : Code) (i : ℕ) :=
  let u := ltBit i (size s)
  u * (scale s + item 1 s (permY s i)) +
    (1-u) * (2 * scale s + item 2 s (permZ s (i - size s)))

def offset (s : Code) (i : ℕ) := total i (width s)
def duration (s : Code) := offset s (size s + size s)

theorem target_program (hx : Reusable x) : RN (fun s => target (x s)) :=
  (RN.const 0).lookup hx

theorem scale_program (hx : Reusable x) : RN (fun s => scale (x s)) :=
  ((RN.const 4).mul (target_program hx)).add (.const 1)

theorem rowSum_program : Check.Vec rowSum := by
  intro x k hx hk
  exact (((RN.const 3).mul (scale_program hx)).add (target_program hx)).sub
    (item_program 0 hx hk)

theorem lt_program (hi : RN i) (hj : RN j) : RN (fun s => ltBit (i s) (j s)) :=
  (RN.const 1).sub ((hi.add (.const 1)).sub hj)

theorem width_program : Check.Vec width := by
  intro x k hx hk
  have u := lt_program hk (size_program hx)
  have m := scale_program hx
  have a := item_program 1 hx (permY_program hx hk)
  have b := item_program 2 hx (permZ_program hx (hk.sub (size_program hx)))
  exact (u.mul (m.add a)).add (((RN.const 1).sub u).mul (((RN.const 2).mul m).add b))

theorem offset_program : Check.Vec offset := by
  intro x k hx hk
  exact sum_program hk (fun s => width (x s))
    (width_program (Reusable.tailCode.comp hx) counter)

theorem duration_program (hx : Reusable x) : RN (fun s => duration (x s)) :=
  offset_program hx ((size_program hx).add (size_program hx))

variable (d : Input) (h : d.Ready)

theorem scale_inst : scale (inst d) = d.M := by rw [scale,target_inst]; rfl

theorem rowSum_inst (a : Fin d.n) :
    rowSum (inst d) a = (data d h).target a := by
  rw [rowSum,scale_inst,target_inst,(items d a).1]
  rfl

theorem width_inst (a : Fin (d.n + d.n)) :
    width (inst d) a = (data d h).size a := by
  induction a using Fin.addCases with
  | left a =>
    change width (inst d) a = (data d h).size (lo a)
    simp only [width,size_inst,ltBit_eq,ite_eq_left a.isLt,one_mul,Nat.sub_self,
      zero_mul,Nat.add_zero,scale_inst,permY_inst d h,(items d _).2.1,Data.size_lo]
    rfl
  | right a =>
    change width (inst d) (d.n + a.val) = (data d h).size (hi a)
    simp only [width,size_inst,ltBit_eq,ite_eq_right (show ¬ d.n+a.val < d.n by omega),
      zero_mul,Nat.sub_zero,one_mul,Nat.zero_add,Nat.add_sub_cancel_left,scale_inst,
      permZ_inst d h,(items d _).2.2,Data.size_hi]
    rfl

theorem offset_inst (a : Fin (d.n + d.n)) :
    offset (inst d) a = Data.startAt (data d h).size a := by
  rw [Data.start_eq,offset,total]
  apply Finset.sum_congr rfl
  intro i _
  exact width_inst d h (Fin.castLE a.isLt.le i)

theorem duration_inst : duration (inst d) = ∑ a, (data d h).size a := by
  rw [duration,size_inst,offset,total]
  exact Finset.sum_congr rfl (fun a _ => width_inst d h a)

/-- Find the first block whose exclusive end is beyond the requested column.
The search stops after the declared number of blocks on every input. -/
def locate (s : Code) (t : ℕ) :=
  first (size s + size s) (fun a => ltBit t (offset s a + width s a))

def overlap (s : Code) (t : ℕ) := eqBit (locate s t) (locate s (t+1))

theorem locate_program : Check.Vec locate := by
  intro x k hx hk
  have ht := Reusable.tailCode.comp hx
  unfold locate
  refine first_program ((size_program hx).add (size_program hx)) ?_
  exact lt_program (liftRN hk) ((offset_program ht counter).add (width_program ht counter))

theorem overlap_program : Check.Vec overlap := by
  intro x k hx hk
  exact eqRN (locate_program hx hk) (locate_program hx (hk.add (.const 1)))

theorem position (a : Fin (d.n+d.n)) (b : Fin ((data d h).size a)) :
    (finSigmaFinEquiv (n := (data d h).size) ⟨a,b⟩).val =
      offset (inst d) a + b.val := by
  rw [finSigmaFinEquiv_apply,offset_inst d h,Data.start_eq]

theorem locate_inst (t : Fin (∑ a, (data d h).size a)) :
    locate (inst d) t = ((data d h).blocks.block t).val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finSigmaFinEquiv.surjective t
  rw [locate,size_inst]
  simp only [Data.blocks,Data.layout,Equiv.symm_apply_apply]
  apply first_eq
  · rw [position d h,width_inst d h,ltBit_eq]
    split <;> omega
  intro j hj
  by_contra! hja
  let z : Fin ((data d h).size j) :=
    ⟨(data d h).size j - 1,by have := (data d h).positive j; omega⟩
  have before := Data.precedes (data d h).size ⟨j,z⟩ ⟨a,b⟩ hja
  rw [Fin.lt_def,position d h,position d h] at before
  rw [position d h,width_inst d h,ltBit_eq] at hj
  have hz : z.val = (data d h).size j - 1 := rfl
  split at hj <;> omega

theorem overlap_inst (t : Boundary (∑ a, (data d h).size a)) :
    overlap (inst d) t = (data d h).output.d t := by
  change eqBit (locate (inst d) (left t).val) (locate (inst d) (right t).val) = _
  rw [locate_inst d h,locate_inst d h,Check.bit_eq]
  simp only [Fin.val_inj,Data.output,Data.margins]

theorem bits_program (hi : RN i) : Reusable (fun s => (i s).bits) := by
  have step : Reusable increment := Reusable.scan carry
  have loop := step.fold (L := .size) (by
    intro s k hk
    have len (l : ℕ) : (increment^[l] (splitTime s).2).length ≤ (splitTime s).2.length+l := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Function.iterate_succ_apply']
        exact (scan_length carry true _).trans (Nat.add_le_add_right ih 1)
    have := split_bound s
    have hb := len k
    change _ ≤ s.length
    omega)
  apply ((Reusable.time hi (Reusable.const [])).comp loop).congr
  intro s
  rw [fold_timed]
  generalize i s = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,PanelCodec.Fast.increment_bits]

theorem field_program {f : Code → Code} (hi : RN i) (hf : Reusable f) :
    Reusable (fun s => PanelCodec.field (i s) (f s)) :=
  (bits_program hi).pairCode hf

def fields (v : Code → ℕ → ℕ) (s : Code) (n : ℕ) :=
  Collect.collect (fun x a => PanelCodec.field (v x a) []) s n

theorem fields_program {v : Code → ℕ → ℕ} (hv : Check.Vec v) (hi : RN i) :
    Reusable (fun s => fields v s (i s)) :=
  Collect.reusable (e := fun x a => PanelCodec.field (v x a) [])
    (field_program (hv Reusable.tailCode counter) (Reusable.const [])) hi

theorem fields_eq (v : Code → ℕ → ℕ) (s : Code) {n : ℕ} (f : Fin n → ℕ)
    (e : ∀ a : Fin n, v s a = f a) (r : Code) :
    fields v s n ++ r = PanelCodec.array f r := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    unfold fields
    rw [collect_front,List.append_assoc,PanelCodec.field_append,List.nil_append,
      PanelCodec.array,← e 0]
    exact congrArg (PanelCodec.field (v s 0))
      (ih (fun x k => v x (k+1)) (Fin.tail f) (fun k => e k.succ))

def panelCode (s : Code) :=
  PanelCodec.field (size s) (PanelCodec.field (duration s)
    (fields rowSum s (size s) ++ (fields (fun _ _ => 1) s (duration s) ++
      fields overlap s (duration s - 1))))

theorem panel_program : Reusable panelCode := by
  have n := size_program Reusable.self
  have t := duration_program Reusable.self
  have ones : Check.Vec (fun _ _ => 1) := fun _ _ => RN.const 1
  exact field_program n (field_program t ((fields_program rowSum_program n).append
    ((fields_program ones t).append (fields_program overlap_program (t.sub (.const 1))))))

theorem panel_inst :
    panelCode (inst d) = PanelCodec.encode (data d h).output := by
  rw [panelCode,size_inst,duration_inst d h,
    fields_eq rowSum _ (data d h).target (rowSum_inst d h),
    fields_eq (fun _ _ => 1) _ (fun _ => 1) (fun _ => rfl)]
  have e := fields_eq overlap (inst d) (data d h).output.d (overlap_inst d h) []
  rw [List.append_nil] at e
  rw [e]
  rfl

open StrongMatching StandardClasses

noncomputable def asProgram {f : Code → Code} (hf : Reusable f) : Program standard :=
  ⟨f,hf.toPoly.choose,hf.toPoly.choose,hf.toPoly.choose_spec.length,hf.toPoly.choose_spec⟩

variable {S : Code → Type} {g : Spec S} {src : WitnessCode S}

noncomputable def panel_build (c : Cost standard g src inst witness) :
    Hardness.Build standard PanelCodec.parse g :=
  Hardness.ofCost c (asProgram panel_program) (by
    intro x
    change ∃ hn ht, PanelCodec.parse (panelCode (inst (g.out x))) =
      some ⟨_,_,Hardness.Fiber.output g x,hn,ht⟩
    rw [panel_inst _ (g.ready x)]
    exact ⟨_,_,PanelCodec.parse_encode _⟩)

noncomputable def panel_reduction (c : Cost standard g src inst witness) :
    Reduction standard (Hardness.number S) (PanelVerifier.count PanelCodec.parse) :=
  Hardness.reduce (panel_build c)

noncomputable def triangle_reduction :
    Reduction standard (Hardness.number TriangleCode.Part) (PanelVerifier.count PanelCodec.parse) :=
  panel_reduction numeric_cost

namespace Forward

def rowAt (s : Code) (k : ℕ) :=
  first (size s) (fun a => ltBit k ((a+1)*duration s))

def colAt (s : Code) (k : ℕ) := k - rowAt s k * duration s

theorem rowAt_program : Check.Vec rowAt := by
  intro x k hx hk
  unfold rowAt
  refine first_program (size_program hx) ?_
  exact lt_program (liftRN hk) ((counter.add (.const 1)).mul
    (duration_program (Reusable.tailCode.comp hx)))

theorem colAt_program : Check.Vec colAt := by
  intro x k hx hk
  exact hk.sub ((rowAt_program hx hk).mul (duration_program hx))

theorem position_eq {n T : ℕ} (a : Fin n) (t : Fin T) :
    (finProdFinEquiv (a,t)).val = a.val*T+t.val := by
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem row_col {s : Code} (a : Fin (size s)) (t : Fin (duration s)) :
    rowAt s (a.val*duration s+t.val) = a.val ∧
    colAt s (a.val*duration s+t.val) = t.val := by
  have e : rowAt s (a.val*duration s+t.val) = a.val := by
    apply first_eq
    · rw [ltBit_eq,Nat.succ_mul]; split <;> omega
    intro u hu
    by_contra! hlt
    have := Nat.mul_le_mul_right (duration s) (show u.val+1 ≤ a.val from hlt)
    rw [ltBit_eq] at hu
    split at hu <;> omega
  exact ⟨e,by simp [colAt,e]⟩

def pick (s : Code) (i k : ℕ) := number (2*i+k) (skip s)

theorem pick_program (u : ℕ) (hx : Reusable x) (hi : RN i) :
    RN (fun s => pick (x s) (i s) u) :=
  (((RN.const 2).mul hi).add (.const u)).lookup (hx.comp Reusable.second)

def hits (s : Code) (k : ℕ) :=
  let r := fstCode s
  let a := rowAt r k
  let b := locate r (colAt r k)
  eqBit b (permY r (pick s a 0)) + eqBit b (size r + permZ r (pick s a 1))

theorem hits_program : Check.Vec hits := by
  intro x k hx hk
  have hr := hx.comp Reusable.first
  have ha := rowAt_program hr hk
  have hb := locate_program hr (colAt_program hr hk)
  exact (eqRN hb (permY_program hr (pick_program 0 hx ha))).add
    (eqRN hb ((size_program hr).add (permZ_program hr (pick_program 1 hx ha))))

def pixel (s : Code) (k : ℕ) := [decide (hits s k ≠ 0)]

theorem pixel_program : Reusable (fun s => pixel (rest s) (splitTime s).1) := by
  have bits := hits_program Reusable.tailCode counter
  apply ((Reusable.append bits (Reusable.const [false])).comp
    (Reusable.ofClean first_clean)).congr
  intro s
  unfold pixel
  cases e : hits (rest s) (splitTime s).1 <;> simp [e,clock,List.replicate_succ]

def pixels (s : Code) :=
  Collect.collect pixel s (size (fstCode s) * duration (fstCode s))

def send (s : Code) := pair (panelCode (fstCode s)) (pixels s)

theorem reusable : Reusable send :=
  (Reusable.first.comp panel_program).pairCode
    (Collect.reusable (e := pixel) pixel_program
      ((size_program Reusable.first).mul (duration_program Reusable.first)))

theorem collect_bits (v : Code → ℕ → Code) (s : Code) {n : ℕ} (f : Fin n → Bool)
    (e : ∀ a : Fin n, v s a = [f a]) :
    Collect.collect v s n = List.ofFn f := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [collect_front,List.ofFn_succ,← show [f 0] ++ List.ofFn (fun i : Fin n => f i.succ) =
      f 0 :: List.ofFn (fun i : Fin n => f i.succ) from rfl,show v s 0 = [f 0] from e 0]
    exact congrArg (List.append [f 0]) (ih (fun x k => v x (k+1))
      (fun i => f i.succ) (fun i => e i.succ))

theorem witness_pair (p : d.Sol) :
    witness d p = pair (inst d) (TriangleCode.rows fun i => (p.val.1 i,p.val.2 i)) :=
  pair_eq _ _

theorem picks (p : d.Sol) (a : Fin d.n) :
    pick (witness d p) a 0 = (p.val.1 a).val ∧
    pick (witness d p) a 1 = (p.val.2 a).val := by
  simp only [pick,witness_pair,snd_pair,Nat.add_zero]
  simpa only [List.append_nil] using
    lookup_rows (fun i => (p.val.1 i,p.val.2 i)) [] a

theorem pixel_spec (p : d.Sol) (a : Fin d.n) (t : Fin (∑ j, (data d h).size j)) :
    pixel (witness d p) (finProdFinEquiv (a,t)).val =
      [MatchingTransport.send d h p a t] := by
  have he : fstCode (witness d p) = inst d := by rw [witness_pair,fst_pair]
  let u : Fin (size (inst d)) := ⟨a.val,by rw [size_inst]; exact a.isLt⟩
  let v : Fin (duration (inst d)) := ⟨t.val,by rw [duration_inst d h]; exact t.isLt⟩
  have rc := row_col (s := inst d) u v
  simp only [u,v,duration_inst d h] at rc
  simp only [pixel,hits,he,position_eq,rc.1,rc.2,locate_inst d h,(picks d p a).1,
    (picks d p a).2,permY_inst d h,permZ_inst d h,size_inst,Check.bit_eq]
  let b := (data d h).blocks.block t
  change [decide ((if b.val = (MatchingTransport.p d h (p.val.1 a)).val then 1 else 0) +
    (if b.val = d.n + (MatchingTransport.q d h (p.val.2 a)).val then 1 else 0) ≠ 0)] =
    [decide (b = lo ((MatchingTransport.p d h).symm (p.val.1 a)) ∨
      b = hi ((MatchingTransport.q d h).symm (p.val.2 a)))]
  simp only [MatchingTransport.p,MatchingTransport.q,Equiv.symm_swap,Fin.ext_iff,lo,hi,
    Fin.val_castAdd,Fin.val_natAdd]
  have test (A B : Prop) [Decidable A] [Decidable B] :
      [decide ((if A then 1 else 0) + (if B then 1 else 0) ≠ 0)] =
        [decide (A ∨ B)] := by by_cases a : A <;> by_cases b : B <;> simp [a,b]
  exact test _ _

theorem send_eq (p : d.Sol) :
    send (witness d p) =
      PanelCodec.observation (data d h).output (MatchingTransport.send d h p) := by
  have he : fstCode (witness d p) = inst d := by rw [witness_pair,fst_pair]
  rw [send,pixels,he,size_inst,duration_inst d h,panel_inst d h,PanelCodec.observation]
  apply congrArg (pair _)
  unfold PanelCodec.panel
  apply collect_bits
  intro a
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [pixel_spec d h]
  exact congrArg (fun b => [b]) (congrFun (congrFun
    ((PanelVerifier.rows _ _).apply_symm_apply (MatchingTransport.send d h p)) i) t).symm

end Forward

noncomputable def send_program : Program standard := asProgram Forward.reusable

theorem known_program (c : Cost standard g src inst witness) :
    ∃ p : Program standard, ∀ x a, p.run (src x a) =
      PanelCodec.observation (Hardness.Fiber.output g x) (Hardness.Fiber.forward g x a).val :=
  Hardness.known_program c send_program
    (fun x P => PanelCodec.observation (Hardness.Fiber.output g x) P.val)
    (fun x a => Forward.send_eq _ (g.ready x) (g.forward x a))

namespace Inverse

/-- The inverse is supplied with the numerical instance and the panel.
It does not have to reconstruct a numerical instance from its margins. -/
def readBit (s : Code) (i : ℕ) := (splitTime (s.drop i)).1

theorem readBit_program : Check.Vec readBit := by
  intro x k hx hk
  have h := ((Reusable.time hk hx).comp Reusable.second).comp Reusable.headCount
  apply h.congr
  intro s; simp [readBit,skip]

theorem readBit_iff (s : Code) (a : ℕ) : readBit s a ≠ 0 ↔ s.getD a false = true := by
  induction a generalizing s with
  | zero =>
    rcases s with _|⟨b,s⟩
    · simp [readBit,splitTime,List.getD]
    · cases b <;> simp [readBit,splitTime,List.getD]
  | succ a ih =>
    cases s with
    | nil => simp [readBit,splitTime,List.getD]
    | cons b s => simpa [readBit,List.getD] using ih s

def sample (s : Code) (i j : ℕ) :=
  readBit (skip s) (offset (fstCode s) j + duration (fstCode s)*i)

def yHit (s : Code) (i j : ℕ) := sample s i (permY (fstCode s) j)
def zHit (s : Code) (i j : ℕ) := sample s i (size (fstCode s) + permZ (fstCode s) j)

def find (f : Code → ℕ → ℕ → ℕ) (s : Code) (i : ℕ) :=
  first (size (fstCode s)) (f s i)

def emit (s : Code) (i : ℕ) :=
  TriangleCode.unary (find yHit s i) ++ TriangleCode.unary (find zHit s i)

def scan (s : Code) := pair (fstCode s) (Collect.collect emit s (size (fstCode s)))

theorem sample_program (hx : Reusable x) (hi : RN i) (hj : RN j) :
    RN (fun s => sample (x s) (i s) (j s)) := by
  have hf := hx.comp Reusable.first
  exact readBit_program (hx.comp Reusable.second)
    ((offset_program hf hj).add ((duration_program hf).mul hi))

theorem reusable : Reusable scan := by
  have hn := size_program Reusable.first
  have ht := Reusable.tailCode.comp Reusable.tailCode
  have hf := ht.comp Reusable.first
  have a : RN (fun s => find yHit (rest s) (splitTime s).1) :=
    first_program (f := fun s => yHit (rest s) (splitTime s).1) (liftRN hn)
      (sample_program ht (liftRN counter) (permY_program hf counter))
  have b : RN (fun s => find zHit (rest s) (splitTime s).1) :=
    first_program (f := fun s => zHit (rest s) (splitTime s).1) (liftRN hn)
      (sample_program ht (liftRN counter)
        ((size_program hf).add (permZ_program hf counter)))
  exact Reusable.first.pairCode (Collect.reusable (e := emit) (a.field.append b.field) hn)

variable (P : Panel d.n (∑ j, (data d h).size j))

theorem sample_iff (a : Fin d.n) (b : Fin (d.n+d.n)) :
    sample (pair (inst d) (PanelCodec.panel P)) a b ≠ 0 ↔
      MatchingTransport.sample (data d h) P a b = true := by
  rw [sample,snd_pair,fst_pair,duration_inst d h,readBit_iff]
  let t := finSigmaFinEquiv (n := (data d h).size) ⟨b,⟨0,(data d h).positive b⟩⟩
  have he : t.val = offset (inst d) b := position d h b ⟨0,_⟩
  rw [← he]
  change PanelCodec.Fast.matrixOf _ _ (PanelCodec.panel P) a t = true ↔ P a t = true
  rw [PanelCodec.Fast.matrix_panel]

variable (A : {P // realizes P (data d h).output})

theorem recover (a : Fin d.n) :
    let s := pair (inst d) (PanelCodec.panel A.val)
    let sol := (MatchingTransport.transport d h).symm A
    find yHit s a = (sol.val.1 a).val ∧ find zHit s a = (sol.val.2 a).val := by
  let s := pair (inst d) (PanelCodec.panel A.val)
  let sol := (MatchingTransport.transport d h).symm A
  have hy (b : Fin d.n) : yHit s a b ≠ 0 ↔ b = sol.val.1 a := by
    have eq := congrArg Prod.fst (MatchingTransport.scan_inverse d h A a)
    have e : b ∈ (MatchingTransport.scan d h A.val a).1 ↔ b = sol.val.1 a := by
      rw [eq]; exact Finset.mem_singleton
    simp only [MatchingTransport.scan,Finset.mem_filter,Finset.mem_univ,true_and] at e
    unfold yHit s
    rw [fst_pair,permY_inst d h]
    have u := sample_iff d h A.val a (lo ((MatchingTransport.p d h).symm b))
    exact u.trans e
  have hz (b : Fin d.n) : zHit s a b ≠ 0 ↔ b = sol.val.2 a := by
    have eq := congrArg Prod.snd (MatchingTransport.scan_inverse d h A a)
    have e : b ∈ (MatchingTransport.scan d h A.val a).2 ↔ b = sol.val.2 a := by
      rw [eq]; exact Finset.mem_singleton
    simp only [MatchingTransport.scan,Finset.mem_filter,Finset.mem_univ,true_and] at e
    unfold zHit s
    rw [fst_pair,size_inst,permZ_inst d h]
    have u := sample_iff d h A.val a (hi ((MatchingTransport.q d h).symm b))
    exact u.trans e
  simp only [find,fst_pair,size_inst]
  exact ⟨first_eq _ ((hy _).mpr rfl) (fun b e => ((hy b).mp e).ge),
    first_eq _ ((hz _).mpr rfl) (fun b e => ((hz b).mp e).ge)⟩

theorem collect_rows {n : ℕ} (r : TriangleCode.Rows n n n) (s : Code)
    (he : ∀ i : Fin n, emit s i =
      TriangleCode.unary (r i).1 ++ TriangleCode.unary (r i).2) :
    Collect.collect emit s n = TriangleCode.rows r := by
  have aux {k : ℕ} (v : Code → ℕ → Code) (f : TriangleCode.Rows n n k)
      (e : ∀ i : Fin k, v s i =
        TriangleCode.unary (f i).1 ++ TriangleCode.unary (f i).2) :
      Collect.collect v s k = TriangleCode.rows f := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [collect_front,TriangleCode.rows]
      exact congrArg₂ List.append (e 0)
        (ih (fun x j => v x (j+1)) (Fin.tail f) (fun i => e i.succ))
  exact aux emit r he

theorem scan_eq :
    scan (pair (inst d) (PanelCodec.panel A.val)) =
      witness d ((MatchingTransport.transport d h).symm A) := by
  rw [scan,fst_pair,size_inst,Forward.witness_pair]
  apply congrArg (pair _)
  apply collect_rows
  intro a
  exact congrArg₂ List.append (congrArg TriangleCode.unary (recover d h A a).1)
    (congrArg TriangleCode.unary (recover d h A a).2)

end Inverse

noncomputable def scan_program : Program standard := asProgram Inverse.reusable


theorem send_program_eq (p : d.Sol) :
    send_program.run (witness d p) =
      PanelCodec.observation (data d h).output (MatchingTransport.send d h p) :=
  Forward.send_eq d h p

theorem scan_program_eq (A : {P // realizes P (data d h).output}) :
    scan_program.run (pair (inst d) (PanelCodec.panel A.val)) =
      witness d ((MatchingTransport.transport d h).symm A) :=
  Inverse.scan_eq d h A

/-- Keep the numeric input for the inverse pass. The second component of
the observation is exactly the row-major panel. -/
theorem scan_send (h : d.Ready) (p : d.Sol) :
    scan_program.run (pair (inst d) (skip (send_program.run (witness d p)))) = witness d p := by
  rw [send_program_eq d h,PanelCodec.observation,snd_pair]
  have e := scan_program_eq d h (MatchingTransport.transport d h p)
  rw [Equiv.symm_apply_apply] at e
  exact e


/-- All dimensions are bounded on malformed words as well. The loop clocks
use unary fields and never expand an unrestricted binary target. -/
theorem expansion_bound :
    ∃ p : Poly, ∀ s, size s + duration s + size s * duration s ≤ p.eval s.length := by
  have n := size_program Reusable.self
  have t := duration_program Reusable.self
  obtain ⟨p,hp⟩ := Reusable.toPoly ((n.add t).add (n.mul t))
  exact ⟨p,fun s => by simpa [clock] using hp.length s⟩

end TemporalFiber.PanelProgram
