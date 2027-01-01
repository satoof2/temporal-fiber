module
public import TemporalFiber.Matching
public import Mathlib.Data.Finset.Max
public import TemporalFiber.MatchingBounds
public import TemporalFiber.PanelVerifier

@[expose] public section
namespace TemporalFiber.MatchingTransport
open Matching MatchingBounds ComplexityClasses PanelVerifier
variable {n T : ℕ}

private theorem ordered_labels (d : Data n) (L : Blocks.Layout T (n+n))
    (s t : Fin T) (h : s ≤ t) :
    label (d.margins L) s = label (d.margins L) t ↔ L.block s = L.block t := by
  rw [same_block _ h]
  constructor
  · intro e
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      by_cases a : s = t
      · rw [a]
      let j : Boundary T := ⟨t.val-1,by omega⟩
      have er : right j = t := Fin.ext (by simp [right,j]; omega)
      have el : s ≤ left j := by change s.val ≤ t.val-1; omega
      have lt : left j < t := by change t.val-1 < t.val; omega
      have eq := e j el lt
      simp [Data.margins,er] at eq
      exact (ih _ lt el (fun k hk h' => e k hk (lt_trans h' lt))).trans eq
  · intro e j a b
    have g : L.block (left j) = L.block (right j) := by
      apply le_antisymm (L.mono (by simp [left,right]))
      exact (L.mono (show right j ≤ t from b)).trans
        (e.symm.le.trans (L.mono a))
    simp [Data.margins,g]

theorem label_iff (d : Data n) (L : Blocks.Layout T (n+n)) (s t : Fin T) :
    label (d.margins L) s = label (d.margins L) t ↔ L.block s = L.block t := by
  rcases le_total s t with h|h
  · exact ordered_labels d L s t h
  · rw [eq_comm, ordered_labels d L t s h, eq_comm]

theorem restricted (d : Data n) (hx : Function.Injective d.X)
    (hy : Function.Injective d.Y) (hz : Function.Injective d.Z) :
    Restricted d.output := by
  have he (s t) : label d.output s = label d.output t ↔ d.blocks.block s = d.blocks.block t :=
    label_iff d d.blocks s t
  have hl (t) : len d.output (label d.output t) = d.size (d.blocks.block t) := by
    have H : Blocks.len d.blocks = d.size := Data.layout_len _ _
    simpa only [len, Blocks.len, he] using congrFun H (d.blocks.block t)
  refine ⟨fun _ => rfl, ?_,d.target_pos,d.target_injective hx,?_,?_,?_⟩
  · intro j
    simp [Data.output,Data.margins]
    split <;> decide
  · let f := fun i => label d.output (d.blocks.onto i).choose
    have hf (i) : d.blocks.block (d.blocks.onto i).choose = i := (d.blocks.onto i).choose_spec
    have inj : Function.Injective f := by
      intro i j e
      simpa only [hf] using (he _ _).mp e
    have eq : labels d.output = Finset.univ.image f := by
      ext b
      simp only [labels,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨_,(he _ _).mpr (hf (d.blocks.block t))⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,rfl⟩
    rw [eq, Finset.card_image_of_injective _ inj, Finset.card_univ,Fintype.card_fin,two_mul]
  · intro a ha b hb e
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hl,hl] at e
    exact (he s t).mpr (d.size_injective hy hz e)
  · intro b hb i
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hl]
    exact d.shorter _ _


variable (D : Input)
theorem injective (hv : D.Valid) : Function.Injective D.X ∧
    Function.Injective D.Y ∧ Function.Injective D.Z := by
  refine ⟨?_,?_,?_⟩
  all_goals intro i j e
  · exact congrArg Prod.snd (hv.2 (a₁ := (0,i)) (a₂ := (0,j)) e)
  · exact congrArg Prod.snd (hv.2 (a₁ := (1,i)) (a₂ := (1,j)) e)
  · exact congrArg Prod.snd (hv.2 (a₁ := (2,i)) (a₂ := (2,j)) e)

def bad (j k : Fin D.n) := ∀ i, D.X i + D.Y j + D.Z k ≠ D.B

instance (j k : Fin D.n) : Decidable (bad D j k) := by unfold bad; infer_instance

/-- Row-major search among n² candidate pairs. -/
def search (h : D.Ready) : {p : Fin D.n × Fin D.n // bad D p.1 p.2} := by
  let s := Finset.univ.filter fun j => ∃ k, bad D j k
  have hs : s.Nonempty := by
    obtain ⟨j,k,e⟩ := forbidden D.X D.Y D.Z D.B h.2.1 (injective D h.1).2.1 (injective D h.1).2.2
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,e⟩⟩
  let j := s.min' hs
  let t := Finset.univ.filter (bad D j)
  have ht : t.Nonempty := by
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp (s.min'_mem hs)).2
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  exact ⟨(j,t.min' ht),(Finset.mem_filter.mp (t.min'_mem ht)).2⟩

def p (h : D.Ready) := Equiv.swap (⟨D.n-1,by have := h.2.1; omega⟩ : Fin D.n) (search D h).val.1
def q (h : D.Ready) := Equiv.swap (⟨0,by have := h.2.1; omega⟩ : Fin D.n) (search D h).val.2

theorem join (h : D.Ready) (i j k : Fin D.n) (a : j.val+1 = D.n) (b : k.val = 0) :
    D.X i + D.Y (p D h j) + D.Z (q D h k) ≠ D.B := by
  have ej : j = ⟨D.n-1,by omega⟩ := Fin.ext (by simp; omega)
  have ek : k = ⟨0,by omega⟩ := Fin.ext b
  simpa [p,q,ej,ek] using (search D h).property i

def data (h : D.Ready) :=
  Data.ordered D.X D.Y D.Z D.B (p D h) (q D h) h.2.2.2 (join D h)

def reorder (h : D.Ready) : D.Sol ≃ (data D h).Sol :=
  Data.reindex D.X D.Y D.Z D.B (p D h) (q D h) h.2.2.2 (join D h)

theorem output_ok (h : D.Ready) : Restricted (data D h).output := by
  obtain ⟨hx,hy,hz⟩ := injective D h.1
  exact restricted _ hx (hy.comp (p D h).injective) (hz.comp (q D h).injective)

noncomputable def transport (h : D.Ready) :
    D.Sol ≃ {P // realizes P (data D h).output} :=
  (reorder D h).trans (data D h).panelEquiv

def send (h : D.Ready) (s : D.Sol) := (data D h).known (reorder D h s)

theorem send_valid (h : D.Ready) (s : D.Sol) : realizes (send D h s) (data D h).output :=
  (data D h).known_valid _

theorem count (h : D.Ready) :
    Nat.card D.Sol = Nat.card {P // realizes P (data D h).output} :=
  Nat.card_congr (transport D h)

theorem length_eq (h : D.Ready) : (∑ j, (data D h).size j) = D.length := by
  rw [Data.length_eq]
  change 3*D.n*D.M + (∑ i, D.Y (p D h i)) + (∑ i, D.Z (q D h i)) = _
  rw [Equiv.sum_comp,Equiv.sum_comp]
  rfl


/-- Read the first column of each block. -/
def sample (d : Data n) (P : Panel n (∑ j, d.size j)) (i : Fin n) (j : Fin (n+n)) :=
  P i (finSigmaFinEquiv ⟨j,⟨0,d.positive j⟩⟩)

theorem sample_known (d : Data n) (s : d.Sol) (i j) :
    sample d (d.known s) i j = d.encode s i j := by
  simp [sample,Data.known,Blocks.expand,Data.blocks,Data.layout]

def scan (h : D.Ready) (P : Panel D.n (∑ j, (data D h).size j)) (i : Fin D.n) :=
  (Finset.univ.filter (fun j => sample (data D h) P i (lo ((p D h).symm j)) = true),
   Finset.univ.filter (fun j => sample (data D h) P i (hi ((q D h).symm j)) = true))

theorem scan_send (h : D.Ready) (s : D.Sol) (i : Fin D.n) :
    scan D h (send D h s) i = ({s.val.1 i},{s.val.2 i}) := by
  have el (a b : Fin D.n) : lo a = lo b ↔ a = b := by simp [lo,Fin.ext_iff]
  have er (a b : Fin D.n) : hi a = hi b ↔ a = b := by simp [hi,Fin.ext_iff]
  apply Prod.ext
  · ext j
    simp [scan,send,sample_known,Data.encode,Data.distinct,el,reorder,Data.reindex]
    exact (p D h).symm.injective.eq_iff
  · ext j
    simp [scan,send,sample_known,Data.encode,Ne.symm (Data.distinct _ _),er,reorder,Data.reindex]
    exact (q D h).symm.injective.eq_iff

theorem scan_inverse (h : D.Ready) (P : {P // realizes P (data D h).output}) (i : Fin D.n) :
    scan D h P.val i = ({((transport D h).symm P).val.1 i},
      {((transport D h).symm P).val.2 i}) := by
  obtain ⟨s,rfl⟩ := (transport D h).surjective P
  rw [Equiv.symm_apply_apply]
  exact scan_send D h s i

/-- n² candidate pairs tested against n entries, ordering and block starts,
two n by n scans and one explicit panel pass. -/
def visits (n t : ℕ) :=
  n*n*n + n*n + 8*n + 2*n*n + n*t + 2*t + 1

def capacity (r b : Poly) : Poly :=
  r.mul (((Poly.const 3).mul (((Poly.const 4).mul b).add (.const 1))).add
    ((Poly.const 2).mul b))

def scale (r b : Poly) := ((r.add b).add (capacity r b)).add (.const 1)

def time (r b : Poly) : Poly :=
  let s := scale r b
  let w := (Poly.const 32).mul (s.mul s)
  ((Poly.const 16).mul ((s.mul s).mul s)).mul (w.mul w)

theorem dimensions (h : D.Ready) {r b : Poly} {l : ℕ}
    (hr : D.n ≤ r.eval l) (hb : D.B ≤ b.eval l) :
    (∑ j, (data D h).size j) ≤ (capacity r b).eval l := by
  rw [length_eq]
  apply (D.length_lt h).le.trans
  simp only [capacity,Poly.eval,Input.M]
  exact Nat.mul_le_mul hr (by omega)

theorem visits_bound {s : ℕ} (hn : n ≤ s) (ht : T ≤ s) (hs : 1 ≤ s) :
    visits n T ≤ 16*(s*s*s) := by
  have h2 := Nat.mul_le_mul hn hn
  have h3 := Nat.mul_le_mul h2 hn
  have hnt := Nat.mul_le_mul hn ht
  have a : s ≤ s*s := by simpa using Nat.mul_le_mul_left s hs
  have b : s*s ≤ s*s*s := by simpa using Nat.mul_le_mul_left (s*s) hs
  unfold visits
  rw [Nat.mul_assoc 2 n n]
  omega

/-- Common upper bound for bit work under a quadratic slot contract. -/
theorem budget (h : D.Ready) {r b : Poly} {l : ℕ}
    (hr : D.n ≤ r.eval l) (hb : D.B ≤ b.eval l) :
    visits D.n (∑ j, (data D h).size j) * (32*((scale r b).eval l)^2)^2 ≤
      (time r b).eval l := by
  have ht := dimensions D h hr hb
  have hs : (scale r b).eval l = r.eval l + b.eval l + (capacity r b).eval l + 1 := rfl
  simp only [time,Poly.eval,sq]
  exact Nat.mul_le_mul_right _ (visits_bound (s := (scale r b).eval l)
    (by omega) (by omega) (by omega))


open scoped Classical in
theorem parsed_count (h : D.Ready) (read : Parser) (x : Code)
    (hn : D.n ≤ x.length) (ht : (∑ j, (data D h).size j) ≤ x.length)
    (he : read x = some ⟨_,_,(data D h).output,hn,ht⟩) :
    Nat.card D.Sol = PanelVerifier.count read x := by
  rw [PanelVerifier.count, he]
  change Nat.card D.Sol = Fintype.card (solutions (data D h).output)
  rw [← Nat.card_eq_fintype_card, count D h]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => (and_iff_right (output_ok D h)).symm))

/-- The concrete parser and machine implementation of the array passes are external. -/
def reduction (model : Model) (read : Parser) (R : Code → Input)
    (ok : ∀ x, (R x).Ready) (build : Code → Code) (r b : Poly)
    (impl : model.map build (time r b)) (out : ∀ x, (build x).length ≤ (time r b).eval x.length)
    (parse : ∀ x, ∃ hn ht, read (build x) =
      some ⟨_,_,(data (R x) (ok x)).output,hn,ht⟩) :
    Reduction model (fun x => Nat.card (R x).Sol) (PanelVerifier.count read) where
  f := build
  len := time r b
  time := time r b
  bound := out
  program := impl
  preserves x := by
    obtain ⟨hn,ht,e⟩ := parse x
    exact parsed_count _ (ok x) _ _ hn ht e

theorem scalar_width (h : D.Ready) {r b : Poly} {l : ℕ}
    (hr : D.n ≤ r.eval l) (hb : D.B ≤ b.eval l) {x : ℕ}
    (hx : x ≤ D.n * (∑ j, (data D h).size j) + 3*D.M + D.B + 2*D.n + 1) :
    x.size ≤ 32*((scale r b).eval l)^2 := by
  have ht := dimensions D h hr hb
  let s := (scale r b).eval l
  have hs : s = r.eval l + b.eval l + (capacity r b).eval l + 1 := rfl
  have hm := Nat.mul_le_mul (show D.n ≤ s by omega)
    (show (∑ j, (data D h).size j) ≤ s by omega)
  have he : s ≤ s*s := by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega)
  apply Nat.size_le_size (show x ≤ 32*s^2 by unfold Input.M at hx; rw [sq]; omega) |>.trans
  exact Nat.size_le.mpr (Nat.lt_two_pow_self)

end TemporalFiber.MatchingTransport
