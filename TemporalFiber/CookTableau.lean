/-
Adapted from Google DeepMind Formal Papers, Apache-2.0 (full license below).
https://github.com/google-deepmind/formal-papers/tree/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Computability/Complexity
ThreeSAT, NotAllEqualSAT/PolyTime and CookLevin/{MicroMachine,Tableau,
ParsimoniousGadgets,ParsimoniousCodecs,ParsimoniousTableau,PolyTime,
ParsimoniousPolyTime}. Changes for Lean 4.37.1: combine the required proofs,
share CookMachine and CookThree, distinguish file-local helper names, and
specialize to bit strings and the decoded solution type.
Original references for the extracted encoding helpers (CC BY 4.0):
Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, PackIt! Gamified
Rectangle Packing, arXiv:2403.12195. Dror Chawin, Ishay Haviv, Improved
Approximation Algorithms for Index Coding, arXiv:2408.08382.
-/
module
public import TemporalFiber.CookThree
public import TemporalFiber.CookMachine
import all TemporalFiber.CookMachine
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

@[expose] public section
open TemporalFiber.CookThree
namespace Computability

lemma encodeThreeSAT_def (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0) := rfl


section
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma tableau_pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma tableau_padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma tableau_papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end

theorem computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat :=
  tableau_papp (((computableInPolyTime_id unaryUnit).prodMk (tableau_pconst true)).comp
    computableInPolyTime_list_replicate) (tableau_pconst [false])

/-! ### Section 4: Fixed-Arity Boolean Relation 3-CNF Gadget Compiler & Slot-List Instantiation -/

/-- A gadget literal over `M` primary wires (`Sum.inl i`) and local auxiliaries (`Sum.inr a`). -/
abbrev GadgetLit (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

/-- A 3-literal gadget clause over `M` primary wires and local auxiliary variables. -/
abbrev GadgetClause (M : ℕ) : Type := GadgetLit M × GadgetLit M × GadgetLit M

/-- Boolean evaluation of a gadget literal `l` under `(w, aux)`. -/
def evalGadgetLit {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

lemma evalGadgetLit_def {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) :
    evalGadgetLit w aux l = ((match l.1 with | .inl i => w i | .inr a => aux a) == l.2) := rfl

@[simp, grind =] lemma evalGadgetLit_inl {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : evalGadgetLit w aux (.inl i, p) = (w i == p) := rfl

@[simp, grind =] lemma evalGadgetLit_inr {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : evalGadgetLit w aux (.inr a, p) = (aux a == p) := rfl

private def evalRawClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (GadgetLit M)) : Bool := ls.any (evalGadgetLit w aux)

/-- Boolean evaluation of a 3-literal gadget clause `c` under `(w, aux)`. -/
def evalGadgetClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : GadgetClause M) : Bool :=
  evalGadgetLit w aux c.1 || evalGadgetLit w aux c.2.1 || evalGadgetLit w aux c.2.2

lemma evalGadgetClause_def {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : GadgetClause M) :
    evalGadgetClause w aux c =
      (evalGadgetLit w aux c.1 || evalGadgetLit w aux c.2.1 || evalGadgetLit w aux c.2.2) := rfl

/-- Bound predicate asserting that any auxiliary variable index in `l` is strictly below `k`. -/
def litAuxLt {M : ℕ} (k : ℕ) (l : GadgetLit M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

lemma litAuxLt_def {M : ℕ} (k : ℕ) (l : GadgetLit M) :
    litAuxLt k l = (match l.1 with | .inl _ => True | .inr a => a < k) := rfl

@[simp, grind =] lemma litAuxLt_inl {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    litAuxLt (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp, grind =] lemma litAuxLt_inr {M : ℕ} (k a : ℕ) (p : Bool) :
    litAuxLt (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

/-- Bound predicate asserting that all three literals of `c` use auxiliary indices `< k`. -/
def clauseAuxLt {M : ℕ} (k : ℕ) (c : GadgetClause M) : Prop :=
  litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2

lemma clauseAuxLt_def {M : ℕ} (k : ℕ) (c : GadgetClause M) :
    clauseAuxLt k c = (litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2) := rfl

@[simp, grind =] lemma clauseAuxLt_iff {M : ℕ} {k : ℕ} {c : GadgetClause M} :
    clauseAuxLt k c ↔ litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2 := Iff.rfl

private lemma litAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : GadgetLit M}
    (hl : litAuxLt k₁ l) : litAuxLt k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

private lemma clauseAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : GadgetClause M}
    (hc : clauseAuxLt k₁ c) : clauseAuxLt k₂ c :=
  ⟨litAuxLt_mono h hc.1, litAuxLt_mono h hc.2.1, litAuxLt_mono h hc.2.2⟩

private lemma evalGadgetLit_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : GadgetLit M} (hl : litAuxLt k l) :
    evalGadgetLit w a₁ l = evalGadgetLit w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [evalGadgetLit, h a hl]]

private lemma evalGadgetClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : GadgetClause M} (hc : clauseAuxLt k c) :
    evalGadgetClause w a₁ c = evalGadgetClause w a₂ c := by
  simp only [evalGadgetClause, evalGadgetLit_congr h hc.1, evalGadgetLit_congr h hc.2.1,
    evalGadgetLit_congr h hc.2.2]

private lemma evalRawClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (GadgetLit M)} (hls : ∀ l ∈ ls, litAuxLt k l) :
    evalRawClause w a₁ ls = evalRawClause w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalRawClause, List.any_cons, evalGadgetLit_congr h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

/-- Splits a disjunctive clause `ls` into an equisatisfiable list of 3-literal Tseitin clauses. -/
def splitRawClause {M : ℕ} (ls : List (GadgetLit M)) (nxt : ℕ) : List (GadgetClause M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := splitRawClause ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

private lemma splitSingle_spec {M : ℕ} {ls : List (GadgetLit M)} {c₀ : GadgetClause M} {nxt : ℕ}
    (hc₀ : clauseAuxLt nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      evalGadgetClause w aux c₀ = evalRawClause w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], clauseAuxLt nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (List.mem_cons_self ..); rwa [evalGadgetClause_congr hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩

private lemma splitRawClause_spec {M : ℕ} :
    ∀ (ls : List (GadgetLit M)) (nxt : ℕ), (∀ l ∈ ls, litAuxLt nxt l) →
      nxt ≤ (splitRawClause ls nxt).2 ∧
      (∀ c ∈ (splitRawClause ls nxt).1, clauseAuxLt (splitRawClause ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawClause ls nxt).1, evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true
  | [], nxt, _ => by
    rw [splitRawClause]; dsimp only; have hs := Nat.lt_succ_self nxt
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [evalRawClause] at h⟩⟩
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [evalGadgetClause, evalGadgetLit, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [splitRawClause]; have h := hl l (by simp)
    exact splitSingle_spec ⟨h, h, h⟩ fun _ _ ↦ by simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, litAuxLt (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        litAuxLt_mono (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      splitRawClause_spec ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : clauseAuxLt (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨litAuxLt_mono (Nat.le_succ nxt) h1, litAuxLt_mono (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, litAuxLt nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [splitRawClause]; dsimp only
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ clauseAuxLt_mono hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (List.mem_cons_self ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
      rw [evalRawClause, List.any_cons] at htl
      rw [evalRawClause, List.any_cons, List.any_cons,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h1,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h2, ← evalRawClause,
        ← evalRawClause_congr (w := w) hpre htl_lt]
      change (evalGadgetLit w aux' l₁ || evalGadgetLit w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || evalRawClause w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : evalGadgetLit w aux' l₁
        · cases h2' : evalGadgetLit w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : evalRawClause w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(evalGadgetLit w aux l₁ || evalGadgetLit w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : evalRawClause w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [evalRawClause, List.any_cons, ← evalRawClause,
          evalRawClause_congr (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || evalRawClause w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]
        rw [evalRawClause, List.any_cons, List.any_cons, ← evalRawClause] at hev; dsimp only [y]
        cases h1v : evalGadgetLit w aux l₁
        · cases h2v : evalGadgetLit w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases evalGadgetLit w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [evalGadgetClause_congr hpre' hfirst, evalGadgetClause,
          evalGadgetLit_congr h1pre h1, evalGadgetLit_congr h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
        cases evalGadgetLit w aux l₁ <;> cases evalGadgetLit w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

/-- Splits a list of arbitrary-width disjunctive clauses into a 3-CNF gadget. -/
def splitRawCNF {M : ℕ} : List (List (GadgetLit M)) → ℕ → List (GadgetClause M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := splitRawClause cl nxt; let r2 := splitRawCNF cls r1.2; (r1.1 ++ r2.1, r2.2)

private lemma splitRawCNF_spec {M : ℕ} (cls : List (List (GadgetLit M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, litAuxLt nxt l) →
      nxt ≤ (splitRawCNF cls nxt).2 ∧
      (∀ c ∈ (splitRawCNF cls nxt).1, clauseAuxLt (splitRawCNF cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) ↔
        ∀ cl ∈ cls, evalRawClause w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := splitRawClause_spec cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (splitRawClause cl nxt).2 fun c hc l hl ↦
      litAuxLt_mono hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
      (fun h ↦ clauseAuxLt_mono hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
        rwa [evalRawClause_congr hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [evalRawClause_congr hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [evalGadgetClause_congr hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

/-- Enumerates all `2^M` truth assignments `Fin M → Bool`. -/
def allAssignments : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (allAssignments M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

private lemma mem_allAssignments : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ allAssignments M
  | 0, w => by simp [allAssignments, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [allAssignments, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, mem_allAssignments (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

/-- Compiles an `M`-ary Boolean relation `R : (Fin M → Bool) → Bool` into an equisatisfiable finite
3-CNF gadget `(clauses, numAux)` via truth-table falsifying clauses and Tseitin splitting. -/
def compileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool) : List (GadgetClause M) × ℕ :=
  splitRawCNF ((allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

/-- Correctness of `compileBoolRel`: all auxiliary indices in `(compileBoolRel R).1` are `<`
`(compileBoolRel R).2`, and `R w = true` iff some auxiliary assignment satisfies every clause. -/
theorem compileBoolRel_spec {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (compileBoolRel R).1, clauseAuxLt (compileBoolRel R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (compileBoolRel R).1, evalGadgetClause w aux c = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : compileBoolRel R = splitRawCNF raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := Option.some.inj ha; subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := splitRawCNF_spec raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (splitRawCNF raw 0).1, evalGadgetClause w aux c = true) ↔
      ∀ cl ∈ raw, evalRawClause w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := Option.some.inj ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      List.mem_filterMap.mpr ⟨w, mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

/-- Maps a gadget literal `l : GadgetLit M` into `ThreeSATLiteral N`. -/
def instantiateGadgetLit {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : GadgetLit M) (hl : litAuxLt k l) :
    ThreeSATLiteral N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

/-- Instantiates a list of gadget clauses `cs` into concrete `ThreeSATClause N` clauses. -/
def instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (ThreeSATClause N) :=
  cs.pmap (fun c hc ↦ (instantiateGadgetLit wires hw auxBase k hk c.1 hc.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.1 hc.2.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.2 hc.2.2)) hcs

/-- Encodes a single gadget literal `l` as two unary tokens (variable index and polarity bit). -/
def encodeGadgetLit {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : GadgetLit M) : List Bool :=
  encodeUnaryNat (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    encodeUnaryNat (cond l.2 1 0)

/-- Encodes a list of gadget clauses `cs` directly as unary clause tokens. -/
def encodeGadget {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ encodeGadgetLit wires auxBase c.1 ++
    encodeGadgetLit wires auxBase c.2.1 ++ encodeGadgetLit wires auxBase c.2.2

private lemma encode_instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((instantiateGadget cs k hcs wires hw auxBase hk).flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      encodeGadget cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, clauseAuxLt k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt k l),
        encodeUnaryNat (instantiateGadgetLit wires hw auxBase k hk l hl).1.val ++
          encodeUnaryNat (cond (instantiateGadgetLit wires hw auxBase k hk l hl).2 1 0) =
          encodeGadgetLit wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((instantiateGadget cs k hcs' wires hw auxBase hk).flatMap _) =
      (encodeGadgetLit wires auxBase c.1 ++ encodeGadgetLit wires auxBase c.2.1 ++
        encodeGadgetLit wires auxBase c.2.2) ++ encodeGadget cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

private lemma satisfies_instantiateGadget_iff {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (compileBoolRel R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ instantiateGadget (compileBoolRel R).1 (compileBoolRel R).2
        (compileBoolRel_spec R).1 wires hw auxBase hk, c.Satisfies τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((compileBoolRel_spec R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt (compileBoolRel R).2 l),
      τ (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).1 =
        (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).2 →
      evalGadgetLit (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [instantiateGadgetLit, evalGadgetLit] using heq
    · have haN : auxBase + a < N := by have : a < (compileBoolRel R).2 := hl; omega
      simpa [instantiateGadgetLit, evalGadgetLit, haN] using heq
  dsimp only [evalGadgetClause]
  rcases ThreeSATClause.satisfies_iff.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

/-- Specification of a Boolean constraint `(M, R, wires)` over `N₀` shared base variables. -/
abbrev GSpec (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

/-- Slot auxiliary-variable range bound for `instGadgetList`. -/
lemma slot_aux_bound {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (Nat.add_le_add_left hk (s * B))
    ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
  omega

/-- Membership and index-bound extraction for elements of `gs.zipIdx`. -/
lemma mem_and_lt_of_mem_zipIdx {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

/-- Instantiates one slot `(g, s)` of `instGadgetList` into concrete 3-SAT clauses. -/
def instSlot {N₀ : ℕ} (B len : ℕ) (g : GSpec N₀) (s : ℕ)
    (hb : (compileBoolRel g.2.1).2 ≤ B) (hs : s < len) : List (ThreeSATClause (N₀ + len * B)) :=
  instantiateGadget (compileBoolRel g.2.1).1 (compileBoolRel g.2.1).2
    (compileBoolRel_spec g.2.1).1 (fun i ↦ (g.2.2 i).val)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _)) (N₀ +
        s * B) (slot_aux_bound hb hs)

/-- Instantiates a list of Boolean constraint gadgets `gs` over `N₀` base variables into a single
`ThreeSATInstance` with `N₀ + gs.length * B` variables. -/
def instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) : ThreeSATInstance :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩

/-- Bit-string encoding formula for `instGadgetList`. -/
theorem encode_instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    encodeThreeSAT (instGadgetList B gs hB) = encodeUnaryNat (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B)) := by
  rw [encodeThreeSAT_def]; dsimp only [instGadgetList]; congr 1
  have haux : ∀ (L : List (GSpec N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
        encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
        encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [instSlot, encode_instantiateGadget, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)

private lemma computableInPolyTime_encodeGadgetLit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) (l : GadgetLit M) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadgetLit (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : ComputableInPolyTime ea unaryUnit
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact tableau_padd ha (tableau_pconst a)]
  exact tableau_papp (hv.comp computableInPolyTime_encodeUnaryNat)
    (tableau_pconst (encodeUnaryNat (cond l.2 1 0)))

/-- Encoding any fixed compiled gadget `cs : List (GadgetClause M)` with polynomial-time wire
addresses `wires` and auxiliary offset `auxBase` is computable in polynomial time. -/
theorem computableInPolyTime_encodeGadget {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := computableInPolyTime_encodeGadgetLit wires auxBase hw ha
  induction cs with
  | nil => exact tableau_pconst []
  | cons c cs ih =>
    exact (tableau_papp (tableau_papp (tableau_papp (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [encodeGadget, List.append_assoc]

end Computability


/-!
# Uniform Finite-Stack Micro-Step Compilation for `Turing.FinTM2`

Compiles any finite multi-stack Turing machine (`Turing.FinTM2`) into a uniform finite-alphabet
single-operation micro-machine (`Computability.MicroOp`, `Computability.microStep`,
`Computability.MicroCompiled`) in which every stack holds symbols from a single fixed finite type
`Fin C`, each micro-step performs at most one elementary stack or control operation (increasing any
stack length by at most `1`), and halted configurations (`none`) are sticky fixed points.

## Main declarations

- **Micro-machine semantics**: `Computability.MicroOp`, `Computability.MicroCfg`,
  `Computability.microStepCtrl`, `Computability.microStepStk`, `Computability.microReadHead`,
  `Computability.microStep`, `Computability.iterate_microStep_none`,
  `Computability.length_microStepStk_le`, `Computability.length_iterate_microStep_le`.
- **Statement decomposition & compilation**: `Computability.StmtPos`, `Computability.stmtDepth`,
  `Computability.compilePos`, `Computability.MicroCompiled`, `Computability.compileFinTM2`,
  `Computability.MicroCompiled.simulate_outputsInTime`.

## References

* Johan van Benthem, Balder ten Cate, Raoul Koudijs, *Local Dependence and Guarding*,
  arXiv:2206.06046 (2022) (source licensed under CC BY 4.0).
-/



namespace Computability

open Turing StateTransition

/-! ### Section 1: Uniform Finite-Stack Micro-Machine Semantics -/

/-- Atomic single-stack micro-instruction of a uniform finite-stack machine. -/
inductive MicroOp (K PC σ Sym : Type) where
  /-- Push `f v` onto stack `k` and jump to `next`. -/
  | push (k : K) (f : σ → Sym) (next : PC)
  /-- Peek the top of stack `k`, update internal state via `f`, and jump to `next`. -/
  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)
  /-- Pop the top of stack `k`, update internal state via `f`, and jump to `next`. -/
  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)
  /-- Update internal state via `a` and jump to `next`. -/
  | load (a : σ → σ) (next : PC)
  /-- Branch on `c v` to `nextT` or `nextF`. -/
  | branch (c : σ → Bool) (nextT nextF : PC)
  /-- Computed jump to `l v`. -/
  | goto (l : σ → PC)
  /-- Enter the sticky halted control state `none`. -/
  | halt

/-- Configuration of a micro-machine: optional active micro-PC (`none` = halted), internal state,
and uniform-alphabet stacks. -/
abbrev MicroCfg (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

/-- Control-state transition of `prog` given `(opc, v)` and the observed head symbol `hSym`. -/
def microStepCtrl {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match prog pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

/-- Definitional unfolding of `Computability.microStepCtrl`. -/
lemma microStepCtrl_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    microStepCtrl prog opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match prog pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

/-- Stack-contents transition of `prog` on stack `k` given `(opc, v)` and current stack `L`. -/
def microStepStk {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match prog pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

/-- Definitional unfolding of `Computability.microStepStk`. -/
lemma microStepStk_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    microStepStk prog k opc v L =
      match opc with
      | none => L
      | some pc =>
        match prog pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

/-- Head symbol read by `prog` at active micro-PC `opc` from stacks `S` (`none` if the instruction
reads no stack). -/
def microReadHead {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match prog pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

/-- Definitional unfolding of `Computability.microReadHead`. -/
lemma microReadHead_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    microReadHead prog opc S =
      match opc with
      | none => none
      | some pc =>
        match prog pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

/-- Single deterministic micro-step of `prog` (halted configurations are sticky fixed points). -/
def microStep {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) : MicroCfg K PC σ Sym :=
  let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k))

/-- Definitional unfolding of `Computability.microStep`. -/
lemma microStep_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) :
    microStep prog cfg =
      let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

/-- Halted configurations are fixed points of `microStep`. -/
@[simp, grind =] theorem microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) :
    microStep prog (none, v, S) = (none, v, S) := rfl

/-- Halted configurations remain fixed under arbitrary iteration of `microStep`. -/
@[simp, grind =] theorem iterate_microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (microStep prog)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, microStep_none, ih]

/-- A single micro-step increases the length of any stack by at most `1`. -/
theorem length_microStepStk_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (microStepStk prog k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [microStepStk]
  | some pc =>
    dsimp only [microStepStk]
    cases hpc : prog pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := List.length_tail (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

/-- Iterating `microStep` for `t` steps increases every stack's length by at most `t`. -/
theorem length_iterate_microStep_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (cfg : MicroCfg K PC σ Sym) (t : ℕ) (k : K) :
    (((microStep prog)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (length_microStepStk_le prog k _ _ _).trans (by omega)

/-! ### Section 2: Statement Decomposition into Atomic Micro-Instructions -/

/-- Positions (sub-statement addresses) inside a `Turing.TM2.Stmt` syntax tree. -/
inductive StmtPos {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type
  /-- The root of the statement `q`. -/
  | here (q : TM2.Stmt Γ Λ σ) : StmtPos q
  /-- A position inside the continuation of `TM2.Stmt.push`. -/
  | push {k f q} : StmtPos q → StmtPos (.push k f q)
  /-- A position inside the continuation of `TM2.Stmt.peek`. -/
  | peek {k f q} : StmtPos q → StmtPos (.peek k f q)
  /-- A position inside the continuation of `TM2.Stmt.pop`. -/
  | pop {k f q} : StmtPos q → StmtPos (.pop k f q)
  /-- A position inside the continuation of `TM2.Stmt.load`. -/
  | load {a q} : StmtPos q → StmtPos (.load a q)
  /-- A position inside the true arm of `TM2.Stmt.branch`. -/
  | branchL {c q₁ q₂} : StmtPos q₁ → StmtPos (.branch c q₁ q₂)
  /-- A position inside the false arm of `TM2.Stmt.branch`. -/
  | branchR {c q₁ q₂} : StmtPos q₂ → StmtPos (.branch c q₁ q₂)

/-- Every `TM2.Stmt` has finitely many sub-statement positions. -/
noncomputable instance instFintypeStmtPos {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (StmtPos q) := by
  induction q with
  | push k f q ih =>
    let e : StmtPos (.push k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .push p
        left_inv := fun | .here _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | peek k f q ih =>
    let e : StmtPos (.peek k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .peek p
        left_inv := fun | .here _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | pop k f q ih =>
    let e : StmtPos (.pop k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .pop p
        left_inv := fun | .here _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | load a q ih =>
    let e : StmtPos (.load a q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .load p
        left_inv := fun | .here _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : StmtPos (.branch c q₁ q₂) ≃ Unit ⊕ (StmtPos q₁ ⊕ StmtPos q₂) :=
      { toFun := fun
          | .here _ => .inl ()
          | .branchL p => .inr (.inl p)
          | .branchR p => .inr (.inr p)
        invFun := fun
          | .inl () => .here _
          | .inr (.inl p) => .branchL p
          | .inr (.inr p) => .branchR p
        left_inv := fun | .here _ => rfl | .branchL _ => rfl | .branchR _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm
  | goto l =>
    let e : StmtPos (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm
  | halt =>
    let e : StmtPos (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm

/-- Maximum micro-step depth (longest root-to-leaf path) of a `Turing.TM2.Stmt`. -/
def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ | .halt => 1

/-- Definitional unfolding of `Computability.stmtDepth`. -/
lemma stmtDepth_def {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    stmtDepth q =
      match q with
      | .push _ _ q' | .peek _ _ q' | .pop _ _ q' | .load _ q' => stmtDepth q' + 1
      | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
      | .goto _ | .halt => 1 := by cases q <;> rfl

/-- Every `TM2.Stmt` has `stmtDepth` at least `1`. -/
lemma one_le_stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtDepth q := by cases q <;> simp [stmtDepth]

/-- Compiles a sub-statement position `p : StmtPos q` into a single `MicroOp`. -/
def compilePos {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (StmtPos q → PC) → StmtPos q → MicroOp K PC σ Sym
  | .push k f q, emb, .here _ => .push k f (emb (.push (.here q)))
  | .push _ _ q, emb, .push p => compilePos entry q (emb ∘ .push) p
  | .peek k f q, emb, .here _ => .peek k f (emb (.peek (.here q)))
  | .peek _ _ q, emb, .peek p => compilePos entry q (emb ∘ .peek) p
  | .pop k f q, emb, .here _ => .pop k f (emb (.pop (.here q)))
  | .pop _ _ q, emb, .pop p => compilePos entry q (emb ∘ .pop) p
  | .load a q, emb, .here _ => .load a (emb (.load (.here q)))
  | .load _ q, emb, .load p => compilePos entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .here _ =>
      .branch c (emb (.branchL (.here q₁))) (emb (.branchR (.here q₂)))
  | .branch _ q₁ _, emb, .branchL p => compilePos entry q₁ (emb ∘ .branchL) p
  | .branch _ _ q₂, emb, .branchR p => compilePos entry q₂ (emb ∘ .branchR) p
  | .goto l, _, .here _ => .goto (entry ∘ l)
  | .halt, _, .here _ => .halt

private lemma microStep_compilePos {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (prog : PC → MicroOp K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : StmtPos q → PC)
    (hprog : ∀ p, prog (emb p) = compilePos entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ stmtDepth q ∧
      (microStep prog)^[d] (some (emb (.here q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : microStep prog (some (emb (.here (.push k f q))), v, S) =
        (some (emb (.push (.here q))), v, Function.update S k (f v :: S k)) := by
      simp only [microStep, microStepCtrl, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have h0 : microStep prog (some (emb (.here (.peek k f q))), v, S) =
        (some (emb (.peek (.here q))), f v (S k).head?, S) := by
      simp [microStep, microStepCtrl, microReadHead, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have h0 : microStep prog (some (emb (.here (.pop k f q))), v, S) =
        (some (emb (.pop (.here q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [microStep, microStepCtrl, microReadHead, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have h0 : microStep prog (some (emb (.here (.load a q))), v, S) =
        (some (emb (.load (.here q))), a v, S) := by
      simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchR (.here q₂))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₂ (emb ∘ .branchR) (fun p ↦ hprog (.branchR p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchL (.here q₁))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₁ (emb ∘ .branchL) (fun p ↦ hprog (.branchL p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]

/-! ### Section 3: Uniform-Alphabet Normalization and `compileFinTM2` -/

section UniformNormalization

/-- Total syntactic count of `.push` sub-statements occurring inside a `TM2.Stmt`. -/
def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => stmtPushCount q₁ + stmtPushCount q₂
  | .goto _ | .halt => 0

/-- Evaluates the `i`-th syntactic `.push` site of `q` at internal state `s` on stack `k`. -/
def stmtPushLookup {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (stmtPushCount q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ stmtPushLookup k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => stmtPushLookup k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ stmtPushLookup k q₁ j s) (fun j ↦ stmtPushLookup k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

/-- Finite syntactic alphabet indexing initial `k₀` symbols and all `(label, pushSite, state)`
pushable tokens of a `FinTM2`. -/
abbrev RawSym (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (stmtPushCount (tm.m l)) × tm.σ)

/-- Finite-type instance for `RawSym tm`. -/
instance instFintypeRawSym (tm : FinTM2) : Fintype (RawSym tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

/-- Decodes a uniform symbol `RawSym tm` into the typed stack alphabet `Option (tm.Γ k)`. -/
def evalRawSym (tm : FinTM2) (k : tm.K) : RawSym tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; stmtPushLookup k (tm.m l) idx s

/-- Translates a `TM2.Stmt` over heterogeneous alphabets `Γ` into a statement over the uniform
`Fin C` stack alphabet. -/
def compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (stmtPushCount q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (compileStmtUni eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (compileStmtUni eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

/-- Projects a uniform `Fin`-indexed `TM2.Cfg` back to the heterogeneous `TM2.Cfg Γ Λ σ`. -/
def decodeUniCfg {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end UniformNormalization

private lemma stepAux_compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (stmtPushCount q) × σ → Fin C)
    (hmk : ∀ (i : Fin (stmtPushCount q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = stmtPushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    decodeUniCfg eK eΛ eσ ev (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [stmtPushLookup] using hmk (Fin.last (stmtPushCount q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (stmtPushCount q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (stmtPushCount q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          stmtPushLookup k' q j s := fun j s k' ↦ by
      simpa [stmtPushLookup] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmtUni, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.natAdd (stmtPushCount q₁) j) s k'
    · dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.castAdd (stmtPushCount q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [compileStmtUni, TM2.stepAux, decodeUniCfg]⟩

/-- Bundled uniform finite-stack micro-machine compiled from a `Turing.FinTM2`. -/
structure MicroCompiled (tm : FinTM2) where
  /-- Number of stacks (`Fin nK`). -/
  nK : ℕ
  /-- Number of active micro-PCs (`Fin nPC`). -/
  nPC : ℕ
  /-- Number of internal states (`Fin nσ`). -/
  nσ : ℕ
  /-- Size of the uniform symbol alphabet (`Fin C`). -/
  C : ℕ
  /-- Stack index equivalence `tm.K ≃ Fin nK`. -/
  eK : tm.K ≃ Fin nK
  /-- Evaluation of uniform symbols into each stack's original alphabet. -/
  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
  /-- Injection of input-stack symbols `tm.Γ tm.k₀` into `Fin C`. -/
  inSym : tm.Γ tm.k₀ → Fin C
  /-- `ev tm.k₀` inverts `inSym`. -/
  inSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a
  /-- `inSym` is injective. -/
  inSym_injective : Function.Injective inSym
  /-- Initial active micro-PC corresponding to `tm.main`. -/
  pcMain : Fin nPC
  /-- Initial internal state corresponding to `tm.initialState`. -/
  vInit : Fin nσ
  /-- Micro-instruction table. -/
  prog : Fin nPC → MicroOp (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
  /-- Upper bound on the number of micro-steps per macro-step of `tm`. -/
  maxDepth : ℕ
  /-- `maxDepth` is strictly positive. -/
  maxDepth_pos : 0 < maxDepth
  /-- Simulation soundness: if `tm` outputs `L'` from `L` in at most `T` macro-steps, then after
  `maxDepth * T` micro-steps from `initMicro L`, the micro-machine is halted and the top of stack
  `eK tm.k₁` evaluates under `ev tm.k₁` to `L'.head?`. -/
  simulate_outputsInTime :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
          (some pcMain, vInit, fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
        let res := (microStep prog)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

/-- Initial micro-machine configuration for input list `L : List (tm.Γ tm.k₀)`. -/
def MicroCompiled.initMicro {tm : FinTM2} (M : MicroCompiled tm) (L : List (tm.Γ tm.k₀)) :
    MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
  (some M.pcMain, M.vInit, fun k ↦ if k = M.eK tm.k₀ then L.map M.inSym else [])

/-- Definitional unfolding of `Computability.MicroCompiled.initMicro`. -/
lemma MicroCompiled.initMicro_def {tm : FinTM2} (M : MicroCompiled tm) (L : List (tm.Γ tm.k₀)) :
    M.initMicro L =
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK tm.k₀ then L.map M.inSym else []) := rfl

private lemma compileFinTM2_sim {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
    let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
    let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
    let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
    let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
    let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
      fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, StmtPos (mUni l)
    let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
    let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
    let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
    let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : MicroCfg (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
    let res := (microStep prog)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a := fun a ↦ by simp [ev, inSym, evalRawSym]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (microStep prog)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
        simpa [decodeUniCfg, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [decodeUniCfg, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (decodeUniCfg eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, iterate_bind_none] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = stmtPushLookup k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, evalRawSym]
        have ⟨hinv, hdec⟩ := stepAux_compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (decodeUniCfg eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (decodeUniCfg eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [iterate_bind_some_step tm.step s hs1] at hst
        have hprog_l : ∀ p : StmtPos (mUni l),
            prog (ePC ⟨l, p⟩) = compilePos entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [prog]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := microStep_compilePos entry prog (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (microStep prog)^[d₁] (Option.map entry (some l), v, S) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map inSym else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [ite_eq_left rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [ite_eq_right (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine cfg_ext (by simp [decodeUniCfg, initList]) (by simp [decodeUniCfg, initList]) fun k ↦ ?_
    dsimp only [decodeUniCfg, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [ite_eq_left rfl, List.filterMap_map]
      have hflt : L.filterMap (ev tm.k₀ ∘ inSym) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ inSym) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [ite_eq_right (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
  dsimp only
  have hres_eq :
      (microStep prog)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
    rcases hr : (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact iterate_microStep_none prog v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((microStep prog)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
      exact hev

/-- Compiles any `tm : Turing.FinTM2` into a uniform finite-stack `MicroCompiled tm`. -/
noncomputable def compileFinTM2 (tm : FinTM2) : MicroCompiled tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := one_le_stmtDepth (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
    inSym := inSym,
    inSym_ev := fun a ↦ by simp [ev, inSym, evalRawSym],
    inSym_injective := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    pcMain := entry (eΛ tm.main), vInit := eσ tm.initialState, prog := prog,
    maxDepth := maxDepth, maxDepth_pos := hDepth_pos,
    simulate_outputsInTime := fun hout ↦ by exact compileFinTM2_sim hout }

end Computability


/-!
# Tableau Encoding and Local Boolean Gadgets for Cook–Levin

Bitwise spacetime tableau encoding (`Computability.TableauParams`) and fixed-arity Boolean relation
gadgets for the Cook–Levin reduction from any uniform finite-stack micro-machine
(`Computability.MicroCompiled`) of a polynomial-time verifier (`Turing.FinTM2`) to canonical 3-SAT
(`Computability.ThreeSATInstance`).

## Main declarations

- **Bit-vector codecs**: `Computability.bitWidth`, `Computability.lt_two_pow_bitWidth`,
  `Computability.decodeNatBits`, `Computability.encodeOptFinBits`, `Computability.decodeOptFinBits`,
  `Computability.encodeCtrlBits`, `Computability.decodeCtrlBits`.
- **Machine-static local relations**: `Computability.microBCtrl`, `Computability.microBSym`,
  `Computability.microRelInitCtrl`, `Computability.microRelCtrl`, `Computability.microRelHead`,
  `Computability.microRelCell`, `Computability.microRelFixSym`,
  `Computability.microRelWitnessCell`, `Computability.microRelWitnessBlank`,
  `Computability.microRelAccept`, `Computability.microAuxBound`, `Computability.microAuxBound_pos`.
- **Tableau parameters & gadget list**: `Computability.TableauParams`,
  `Computability.TableauParams.tableauGadgets`, `Computability.TableauParams.tableauGadgets_aux_le`,
  `Computability.TableauParams.tableauInstance`.
-/



namespace Computability

open Turing

/-! ### Section 1: Fixed-Width Binary Codecs for Finite Control and Symbol States -/

/-- Minimum number of bits `≥ 1` needed to encode `0, ..., N - 1`. -/
def bitWidth : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

/-- Definitional unfolding of `Computability.bitWidth`. -/
lemma bitWidth_def (N : ℕ) :
    bitWidth N = match N with | 0 | 1 => 1 | n + 2 => Nat.log2 (n + 1) + 1 := by
  cases N with | zero => rfl | succ n => cases n <;> rfl

/-- `bitWidth N` is always strictly positive. -/
lemma bitWidth_pos (N : ℕ) : 0 < bitWidth N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [bitWidth]

/-- Every natural number `x < N` satisfies `x < 2 ^ bitWidth N`. -/
theorem lt_two_pow_bitWidth {N x : ℕ} (hx : x < N) : x < 2 ^ bitWidth N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [bitWidth]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

/-- Decodes a `Fin w → Bool` bit-vector into a natural number `< 2 ^ w` (little-endian). -/
def decodeNatBits : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ)

/-- Definitional unfolding of `Computability.decodeNatBits` on `0` bits. -/
@[simp, grind =] lemma decodeNatBits_zero (f : Fin 0 → Bool) : decodeNatBits f = 0 := rfl

/-- Definitional unfolding of `Computability.decodeNatBits` on `w + 1` bits. -/
@[simp, grind =] lemma decodeNatBits_succ {w : ℕ} (f : Fin (w + 1) → Bool) :
    decodeNatBits f = (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ) := rfl

private lemma decodeNatBits_encode {w x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits (fun i : Fin w ↦ Nat.testBit x i.val) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [decodeNatBits_succ]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.val) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.val) := by
      funext i; simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

/-- Fixed-width encoding of `Option (Fin N)` into `bitWidth (N + 1)` bits (`none` = `0`,
`some x` = `x.1 + 1`). -/
def encodeOptFinBits (N : ℕ) (o : Option (Fin N)) (i : Fin (bitWidth (N + 1))) : Bool :=
  Nat.testBit (match o with | none => 0 | some x => x.val + 1) i.val

/-- Definitional unfolding of `Computability.encodeOptFinBits`. -/
lemma encodeOptFinBits_def (N : ℕ) (o : Option (Fin N)) (i : Fin (bitWidth (N + 1))) :
    encodeOptFinBits N o i =
        Nat.testBit (match o with | none => 0 | some x => x.val + 1) i.val := rfl

/-- Decoding of `bitWidth (N + 1)` bits back to `Option (Fin N)`. -/
def decodeOptFinBits (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) : Option (Fin N) :=
  match decodeNatBits f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

/-- Definitional unfolding of `Computability.decodeOptFinBits`. -/
lemma decodeOptFinBits_def (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) :
    decodeOptFinBits N f =
      match decodeNatBits f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

/-- Left-inverse round-trip for `decodeOptFinBits` and `encodeOptFinBits`. -/
@[simp, grind =] theorem decodeOptFinBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    decodeOptFinBits N (encodeOptFinBits N o) = o := by
  cases o with
  | none =>
    have hd : decodeNatBits (encodeOptFinBits N none) = 0 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.zero_lt_succ N))
    rw [decodeOptFinBits_def, hd]
  | some x =>
    have hd : decodeNatBits (encodeOptFinBits N (some x)) = x.val + 1 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.succ_lt_succ x.isLt))
    rw [decodeOptFinBits_def, hd]; simp [x.isLt]

/-- Encodes `(opc, v)` into `bitWidth (nPC + 1) + bitWidth nσ` bits. -/
def encodeCtrlBits (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (bitWidth (nPC + 1) + bitWidth nσ)) : Bool :=
  if h : i.val < bitWidth (nPC + 1) then encodeOptFinBits nPC opc ⟨i.val, h⟩
  else Nat.testBit v.val (i.val - bitWidth (nPC + 1))

/-- Definitional unfolding of `Computability.encodeCtrlBits`. -/
lemma encodeCtrlBits_def (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (bitWidth (nPC + 1) + bitWidth nσ)) :
    encodeCtrlBits nPC nσ opc v i =
      if h : i.val < bitWidth (nPC + 1) then encodeOptFinBits nPC opc ⟨i.val, h⟩
      else Nat.testBit v.val (i.val - bitWidth (nPC + 1)) := rfl

/-- Decodes `bitWidth (nPC + 1) + bitWidth nσ` bits into `Option (Fin nPC) × Option (Fin nσ)`. -/
def decodeCtrlBits (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    Option (Fin nPC) × Option (Fin nσ) :=
  let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
  let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
    f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩)
  (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)

/-- Definitional unfolding of `Computability.decodeCtrlBits`. -/
lemma decodeCtrlBits_def (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    decodeCtrlBits nPC nσ f =
      let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.le_add_right _ _)⟩)
      let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩)
      (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl

/-- Left-inverse round-trip for `decodeCtrlBits` and `encodeCtrlBits`. -/
@[simp, grind =] theorem decodeCtrlBits_encodeCtrlBits {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    decodeCtrlBits nPC nσ (encodeCtrlBits nPC nσ opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (bitWidth (nPC + 1)) ↦
      encodeCtrlBits nPC nσ opc v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
      encodeOptFinBits nPC opc := by
    funext i; simp [encodeCtrlBits, i.isLt]
  have h2 : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
      encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
          v.val := by
    have hf : (fun i : Fin (bitWidth nσ) ↦
        encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
        (fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.val i.val) := by
      funext i
      simp [encodeCtrlBits, show ¬ (bitWidth (nPC + 1) + i.val < bitWidth (nPC + 1)) by omega]
    rw [hf]; exact decodeNatBits_encode (lt_two_pow_bitWidth v.isLt)
  rw [decodeCtrlBits_def]; dsimp only
  rw [h1, decodeOptFinBits_encodeOptFinBits, h2]
  simp [v.isLt]

/-! ### Section 2: Machine-Static Local Boolean Relations and Uniform Auxiliary Bound -/

/-- Bit-width of a control slot `(opc, v)` of `M : MicroCompiled tm`. -/
abbrev microBCtrl {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.nPC + 1) + bitWidth M.nσ

/-- Definitional unfolding of `Computability.microBCtrl`. -/
lemma microBCtrl_def {tm : FinTM2} (M : MicroCompiled tm) :
    microBCtrl M = bitWidth (M.nPC + 1) + bitWidth M.nσ := rfl

/-- Bit-width of a symbol slot `Option (Fin M.C)` of `M : MicroCompiled tm`. -/
abbrev microBSym {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.C + 1)

/-- Definitional unfolding of `Computability.microBSym`. -/
lemma microBSym_def {tm : FinTM2} (M : MicroCompiled tm) :
    microBSym M = bitWidth (M.C + 1) := rfl

/-- Local relation forcing `ctrl(0)` to equal `(some M.pcMain, some M.vInit)`. -/
def microRelInitCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBCtrl M) → Bool) → Bool := fun w ↦
  decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit))

/-- Definitional unfolding of `Computability.microRelInitCtrl`. -/
lemma microRelInitCtrl_def {tm : FinTM2} (M : MicroCompiled tm) (w : Fin (microBCtrl M) → Bool) :
    microRelInitCtrl M w = decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit)) :=
  rfl

/-- Local relation enforcing `ctrl(t)` transitions to `ctrl(t+1)` under `headSym(t)`. -/
def microRelCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (2 * microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let c1 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := microStepCtrl M.prog c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

/-- Definitional unfolding of `Computability.microRelCtrl`. -/
lemma microRelCtrl_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (2 * microBCtrl M + microBSym M) → Bool) :
    microRelCtrl M w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let c1 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := microStepCtrl M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

/-- Local relation enforcing `headSym(t) = cell(t, k, 0)` when `ctrl(t)` peeks or pops `k`. -/
def microRelHead {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) :
    (Fin (microBCtrl M + 2 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.prog pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

/-- Definitional unfolding of `Computability.microRelHead`. -/
lemma microRelHead_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (w : Fin (microBCtrl M + 2 * microBSym M) → Bool) :
    microRelHead M k w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

/-- Local cell transition relation at `(t, k, j)` reading `(ctrl(t), left, cur, right, next)`. -/
def microRelCell {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (microBCtrl M + 4 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let left := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let right := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let next := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.prog pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

/-- Definitional unfolding of `Computability.microRelCell`. -/
lemma microRelCell_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (microBCtrl M + 4 * microBSym M) → Bool) :
    microRelCell M k isZero isLast w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let left := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let right := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let next := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

/-- Local relation forcing a symbol slot to equal `o : Option (Fin M.C)`. -/
def microRelFixSym {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  decide (decodeOptFinBits M.C w = o)

/-- Definitional unfolding of `Computability.microRelFixSym`. -/
lemma microRelFixSym_def {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C))
    (w : Fin (microBSym M) → Bool) :
    microRelFixSym M o w = decide (decodeOptFinBits M.C w = o) := rfl

/-- Local relation forcing a witness cell on `k₀` to be `none` or `some (inR b)`. -/
def microRelWitnessCell {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  match decodeOptFinBits M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

/-- Definitional unfolding of `Computability.microRelWitnessCell`. -/
lemma microRelWitnessCell_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (w : Fin (microBSym M) → Bool) :
    microRelWitnessCell M inR w =
      match decodeOptFinBits M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

/-- Local relation enforcing monotone blankness (`prev = none → cur = none`). -/
def microRelWitnessBlank {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBSym M + microBSym M) → Bool) → Bool := fun w ↦
  let prev := decodeOptFinBits M.C
    fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBSym M + i.val, Nat.add_lt_add_left i.isLt _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

/-- Definitional unfolding of `Computability.microRelWitnessBlank`. -/
lemma microRelWitnessBlank_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (microBSym M + microBSym M) → Bool) :
    microRelWitnessBlank M w =
      let prev := decodeOptFinBits M.C
        fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBSym M + i.val, Nat.add_lt_add_left i.isLt _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

/-- Local acceptance relation at `(ctrl(T), cell(T, k₁, 0))` given a Boolean predicate `isAcceptSym`
identifying symbols in `Fin M.C` that decode to the accepting output symbol. -/
def microRelAccept {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool) :
    (Fin (microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => isAcceptSym sym
  | _, _, _ => false

/-- Definitional unfolding of `Computability.microRelAccept`. -/
lemma microRelAccept_def {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool)
    (w : Fin (microBCtrl M + microBSym M) → Bool) :
    microRelAccept M isAcceptSym w =
      let c := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => isAcceptSym sym
      | _, _, _ => false := rfl

/-- Machine-static uniform upper bound `≥ 1` on the auxiliary variable count of all compiled
tableau gadgets. -/
def microAuxBound {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : ℕ :=
  let b1 := max (compileBoolRel (microRelInitCtrl M)).2 (compileBoolRel (microRelCtrl M)).2
  let b2 := max (compileBoolRel (microRelFixSym M none)).2
    (max (compileBoolRel (microRelWitnessCell M inR)).2
      (max (compileBoolRel (microRelWitnessBlank M)).2
        (compileBoolRel (microRelAccept M isAcceptSym)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (compileBoolRel (microRelHead M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (compileBoolRel (microRelFixSym M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

/-- `microAuxBound M inR isAcceptSym` is strictly positive. -/
lemma microAuxBound_pos {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : 0 < microAuxBound M inR isAcceptSym :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private lemma compile_initCtrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelInitCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma compile_ctrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma compile_fixNone_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelFixSym M none)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma compile_witnessCell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessCell M inR)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma compile_witnessBlank_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessBlank M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma compile_accept_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelAccept M acc)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma compile_head_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (compileBoolRel (microRelHead M k)).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup (f := fun k' ↦ (compileBoolRel (microRelHead M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma compile_fixSome_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (compileBoolRel (microRelFixSym M (some c))).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup (f := fun c' ↦ (compileBoolRel (microRelFixSym M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma compile_cell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (compileBoolRel (microRelCell M k z l)).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-! ### Section 3: Spacetime Tableau Parameters, Wire Addressing, and Gadget List -/

/-- Instance-level spacetime parameters of a Cook–Levin tableau for `M : MicroCompiled tm`. -/
structure TableauParams (tm : FinTM2) where
  /-- Compiled uniform finite-stack micro-machine. -/
  M : MicroCompiled tm
  /-- Witness-symbol injection `Bool → Fin M.C` (with `inR false ≠ inR true`). -/
  inR : Bool → Fin M.C
  /-- Injectivity of `inR`. -/
  inR_injective : Function.Injective inR
  /-- Predicate identifying symbols in `Fin M.C` that decode to the accepting output symbol. -/
  isAcceptSym : Fin M.C → Bool
  /-- Encoded input prefix on stack `k₀` (already mapped into `Fin M.C`). -/
  inSyms : List (Fin M.C)
  /-- Witness length budget `Q` (corresponding to `q.eval n`). -/
  Q : ℕ
  /-- Number of simulated micro-steps `T`. -/
  T : ℕ
  /-- Stack depth envelope `S`, satisfying `inSyms.length + Q + T + 1 ≤ S`. -/
  S : ℕ
  /-- Stack envelope condition ensuring neither initial input+witness nor `T` pushes can overflow
  `S` (leaving top cell `S - 1` strictly empty at every step `t ≤ T`). -/
  hS : inSyms.length + Q + T + 1 ≤ S

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

/-- `P.S` is strictly positive. -/
lemma S_pos : 0 < P.S := by have := P.hS; omega

/-- Bits per time row of `P`. -/
def rowStride : ℕ := microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M

/-- Definitional unfolding of `TableauParams.rowStride`. -/
lemma rowStride_def : P.rowStride = microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M :=
  rfl

/-- Total base Boolean variables `(P.T + 1) * P.rowStride`. -/
def numBaseVars : ℕ := (P.T + 1) * P.rowStride

/-- Definitional unfolding of `TableauParams.numBaseVars`. -/
lemma numBaseVars_def : P.numBaseVars = (P.T + 1) * P.rowStride := rfl

/-- Index of bit `b` of `ctrl(t)`. -/
def ctrlVar (t b : ℕ) : ℕ := t * P.rowStride + b

/-- Definitional unfolding of `TableauParams.ctrlVar`. -/
lemma ctrlVar_def (t b : ℕ) : P.ctrlVar t b = t * P.rowStride + b := rfl

/-- Index of bit `b` of `headSym(t)`. -/
def headVar (t b : ℕ) : ℕ := t * P.rowStride + microBCtrl P.M + b

/-- Definitional unfolding of `TableauParams.headVar`. -/
lemma headVar_def (t b : ℕ) : P.headVar t b = t * P.rowStride + microBCtrl P.M + b := rfl

/-- Index of bit `b` of `cell(t, k, j)`. -/
def cellVar (t k j b : ℕ) : ℕ :=
  t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b

/-- Definitional unfolding of `TableauParams.cellVar`. -/
lemma cellVar_def (t k j b : ℕ) :
    P.cellVar t k j b =
      t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b := rfl

/-- `P.ctrlVar t b` lies strictly below `P.numBaseVars` when `t ≤ P.T` and `b < microBCtrl P.M`. -/
lemma ctrlVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBCtrl P.M) :
    P.ctrlVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + b < (t + 1) * P.rowStride := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

/-- `P.headVar t b` lies strictly below `P.numBaseVars` when `t ≤ P.T` and `b < microBSym P.M`. -/
lemma headVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBSym P.M) :
    P.headVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M + microBSym P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + microBCtrl P.M + b < (t + 1) * P.rowStride := by
    rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

/-- `P.cellVar t k j b` lies strictly below `P.numBaseVars` when in bounds. -/
lemma cellVar_lt {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < microBSym P.M) : P.cellVar t k j b < P.numBaseVars := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
  have hkjb : (k * P.S + j) * microBSym P.M + b < P.M.nK * P.S * microBSym P.M := by
    calc (k * P.S + j) * microBSym P.M + b
        < (k * P.S + j) * microBSym P.M + microBSym P.M := Nat.add_lt_add_left hb _
      _ = (k * P.S + j + 1) * microBSym P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * microBSym P.M := Nat.mul_le_mul_right _ hkj
  have hrow : microBCtrl P.M + microBSym P.M + ((k * P.S + j) * microBSym P.M + b) <
      P.rowStride := by
    dsimp only [rowStride]; omega
  have h2 : P.cellVar t k j b < (t + 1) * P.rowStride := by
    dsimp only [cellVar]; rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

/-- Wire vector for `ctrl(t)`. -/
def wiresCtrl (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) : Fin P.numBaseVars :=
  ⟨P.ctrlVar t i.val, P.ctrlVar_lt ht i.isLt⟩

/-- Definitional unfolding of `TableauParams.wiresCtrl`. -/
lemma wiresCtrl_def (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) :
    P.wiresCtrl t ht i = ⟨P.ctrlVar t i.val, P.ctrlVar_lt ht i.isLt⟩ := rfl

@[simp]
lemma wiresCtrl_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) :
    (P.wiresCtrl t ht i).val = P.ctrlVar t i.val := rfl

/-- Wire vector for `headSym(t)`. -/
def wiresHead (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.headVar t i.val, P.headVar_lt ht i.isLt⟩

/-- Definitional unfolding of `TableauParams.wiresHead`. -/
lemma wiresHead_def (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) :
    P.wiresHead t ht i = ⟨P.headVar t i.val, P.headVar_lt ht i.isLt⟩ := rfl

@[simp]
lemma wiresHead_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) :
    (P.wiresHead t ht i).val = P.headVar t i.val := rfl

/-- Wire vector for `cell(t, k, j)`. -/
def wiresCell (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.cellVar t k.val j i.val, P.cellVar_lt ht k.isLt hj i.isLt⟩

/-- Definitional unfolding of `TableauParams.wiresCell`. -/
lemma wiresCell_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    P.wiresCell t ht k j hj i = ⟨P.cellVar t k.val j i.val, P.cellVar_lt ht k.isLt hj i.isLt⟩ := rfl

@[simp]
lemma wiresCell_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    (P.wiresCell t ht k j hj i).val = P.cellVar t k.val j i.val := rfl

/-- Concatenation of two `Fin`-indexed wire vectors. -/
def appendWires {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩

/-- Definitional unfolding of `TableauParams.appendWires`. -/
lemma appendWires_def {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    appendWires u v i = if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩ := rfl

@[simp]
lemma appendWires_val {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (appendWires u v i).val =
      if h : i.val < m₁ then (u ⟨i.val, h⟩).val else (v ⟨i.val - m₁, by omega⟩).val := by
  dsimp only [appendWires]; split_ifs <;> rfl

/-- Left projection of `appendWires` composed with an assignment `base`. -/
lemma comp_appendWires_left {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ appendWires u v) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
        base (u i) := by
  simp [Function.comp_apply, appendWires, i.isLt]

/-- Right projection of `appendWires` composed with an assignment `base`. -/
lemma comp_appendWires_right {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ appendWires u v) ⟨m₁ + i.val, Nat.add_lt_add_left i.isLt _⟩ = base (v i) := by
  simp [Function.comp_apply, appendWires, show ¬ (m₁ + i.val < m₁) by omega]

/-- Wire vector `(ctrl(t), headSym(t), ctrl(t+1))` for `microRelCtrl`. -/
def wiresCtrlStep (t : ℕ) (ht : t < P.T) :
    Fin (2 * microBCtrl P.M + microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.val < microBCtrl P.M then P.wiresCtrl t (Nat.le_of_lt ht) ⟨i.val, h1⟩
  else if h2 : i.val < microBCtrl P.M + microBSym P.M then
    P.wiresHead t (Nat.le_of_lt ht) ⟨i.val - microBCtrl P.M, by omega⟩
  else P.wiresCtrl (t + 1) ht ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩

/-- Definitional unfolding of `TableauParams.wiresCtrlStep`. -/
lemma wiresCtrlStep_def (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    P.wiresCtrlStep t ht i =
      if h1 : i.val < microBCtrl P.M then P.wiresCtrl t (Nat.le_of_lt ht) ⟨i.val, h1⟩
      else if h2 : i.val < microBCtrl P.M + microBSym P.M then
        P.wiresHead t (Nat.le_of_lt ht) ⟨i.val - microBCtrl P.M, by omega⟩
      else P.wiresCtrl (t + 1) ht ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp]
lemma wiresCtrlStep_val (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    (P.wiresCtrlStep t ht i).val =
      if i.val < microBCtrl P.M then P.ctrlVar t i.val
      else if i.val < microBCtrl P.M + microBSym P.M then P.headVar t (i.val - microBCtrl P.M)
      else P.ctrlVar (t + 1) (i.val - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresCtrlStep, wiresCtrl, wiresHead]; split_ifs <;> rfl

/-- Wire vector `(ctrl(t), headSym(t), cell(t, k, 0))` for `microRelHead k`. -/
def wiresHeadCheck (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (microBCtrl P.M + 2 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.val < microBCtrl P.M then P.wiresCtrl t ht ⟨i.val, h1⟩
  else if h2 : i.val < microBCtrl P.M + microBSym P.M then
    P.wiresHead t ht ⟨i.val - microBCtrl P.M, by omega⟩
  else P.wiresCell t ht k 0 P.S_pos ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩

/-- Definitional unfolding of `TableauParams.wiresHeadCheck`. -/
lemma wiresHeadCheck_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    P.wiresHeadCheck t ht k i =
      if h1 : i.val < microBCtrl P.M then P.wiresCtrl t ht ⟨i.val, h1⟩
      else if h2 : i.val < microBCtrl P.M + microBSym P.M then
        P.wiresHead t ht ⟨i.val - microBCtrl P.M, by omega⟩
      else P.wiresCell t ht k 0 P.S_pos ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp]
lemma wiresHeadCheck_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    (P.wiresHeadCheck t ht k i).val =
      if i.val < microBCtrl P.M then P.ctrlVar t i.val
      else if i.val < microBCtrl P.M + microBSym P.M then P.headVar t (i.val - microBCtrl P.M)
      else P.cellVar t k.val 0 (i.val - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresHeadCheck, wiresCtrl, wiresHead, wiresCell]; split_ifs <;> rfl

/-- Wire vector `(ctrl(t), cell(t,k,j-1), cell(t,k,j), cell(t,k,min(j+1,S-1)), cell(t+1,k,j))`
for `microRelCell k (j == 0) (j + 1 == S)`. Note that when `j = 0`, `j - 1 = 0` is ignored by
`microRelCell` (`isZero = true`), and when `j + 1 = S`, `min (j + 1) (S - 1) = S - 1` is ignored
by `microRelCell` (`isLast = true`). -/
def wiresCellStep (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (microBCtrl P.M + 4 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  let ht0 := Nat.le_of_lt ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.val < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.val, h0⟩
  else if h1 : i.val < microBCtrl P.M + microBSym P.M then
    P.wiresCell t ht0 k jLeft hjL ⟨i.val - microBCtrl P.M, by omega⟩
  else if h2 : i.val < microBCtrl P.M + 2 * microBSym P.M then
    P.wiresCell t ht0 k j hj ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩
  else if h3 : i.val < microBCtrl P.M + 3 * microBSym P.M then
    P.wiresCell t ht0 k jRight hjR ⟨i.val - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
  else P.wiresCell (t + 1) ht k j hj ⟨i.val - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩

/-- Definitional unfolding of `TableauParams.wiresCellStep`. -/
lemma wiresCellStep_def (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    P.wiresCellStep t ht k j hj i =
      let ht0 := Nat.le_of_lt ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.val < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.val, h0⟩
      else if h1 : i.val < microBCtrl P.M + microBSym P.M then
        P.wiresCell t ht0 k jLeft hjL ⟨i.val - microBCtrl P.M, by omega⟩
      else if h2 : i.val < microBCtrl P.M + 2 * microBSym P.M then
        P.wiresCell t ht0 k j hj ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩
      else if h3 : i.val < microBCtrl P.M + 3 * microBSym P.M then
        P.wiresCell t ht0 k jRight hjR ⟨i.val - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
      else P.wiresCell (t + 1) ht k j hj ⟨i.val - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩ :=
  rfl

@[simp]
lemma wiresCellStep_val (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    (P.wiresCellStep t ht k j hj i).val =
      if i.val < microBCtrl P.M then P.ctrlVar t i.val
      else if i.val < microBCtrl P.M + microBSym P.M then
        P.cellVar t k.val (j - 1) (i.val - microBCtrl P.M)
      else if i.val < microBCtrl P.M + 2 * microBSym P.M then
        P.cellVar t k.val j (i.val - (microBCtrl P.M + microBSym P.M))
      else if i.val < microBCtrl P.M + 3 * microBSym P.M then
        P.cellVar t k.val (if j + 1 < P.S then j + 1 else j)
          (i.val - (microBCtrl P.M + 2 * microBSym P.M))
      else P.cellVar (t + 1) k.val j (i.val - (microBCtrl P.M + 3 * microBSym P.M)) := by
  dsimp only [wiresCellStep, wiresCtrl, wiresCell]; split_ifs <;> rfl

/-- Initial cell gadget for `(k, j)` at `t = 0`:
- on stack `k₀`:
  - `j < inSyms.length`: fixed to `some inSyms[j]`;
  - `inSyms.length ≤ j < inSyms.length + Q`: `microRelWitnessCell` (`none` or `some (inR b)`);
  - `inSyms.length + Q ≤ j`: fixed to `none`;
- on all other stacks `k ≠ k₀`: fixed to `none`. -/
def initCellGadget (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : GSpec P.numBaseVars :=
  let w := P.wiresCell 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.inSyms.length then
      ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
    else if j < P.inSyms.length + P.Q then
      ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
    else
      ⟨microBSym P.M, microRelFixSym P.M none, w⟩
  else
    ⟨microBSym P.M, microRelFixSym P.M none, w⟩

/-- Definitional unfolding of `TableauParams.initCellGadget`. -/
lemma initCellGadget_def (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.initCellGadget k j hj =
      let w := P.wiresCell 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.inSyms.length then
          ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
        else if j < P.inSyms.length + P.Q then
          ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
        else
          ⟨microBSym P.M, microRelFixSym P.M none, w⟩
      else
        ⟨microBSym P.M, microRelFixSym P.M none, w⟩ := rfl

/-- Monotone witness-blankness gadgets on `k₀` at `t = 0` for `r + 1 < Q`
(`cell(0, k₀, n + r) = none → cell(0, k₀, n + r + 1) = none`). -/
def witnessBlankGadget (r : ℕ) (hr : r + 1 < P.Q) : GSpec P.numBaseVars :=
  have hj0 : P.inSyms.length + r < P.S := by have := P.hS; omega
  have hj1 : P.inSyms.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
    appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj0)
      (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1)) hj1)⟩

/-- Definitional unfolding of `TableauParams.witnessBlankGadget`. -/
lemma witnessBlankGadget_def (r : ℕ) (hr : r + 1 < P.Q) :
    P.witnessBlankGadget r hr =
      ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
        appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega))
          (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

/-- Gadgets at time step `t < T`: one `microRelCtrl`, `nK` head checks, and `nK * S` cell steps. -/
def stepGadgets (t : ℕ) (ht : t < P.T) : List (GSpec P.numBaseVars) :=
  (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
      P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
        P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.val == 0) (j.val + 1 == P.S),
          P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars))

/-- Definitional unfolding of `TableauParams.stepGadgets`. -/
lemma stepGadgets_def (t : ℕ) (ht : t < P.T) :
    P.stepGadgets t ht =
      (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
          P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
            P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.val == 0) (j.val +
                1 == P.S),
              P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars)) := rfl

/-- Complete ordered list of Boolean relation gadgets for the Cook–Levin tableau:
1. Initial control `ctrl(0)`
2. Initial stack cells `(0, k, j)` for `k < nK`, `j < S`
3. Monotone witness-blankness gadgets on `k₀` for `r < Q - 1`
4. Step transition gadgets for `t < T`
5. Final acceptance gadget at `(ctrl(T), cell(T, k₁, 0))`. -/
def tableauGadgets : List (GSpec P.numBaseVars) :=
  [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.initCellGadget k j.val j.isLt) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
    fun r _ ↦ by have := r.isLt; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.val t.isLt) ++
  [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
    appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩]

/-- Definitional unfolding of `TableauParams.tableauGadgets`. -/
lemma tableauGadgets_def :
    P.tableauGadgets =
      [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.initCellGadget k j.val j.isLt) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
        fun r _ ↦ by have := r.isLt; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.val t.isLt) ++
      [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
        appendWires (P.wiresCtrl P.T le_rfl)
          (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩] := rfl

/-- Every gadget in `P.tableauGadgets` uses at most `microAuxBound P.M P.inR P.isAcceptSym`
auxiliary variables. -/
theorem tableauGadgets_aux_le :
    ∀ g ∈ P.tableauGadgets,
      (compileBoolRel g.2.1).2 ≤ microAuxBound P.M P.inR P.isAcceptSym := by
  intro g hg
  simp only [tableauGadgets, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact compile_initCtrl_le P.M P.inR P.isAcceptSym
  · dsimp only [initCellGadget]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [ite_eq_left hk]
      by_cases h1 : j.val < P.inSyms.length
      · rw [dite_eq_left h1]; exact compile_fixSome_le P.M P.inR P.isAcceptSym _
      · rw [dite_eq_right h1]
        by_cases h2 : j.val < P.inSyms.length + P.Q
        · rw [ite_eq_left h2]; exact compile_witnessCell_le P.M P.inR P.isAcceptSym
        · rw [ite_eq_right h2]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
    · rw [ite_eq_right hk]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
  · exact compile_witnessBlank_le P.M P.inR P.isAcceptSym
  · simp only [stepGadgets, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact compile_ctrl_le P.M P.inR P.isAcceptSym
    · exact compile_head_le P.M P.inR P.isAcceptSym k
    · exact compile_cell_le P.M P.inR P.isAcceptSym k _ _
  · exact compile_accept_le P.M P.inR P.isAcceptSym

/-- The canonical 3-SAT instance produced by compiling `P.tableauGadgets`. -/
def tableauInstance : ThreeSATInstance :=
  instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets P.tableauGadgets_aux_le

/-- Definitional unfolding of `TableauParams.tableauInstance`. -/
lemma tableauInstance_def :
    P.tableauInstance =
      instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets
        P.tableauGadgets_aux_le := rfl

end TableauParams

end Computability

end
public section
open TemporalFiber.CookThree
namespace Computability

theorem ComputableInPolyTime.of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end Computability



/-!
# Parsimonious Tseitin Gadget Compilation and Slot Instantiation

Develops a parsimonious fixed-arity Boolean relation 3-CNF compiler
(`Computability.parsCompileBoolRel`, `Computability.parsCompiledClauses`,
`Computability.parsInstGadgetList`) whose compiled clauses preserve the exact cardinality of
satisfying assignments (`Computability.parsInstGadgetListEquiv`,
`Computability.natCard_parsInstGadgetList`) by uniquely fixing every Tseitin auxiliary bit and
padding every unused slot variable to `false`.

## Main declarations

- **Parsimonious Tseitin compiler**: `Computability.gadgetLitNeg`,
  `Computability.parsSplitRawClause`, `Computability.parsSplitRawCNF`,
  `Computability.parsCompileBoolRel`, `Computability.parsCompileBoolRel_spec`,
  `Computability.parsPadClauses`, `Computability.parsCompiledClauses`,
  `Computability.parsCompiledClauses_spec`.
- **Parsimonious gadget-list instantiation**: `Computability.parsInstSlot`,
  `Computability.parsInstGadgetList`, `Computability.encode_parsInstGadgetList`,
  `Computability.parsInstGadgetListEquiv`, `Computability.natCard_parsInstGadgetList`.
-/



namespace Computability

/-! ### Section 1: Parsimonious Tseitin Compilation and Slot Padding -/

/-- Boolean negation of a gadget literal. -/
@[expose] def gadgetLitNeg {M : ℕ} (l : GadgetLit M) : GadgetLit M :=
  (l.1, !l.2)

/-- Definitional unfolding of `Computability.gadgetLitNeg`. -/
lemma gadgetLitNeg_def {M : ℕ} (l : GadgetLit M) : gadgetLitNeg l = (l.1, !l.2) := rfl

@[simp, grind =]
lemma evalGadgetLit_gadgetLitNeg {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) :
    evalGadgetLit w aux (gadgetLitNeg l) = !(evalGadgetLit w aux l) := by
  rcases l with ⟨_ | _, p⟩ <;> cases p <;> simp [gadgetLitNeg]

@[simp, grind =]
lemma litAuxLt_gadgetLitNeg {M : ℕ} (k : ℕ) (l : GadgetLit M) :
    litAuxLt k (gadgetLitNeg l) ↔ litAuxLt k l := by
  rcases l with ⟨_ | _, _⟩ <;> simp [gadgetLitNeg]

private def evalRawClause' {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (GadgetLit M)) : Bool :=
  ls.any (evalGadgetLit w aux)

private lemma pars_litAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : GadgetLit M}
    (hl : litAuxLt k₁ l) : litAuxLt k₂ l := by
  rcases l with ⟨_ | a, _⟩
  · trivial
  · exact lt_of_lt_of_le (show a < k₁ from hl) h

private lemma pars_clauseAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : GadgetClause M}
    (hc : clauseAuxLt k₁ c) : clauseAuxLt k₂ c :=
  ⟨pars_litAuxLt_mono h hc.1, pars_litAuxLt_mono h hc.2.1, pars_litAuxLt_mono h hc.2.2⟩

private lemma pars_evalGadgetLit_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : GadgetLit M} (hl : litAuxLt k l) :
    evalGadgetLit w a₁ l = evalGadgetLit w a₂ l := by
  rcases l with ⟨_ | a, _⟩
  · rfl
  · rw [evalGadgetLit_inr, evalGadgetLit_inr, h a hl]

private lemma pars_evalGadgetClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : GadgetClause M} (hc : clauseAuxLt k c) :
    evalGadgetClause w a₁ c = evalGadgetClause w a₂ c := by
  rw [evalGadgetClause_def, evalGadgetClause_def, pars_evalGadgetLit_congr h hc.1,
    pars_evalGadgetLit_congr h hc.2.1, pars_evalGadgetLit_congr h hc.2.2]

private lemma evalRawClause'_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (GadgetLit M)} (hls : ∀ l ∈ ls, litAuxLt k l) :
    evalRawClause' w a₁ ls = evalRawClause' w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalRawClause', List.any_cons, pars_evalGadgetLit_congr h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

private lemma allAssignments_zero_eq : allAssignments 0 = [Fin.elim0] := rfl

private lemma allAssignments_succ_eq (M : ℕ) :
    allAssignments (M + 1) =
      (allAssignments M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f] := rfl

private lemma pars_mem_allAssignments {M : ℕ} (w : Fin M → Bool) : w ∈ allAssignments M := by
  induction M with
  | zero =>
    rw [allAssignments_zero_eq]
    simp [show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | succ M ih =>
    rw [allAssignments_succ_eq, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, ih (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

/-- Parsimonious Tseitin splitting of an arbitrary-length disjunctive clause `ls` into 3-literal
clauses: every step `l₁ :: l₂ :: l₃ :: l₄ :: rest` emits the three definition clauses
`l₁ ∨ l₂ ∨ z`, `¬l₁ ∨ ¬z ∨ ¬z`, and `¬l₂ ∨ ¬z ∨ ¬z`, uniquely determining `z = ¬(l₁ ∨ l₂)`. -/
def parsSplitRawClause {M : ℕ} (ls : List (GadgetLit M)) (nxt : ℕ) :
    List (GadgetClause M) × ℕ :=
  match ls with
  | [] =>
    ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
      ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := parsSplitRawClause ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) ::
      (gadgetLitNeg l₁, (.inr nxt, false), (.inr nxt, false)) ::
      (gadgetLitNeg l₂, (.inr nxt, false), (.inr nxt, false)) :: res.1, res.2)
termination_by ls.length

private lemma parsSplitSingle_spec {M : ℕ} {ls : List (GadgetLit M)} {c₀ : GadgetClause M} {nxt : ℕ}
    (hc₀ : clauseAuxLt nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      evalGadgetClause w aux c₀ = evalRawClause' w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], clauseAuxLt nxt c) ∧
      (∀ (w : Fin M → Bool) (aux aux' : ℕ → Bool),
        (∀ j < nxt, aux' j = aux j) → (∀ c ∈ [c₀], evalGadgetClause w aux' c = true) →
        evalRawClause' w aux ls = true) ∧
      (∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        evalRawClause' w aux ls = true →
        ∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], evalGadgetClause w aux' c = true) ∧
      (∀ (w : Fin M → Bool) (aux₁ aux₂ : ℕ → Bool),
        (∀ j < nxt, aux₁ j = aux₂ j) →
        (∀ c ∈ [c₀], evalGadgetClause w aux₁ c = true) →
        (∀ c ∈ [c₀], evalGadgetClause w aux₂ c = true) →
        ∀ j < nxt, aux₁ j = aux₂ j) :=
  ⟨le_rfl, fun _ hc ↦ (List.mem_singleton.mp hc) ▸ hc₀,
    fun w aux aux' hpre hall ↦ by
      have h := hall c₀ (List.mem_cons_self ..)
      rwa [pars_evalGadgetClause_congr hpre hc₀, hev] at h,
    fun w aux h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
      rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩,
    fun _ _ _ hpre _ _ ↦ hpre⟩

private lemma bool_pin_aux (a b x : Bool)
    (ha : (a || b || (x == true)) = true)
    (hb : (!a || (x == false) || (x == false)) = true)
    (hc : (!b || (x == false) || (x == false)) = true) :
    x = !(a || b) := by
  revert a b x ha hb hc; decide

private lemma bool_step_sound (a b x r : Bool)
    (ha : (a || b || (x == true)) = true)
    (htl : ((x == false) || r) = true) : (a || (b || r)) = true := by
  revert a b x r ha htl; decide

private lemma bool_step_comp (a b r : Bool) (h : (a || (b || r)) = true) :
    ((!(a || b) == false) || r) = true := by
  revert a b r h; decide

private lemma bool_clause1_ok (a b : Bool) : (a || b || (!(a || b) == true)) = true := by
  cases a <;> cases b <;> rfl

private lemma bool_clause2_ok (a b : Bool) :
    (!a || (!(a || b) == false) || (!(a || b) == false)) = true := by
  cases a <;> cases b <;> rfl

private lemma bool_clause3_ok (a b : Bool) :
    (!b || (!(a || b) == false) || (!(a || b) == false)) = true := by
  cases a <;> cases b <;> rfl

private lemma parsSplitRawClause_spec {M : ℕ} :
    ∀ (ls : List (GadgetLit M)) (nxt : ℕ), (∀ l ∈ ls, litAuxLt nxt l) →
      nxt ≤ (parsSplitRawClause ls nxt).2 ∧
      (∀ c ∈ (parsSplitRawClause ls nxt).1, clauseAuxLt (parsSplitRawClause ls nxt).2 c) ∧
      (∀ (w : Fin M → Bool) (aux aux' : ℕ → Bool),
        (∀ j < nxt, aux' j = aux j) →
        (∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux' c = true) →
        evalRawClause' w aux ls = true) ∧
      (∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        evalRawClause' w aux ls = true →
        ∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux' c = true) ∧
      (∀ (w : Fin M → Bool) (aux₁ aux₂ : ℕ → Bool),
        (∀ j < nxt, aux₁ j = aux₂ j) →
        (∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux₁ c = true) →
        (∀ c ∈ (parsSplitRawClause ls nxt).1, evalGadgetClause w aux₂ c = true) →
        ∀ j < (parsSplitRawClause ls nxt).2, aux₁ j = aux₂ j)
  | [], nxt, _ => by
    rw [parsSplitRawClause]; dsimp only
    have hs := Nat.lt_succ_self nxt
    have hcontra : ∀ (w : Fin M → Bool) (aux' : ℕ → Bool),
        (∀ c ∈ [((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
          ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))],
          evalGadgetClause w aux' c = true) → False := fun w aux' h ↦ by
      have h1 := h _ (List.mem_cons_self ..)
      have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [evalGadgetClause_def, evalGadgetLit_inr] at h1 h2
      simp only [Bool.or_self, beq_iff_eq] at h1 h2
      exact Bool.noConfusion (h1.symm.trans h2)
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w _ aux' _ h ↦ (hcontra w aux' h).elim,
      fun _ _ h ↦ by simp [evalRawClause'] at h,
      fun w aux₁ _ _ h _ ↦ (hcontra w aux₁ h).elim⟩
  | [l], nxt, hl => by
    rw [parsSplitRawClause]
    have h := hl l (by simp)
    exact parsSplitSingle_spec ⟨h, h, h⟩ fun _ _ ↦ by
      rw [evalGadgetClause_def]; simp [evalRawClause']
  | [l₁, l₂], nxt, hl => by
    rw [parsSplitRawClause]
    exact parsSplitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩
      fun _ _ ↦ by rw [evalGadgetClause_def]; simp [evalRawClause']
  | [l₁, l₂, l₃], nxt, hl => by
    rw [parsSplitRawClause]
    exact parsSplitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩
      fun _ _ ↦ by rw [evalGadgetClause_def]; simp [evalRawClause', Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, litAuxLt (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        pars_litAuxLt_mono (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hsound, hcomp, huniq⟩ :=
      parsSplitRawClause_spec ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp)
    have h2 := hl l₂ (by simp)
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, litAuxLt nxt l := fun l hm ↦ hl l (by simp [hm])
    have hc1_lt : clauseAuxLt (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨pars_litAuxLt_mono (Nat.le_succ nxt) h1, pars_litAuxLt_mono (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have hc2_lt : clauseAuxLt (nxt + 1) (gadgetLitNeg l₁, (.inr nxt, false), (.inr nxt, false)) :=
      ⟨(litAuxLt_gadgetLitNeg _ _).mpr (pars_litAuxLt_mono (Nat.le_succ nxt) h1),
        Nat.lt_succ_self nxt, Nat.lt_succ_self nxt⟩
    have hc3_lt : clauseAuxLt (nxt + 1) (gadgetLitNeg l₂, (.inr nxt, false), (.inr nxt, false)) :=
      ⟨(litAuxLt_gadgetLitNeg _ _).mpr (pars_litAuxLt_mono (Nat.le_succ nxt) h2),
        Nat.lt_succ_self nxt, Nat.lt_succ_self nxt⟩
    have hpin : ∀ (w : Fin M → Bool) (aux' : ℕ → Bool),
        evalGadgetClause w aux' (l₁, l₂, (.inr nxt, true)) = true →
        evalGadgetClause w aux' (gadgetLitNeg l₁, (.inr nxt, false), (.inr nxt, false)) = true →
        evalGadgetClause w aux' (gadgetLitNeg l₂, (.inr nxt, false), (.inr nxt, false)) = true →
        aux' nxt = !(evalGadgetLit w aux' l₁ || evalGadgetLit w aux' l₂) := by
      intro w aux' ha hb hc
      rw [evalGadgetClause_def, evalGadgetLit_inr] at ha
      rw [evalGadgetClause_def, evalGadgetLit_gadgetLitNeg, evalGadgetLit_inr] at hb hc
      exact bool_pin_aux _ _ _ ha hb hc
    rw [parsSplitRawClause]
    dsimp only
    refine ⟨by omega, fun c hc ↦ ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact pars_clauseAuxLt_mono hle hc1_lt
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact pars_clauseAuxLt_mono hle hc2_lt
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact pars_clauseAuxLt_mono hle hc3_lt
          · exact hbound c hc
    · intro w aux aux' hpre hall
      have ha := hall _ (List.mem_cons_self ..)
      have htl := hsound w aux' aux' (fun _ _ ↦ rfl)
        (fun c hc ↦ hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hc))))
      rw [evalRawClause', List.any_cons] at htl
      rw [evalRawClause', List.any_cons, List.any_cons,
        pars_evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h1,
        pars_evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h2, ← evalRawClause',
        ← evalRawClause'_congr (w := w) hpre htl_lt]
      rw [evalGadgetClause_def, evalGadgetLit_inr] at ha
      dsimp only at ha
      rw [evalGadgetLit_inr, ← evalRawClause'] at htl
      exact bool_step_sound _ _ _ _ ha htl
    · intro w aux hev
      let y : Bool := !(evalGadgetLit w aux l₁ || evalGadgetLit w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : evalRawClause' w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [evalRawClause', List.any_cons, ← evalRawClause',
          evalRawClause'_congr (w := w) h1pre htl_lt, evalGadgetLit_inr]
        dsimp only [aux1]
        rw [Function.update_self]
        rw [evalRawClause', List.any_cons, List.any_cons, ← evalRawClause'] at hev
        exact bool_step_comp _ _ _ hev
      obtain ⟨aux', hpre', hall'⟩ := hcomp w aux1 hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      have hpre_all : ∀ j < nxt, aux' j = aux j := fun j hj ↦
        (hpre' j (by omega)).trans (h1pre j hj)
      have haux'_nxt : aux' nxt = y :=
        (hpre' nxt (Nat.lt_succ_self nxt)).trans (Function.update_self nxt y aux)
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [evalGadgetClause_def, pars_evalGadgetLit_congr hpre_all h1, pars_evalGadgetLit_congr hpre_all h2,
          evalGadgetLit_inr, haux'_nxt]
        exact bool_clause1_ok _ _
      · rcases List.mem_cons.mp hc with rfl | hc
        · rw [evalGadgetClause_def, evalGadgetLit_gadgetLitNeg, pars_evalGadgetLit_congr hpre_all h1,
            evalGadgetLit_inr, haux'_nxt]
          exact bool_clause2_ok _ _
        · rcases List.mem_cons.mp hc with rfl | hc
          · rw [evalGadgetClause_def, evalGadgetLit_gadgetLitNeg, pars_evalGadgetLit_congr hpre_all h2,
              evalGadgetLit_inr, haux'_nxt]
            exact bool_clause3_ok _ _
          · exact hall' c hc
    · intro w aux₁ aux₂ hpre hall₁ hall₂
      have htl_fn := huniq w aux₁ aux₂ fun j hj ↦ ?_
      · exact htl_fn
          (fun c hc ↦ hall₁ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hc))))
          (fun c hc ↦ hall₂ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hc))))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
        · exact hpre j hj_lt
        · have hp1 := hpin w aux₁ (hall₁ _ (List.mem_cons_self ..))
            (hall₁ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (hall₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          have hp2 := hpin w aux₂ (hall₂ _ (List.mem_cons_self ..))
            (hall₂ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (hall₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          rw [hp1, hp2, pars_evalGadgetLit_congr hpre h1, pars_evalGadgetLit_congr hpre h2]
termination_by ls => ls.length

/-- Splits a list of arbitrary-width disjunctive clauses into a parsimonious 3-CNF gadget. -/
def parsSplitRawCNF {M : ℕ} : List (List (GadgetLit M)) → ℕ → List (GadgetClause M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := parsSplitRawClause cl nxt
    let r2 := parsSplitRawCNF cls r1.2
    (r1.1 ++ r2.1, r2.2)

private lemma parsSplitRawCNF_spec {M : ℕ} (cls : List (List (GadgetLit M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, litAuxLt nxt l) →
      nxt ≤ (parsSplitRawCNF cls nxt).2 ∧
      (∀ c ∈ (parsSplitRawCNF cls nxt).1, clauseAuxLt (parsSplitRawCNF cls nxt).2 c) ∧
      (∀ (w : Fin M → Bool) (aux aux' : ℕ → Bool),
        (∀ j < nxt, aux' j = aux j) →
        (∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) →
        ∀ cl ∈ cls, evalRawClause' w aux cl = true) ∧
      (∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∀ cl ∈ cls, evalRawClause' w aux cl = true) →
        ∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) ∧
      (∀ (w : Fin M → Bool) (aux₁ aux₂ : ℕ → Bool),
        (∀ j < nxt, aux₁ j = aux₂ j) →
        (∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux₁ c = true) →
        (∀ c ∈ (parsSplitRawCNF cls nxt).1, evalGadgetClause w aux₂ c = true) →
        ∀ j < (parsSplitRawCNF cls nxt).2, aux₁ j = aux₂ j) := by
  induction cls with
  | nil =>
    intro nxt _
    exact ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ _ _ _ _ hc ↦ (List.not_mem_nil hc).elim,
      fun _ aux _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩,
      fun _ _ _ h _ _ ↦ h⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hsound1, hcomp1, huniq1⟩ :=
      parsSplitRawClause_spec cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hsound2, hcomp2, huniq2⟩ :=
      ih (parsSplitRawClause cl nxt).2 fun c hc l hl ↦
        pars_litAuxLt_mono hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    rw [parsSplitRawCNF]
    dsimp only
    refine ⟨le_trans hle1 hle2,
      fun c hc ↦ (List.mem_append.mp hc).elim (fun h ↦ pars_clauseAuxLt_mono hle2 (hb1 c h)) (hb2 c),
      fun w aux aux' hpre hall c hc ↦ ?_,
      fun w aux hall ↦ ?_,
      fun w aux₁ aux₂ hpre hall₁ hall₂ ↦ ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hsound1 w aux aux' hpre fun g hg ↦ hall g (List.mem_append_left _ hg)
      · have hsub := hsound2 w aux' aux' (fun _ _ ↦ rfl)
          (fun g hg ↦ hall g (List.mem_append_right _ hg)) c hc
        rwa [evalRawClause'_congr hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · obtain ⟨aux1, hpre1, hall1⟩ := hcomp1 w aux (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := hcomp2 w aux1 fun c hc ↦ by
        rw [evalRawClause'_congr hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [pars_evalGadgetClause_congr hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc
    · have hmid : ∀ j < (parsSplitRawClause cl nxt).2, aux₁ j = aux₂ j :=
        huniq1 w aux₁ aux₂ hpre
          (fun g hg ↦ hall₁ g (List.mem_append_left _ hg))
          (fun g hg ↦ hall₂ g (List.mem_append_left _ hg))
      exact huniq2 w aux₁ aux₂ hmid
        (fun g hg ↦ hall₁ g (List.mem_append_right _ hg))
        (fun g hg ↦ hall₂ g (List.mem_append_right _ hg))

/-- Compiles an `M`-ary Boolean relation `R : (Fin M → Bool) → Bool` into a parsimonious finite
3-CNF gadget `(clauses, numAux)` whose auxiliary variables `Fin numAux` are uniquely determined
whenever `R w = true`. -/
@[expose] def parsCompileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool) :
    List (GadgetClause M) × ℕ :=
  parsSplitRawCNF ((allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

/-- Evaluates a finite auxiliary vector `aux : Fin K → Bool` padded with `false` above `K`. -/
@[expose] def finAuxFun {K : ℕ} (aux : Fin K → Bool) (a : ℕ) : Bool :=
  if ha : a < K then aux ⟨a, ha⟩ else false

/-- Correctness and uniqueness of `parsCompileBoolRel`: all auxiliary indices are
`< (parsCompileBoolRel R).2`, and `R w = true` iff there exists a unique
`aux : Fin (parsCompileBoolRel R).2 → Bool` satisfying every compiled clause. -/
theorem parsCompileBoolRel_spec {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (parsCompileBoolRel R).1, clauseAuxLt (parsCompileBoolRel R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃! aux : Fin (parsCompileBoolRel R).2 → Bool,
        ∀ c ∈ (parsCompileBoolRel R).1, evalGadgetClause w (finAuxFun aux) c = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩
    split_ifs at ha
    have hcl' := Option.some.inj ha
    subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
    trivial
  have ⟨_, hb, hsound, hcomp, huniq⟩ := parsSplitRawCNF_spec raw 0 hlt
  change (∀ c ∈ (parsSplitRawCNF raw 0).1, clauseAuxLt (parsSplitRawCNF raw 0).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃! aux : Fin (parsSplitRawCNF raw 0).2 → Bool,
        ∀ c ∈ (parsSplitRawCNF raw 0).1, evalGadgetClause w (finAuxFun aux) c = true
  refine ⟨hb, fun w ↦ ?_⟩
  have hraw : R w = true ↔ ∀ cl ∈ raw, evalRawClause' w (fun _ ↦ false) cl = true := by
    constructor
    · intro hRw cl hcl
      rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩
      split_ifs at ha with hRa
      have hcl' := Option.some.inj ha
      subst hcl'
      have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
        by_contra hall
        exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
      refine List.any_eq_true.mpr
        ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      change (w i == !(a i)) = true
      cases hwi : w i <;> cases hai : a i <;>
        (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
    · intro hall
      by_contra hRw
      have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
        List.mem_filterMap.mpr ⟨w, pars_mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
      rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
      rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      change (w i == !(w i)) = true at hlt'
      cases hwi : w i <;> simp [hwi] at hlt'
  constructor
  · intro hRw
    obtain ⟨aux₀, _, hall₀⟩ := hcomp w (fun _ ↦ false) (hraw.mp hRw)
    let aux : Fin (parsSplitRawCNF raw 0).2 → Bool := fun a ↦ aux₀ a.val
    refine ⟨aux, fun c hc ↦ ?_, fun aux' haux' ↦ funext fun a ↦ ?_⟩
    · rw [pars_evalGadgetClause_congr (a₂ := aux₀) (fun j hj ↦ by simp [finAuxFun, aux, hj]) (hb c hc)]
      exact hall₀ c hc
    · have hagree := huniq w (finAuxFun aux') (finAuxFun aux)
        (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
        haux' (fun c hc ↦ by
          rw [pars_evalGadgetClause_congr (a₂ := aux₀) (fun j hj ↦ by simp [finAuxFun, aux, hj])
            (hb c hc)]
          exact hall₀ c hc) a.val a.isLt
      simpa [finAuxFun, a.isLt] using hagree
  · rintro ⟨aux, haux, _⟩
    exact hraw.mpr (hsound w (fun _ ↦ false) (finAuxFun aux)
      (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) haux)

/-- Padding unit-false clauses `¬z ∨ ¬z ∨ ¬z` fixing every auxiliary index `a ∈ [k, B)` to
`false`. -/
@[expose] def parsPadClauses {M : ℕ} (k B : ℕ) : List (GadgetClause M) :=
  (List.range (B - k)).map fun d ↦
    ((.inr (k + d), false), (.inr (k + d), false), (.inr (k + d), false))

/-- Compiled clauses of `R` padded to uniform auxiliary slot width `B`. -/
@[expose] def parsCompiledClauses {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool) :
    List (GadgetClause M) :=
  let res := parsCompileBoolRel R
  res.1 ++ parsPadClauses res.2 B

/-- All clauses in `parsCompiledClauses B R` have auxiliary variable indices strictly below `B`
whenever `(parsCompileBoolRel R).2 ≤ B`. -/
lemma parsCompiledClauses_auxLt {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool)
    (hB : (parsCompileBoolRel R).2 ≤ B) :
    ∀ c ∈ parsCompiledClauses B R, clauseAuxLt B c := by
  intro c hc
  rw [parsCompiledClauses] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact pars_clauseAuxLt_mono hB ((parsCompileBoolRel_spec R).1 c hc)
  · rw [parsPadClauses, List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    have hd_lt : (parsCompileBoolRel R).2 + d < B := by
      have := List.mem_range.mp hd
      omega
    exact ⟨hd_lt, hd_lt, hd_lt⟩

/-- Direct soundness extraction for `parsCompileBoolRel`: any auxiliary vector satisfying
`(parsCompileBoolRel R).1` on `w` witnesses `R w = true`. -/
lemma eval_of_parsCompileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool)
    (w : Fin M → Bool) (aux : Fin (parsCompileBoolRel R).2 → Bool)
    (hsat : ∀ c ∈ (parsCompileBoolRel R).1, evalGadgetClause w (finAuxFun aux) c = true) :
    R w = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩
    split_ifs at ha
    have hcl' := Option.some.inj ha
    subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
    trivial
  have hsound := (parsSplitRawCNF_spec raw 0 hlt).2.2.1 w (fun _ ↦ false) (finAuxFun aux)
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) hsat
  by_contra hRw
  have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
    List.mem_filterMap.mpr ⟨w, pars_mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
  rcases List.any_eq_true.mp (hsound _ hmem) with ⟨l, hl, hlt'⟩
  rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
  change (w i == !(w i)) = true at hlt'
  cases hwi : w i <;> simp [hwi] at hlt'

/-- Parsimony and exactness of `parsCompiledClauses B R` at uniform auxiliary width `B`:
`R w = true` iff there exists a unique `aux : Fin B → Bool` satisfying every clause. -/
theorem parsCompiledClauses_spec {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool)
    (hB : (parsCompileBoolRel R).2 ≤ B) (w : Fin M → Bool) :
    R w = true ↔
      ∃! aux : Fin B → Bool,
        ∀ c ∈ parsCompiledClauses B R, evalGadgetClause w (finAuxFun aux) c = true := by
  have ⟨hb, hspec⟩ := parsCompileBoolRel_spec R
  constructor
  · intro hRw
    obtain ⟨aux₀, haux₀, huniq₀⟩ := (hspec w).mp hRw
    let aux : Fin B → Bool := fun a ↦
      if ha : a.val < (parsCompileBoolRel R).2 then aux₀ ⟨a.val, ha⟩ else false
    have hfin : ∀ j < (parsCompileBoolRel R).2, finAuxFun aux j = finAuxFun aux₀ j :=
      fun j hj ↦ by simp [finAuxFun, aux, hj, lt_of_lt_of_le hj hB]
    refine ⟨aux, fun c hc ↦ ?_, fun aux' haux' ↦ funext fun a ↦ ?_⟩
    · rw [parsCompiledClauses] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [pars_evalGadgetClause_congr hfin (hb c hc)]
        exact haux₀ c hc
      · rw [parsPadClauses, List.mem_map] at hc
        rcases hc with ⟨d, hd, rfl⟩
        have hltB : (parsCompileBoolRel R).2 + d < B := by
          have := List.mem_range.mp hd; omega
        have hnlt : ¬ ((parsCompileBoolRel R).2 + d < (parsCompileBoolRel R).2) := by omega
        rw [evalGadgetClause_def, evalGadgetLit_inr]
        simp [finAuxFun, aux, hltB, hnlt]
    · by_cases ha : a.val < (parsCompileBoolRel R).2
      · let aux'₀ : Fin (parsCompileBoolRel R).2 → Bool :=
          fun b ↦ aux' ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
        have hsat' : ∀ c ∈ (parsCompileBoolRel R).1,
            evalGadgetClause w (finAuxFun aux'₀) c = true := fun c hc ↦ by
          have hc' := haux' c (by rw [parsCompiledClauses]; exact List.mem_append_left _ hc)
          have hcong : evalGadgetClause w (finAuxFun aux'₀) c =
              evalGadgetClause w (finAuxFun aux') c :=
            pars_evalGadgetClause_congr (fun j hj ↦ by
              have hlt : j < B := lt_of_lt_of_le hj hB
              simp [finAuxFun, aux'₀, hj, hlt]) (hb c hc)
          exact hcong.trans hc'
        have heq₀ := huniq₀ aux'₀ hsat'
        have ha_eq : aux'₀ ⟨a.val, ha⟩ = aux₀ ⟨a.val, ha⟩ := congrFun heq₀ ⟨a.val, ha⟩
        simpa [aux, aux'₀, ha] using ha_eq
      · let d := a.val - (parsCompileBoolRel R).2
        have hd_mem : d ∈ List.range (B - (parsCompileBoolRel R).2) :=
          List.mem_range.mpr (by omega)
        have hpad : ((.inr a.val, false), (.inr a.val, false), (.inr a.val, false)) ∈
            parsCompiledClauses B R := by
          rw [parsCompiledClauses]
          refine List.mem_append_right _ (List.mem_map.mpr ⟨d, hd_mem, ?_⟩)
          have hadd : (parsCompileBoolRel R).2 + d = a.val := by dsimp only [d]; omega
          rw [hadd]
        have hpc := haux' _ hpad
        rw [evalGadgetClause_def, evalGadgetLit_inr] at hpc
        simp only [Bool.or_self, finAuxFun, a.isLt, ↓reduceDIte, beq_false,
          Bool.not_eq_true'] at hpc
        simpa [aux, ha] using hpc
  · rintro ⟨aux, haux, _⟩
    let aux₀ : Fin (parsCompileBoolRel R).2 → Bool := fun b ↦ aux ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
    have hfin : ∀ j < (parsCompileBoolRel R).2, finAuxFun aux₀ j = finAuxFun aux j :=
      fun j hj ↦ by
        have hlt : j < B := lt_of_lt_of_le hj hB
        simp [finAuxFun, aux₀, hj, hlt]
    exact eval_of_parsCompileBoolRel R w aux₀ fun c hc ↦ by
      rw [pars_evalGadgetClause_congr hfin (hb c hc)]
      exact haux c (by rw [parsCompiledClauses]; exact List.mem_append_left _ hc)

/-- Direct soundness extraction for `parsCompiledClauses`: any auxiliary vector satisfying
`parsCompiledClauses B R` on `w` witnesses `R w = true`. -/
lemma eval_of_parsCompiledClauses {M : ℕ} (B : ℕ) (R : (Fin M → Bool) → Bool)
    (hB : (parsCompileBoolRel R).2 ≤ B) (w : Fin M → Bool) (aux : Fin B → Bool)
    (hsat : ∀ c ∈ parsCompiledClauses B R, evalGadgetClause w (finAuxFun aux) c = true) :
    R w = true := by
  let aux₀ : Fin (parsCompileBoolRel R).2 → Bool := fun b ↦ aux ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
  have hb := (parsCompileBoolRel_spec R).1
  have hfin : ∀ j < (parsCompileBoolRel R).2, finAuxFun aux₀ j = finAuxFun aux j :=
    fun j hj ↦ by
      have hlt : j < B := lt_of_lt_of_le hj hB
      simp [finAuxFun, aux₀, hj, hlt]
  exact eval_of_parsCompileBoolRel R w aux₀ fun c hc ↦ by
    rw [pars_evalGadgetClause_congr hfin (hb c hc)]
    exact hsat c (by rw [parsCompiledClauses]; exact List.mem_append_left _ hc)

/-! ### Section 3: Parsimonious Slot-List Instantiation & Bijection -/

/-- Instantiates one parsimonious slot `(g, s)` into concrete 3-SAT clauses using
`parsCompiledClauses B g.2.1`. -/
@[expose] def parsInstSlot {N₀ : ℕ} (B len : ℕ) (g : GSpec N₀) (s : ℕ)
    (hb : (parsCompileBoolRel g.2.1).2 ≤ B) (hs : s < len) :
    List (ThreeSATClause (N₀ + len * B)) :=
  instantiateGadget (parsCompiledClauses B g.2.1) B
    (parsCompiledClauses_auxLt B g.2.1 hb) (fun i ↦ (g.2.2 i).val)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _))
    (N₀ + s * B) (slot_aux_bound le_rfl hs)

/-- Instantiates a list of Boolean constraint gadgets `gs` over `N₀` base variables into a single
parsimonious `ThreeSATInstance` with `N₀ + gs.length * B` variables. -/
@[expose] def parsInstGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) : ThreeSATInstance :=
  ⟨N₀ + gs.length * B,
    (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      parsInstSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩

/-- Definitional unfolding of `Computability.parsInstGadgetList`. -/
lemma parsInstGadgetList_def {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    parsInstGadgetList B gs hB =
      ⟨N₀ + gs.length * B,
        (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
          parsInstSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
        (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩ := rfl

private lemma encode_instantiateGadget' {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((instantiateGadget cs k hcs wires hw auxBase hk).flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      encodeGadget cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, clauseAuxLt k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt k l),
        encodeUnaryNat (instantiateGadgetLit wires hw auxBase k hk l hl).1.val ++
          encodeUnaryNat (cond (instantiateGadgetLit wires hw auxBase k hk l hl).2 1 0) =
          encodeGadgetLit wires auxBase l := by
      rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((instantiateGadget cs k hcs' wires hw auxBase hk).flatMap _) =
      (encodeGadgetLit wires auxBase c.1 ++ encodeGadgetLit wires auxBase c.2.1 ++
        encodeGadgetLit wires auxBase c.2.2) ++ encodeGadget cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

/-- Bit-string encoding formula for `parsInstGadgetList`. -/
theorem encode_parsInstGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    encodeThreeSAT (parsInstGadgetList B gs hB) = encodeUnaryNat (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        encodeGadget (parsCompiledClauses B p.1.2.1) (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B)) := by
  rw [encodeThreeSAT_def]
  dsimp only [parsInstGadgetList]
  congr 1
  have haux : ∀ (L : List (GSpec N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        parsInstSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
        encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
        encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        encodeGadget (parsCompiledClauses B p.1.2.1) (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL
      simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [parsInstSlot, encode_instantiateGadget', ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)

private lemma slot_clauses_iff {N₀ B len s : ℕ} (g : GSpec N₀)
    (hb : (parsCompileBoolRel g.2.1).2 ≤ B) (hs : s < len)
    (τ : Fin (N₀ + len * B) → Bool) :
    (∀ c ∈ parsInstSlot B len g s hb hs, c.Satisfies τ) ↔
      ∀ gc ∈ parsCompiledClauses B g.2.1,
        evalGadgetClause
          (fun i ↦ τ ⟨(g.2.2 i).val, lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _)⟩)
          (finAuxFun fun a : Fin B ↦
            τ ⟨N₀ + s * B + a.val,
              lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) (slot_aux_bound le_rfl hs)⟩)
          gc = true := by
  have hlt_slot : N₀ + s * B + B ≤ N₀ + len * B := slot_aux_bound le_rfl hs
  have hauxLt := parsCompiledClauses_auxLt B g.2.1 hb
  have hlit : ∀ (l : GadgetLit g.1) (hl : litAuxLt B l),
      (τ (instantiateGadgetLit (fun i ↦ (g.2.2 i).val)
          (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _))
          (N₀ + s * B) B hlt_slot l hl).1 =
        (instantiateGadgetLit (fun i ↦ (g.2.2 i).val)
          (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _))
          (N₀ + s * B) B hlt_slot l hl).2) ↔
      evalGadgetLit (fun i ↦ τ ⟨(g.2.2 i).val, lt_of_lt_of_le (g.2.2 i).isLt
          (Nat.le_add_right _ _)⟩)
        (finAuxFun fun a : Fin B ↦
          τ ⟨N₀ + s * B + a.val, lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) hlt_slot⟩) l =
              true := by
    rintro ⟨i | a, p⟩ hl
    · rw [evalGadgetLit_inl]
      change (τ ⟨(g.2.2 i).val, _⟩ = p) ↔ _
      simp
    · have haB : a < B := hl
      rw [evalGadgetLit_inr]
      change (τ ⟨N₀ + s * B + a, _⟩ = p) ↔ _
      simp [finAuxFun, haB]
  constructor
  · intro hτ gc hgc
    have hc := hτ _ (List.mem_pmap.mpr ⟨gc, hgc, rfl⟩)
    rw [ThreeSATClause.satisfies_iff] at hc
    rw [evalGadgetClause_def, Bool.or_eq_true, Bool.or_eq_true]
    have h1 := hauxLt gc hgc
    exact hc.elim
      (fun h ↦ Or.inl (Or.inl ((hlit gc.1 h1.1).mp h)))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr ((hlit gc.2.1 h1.2.1).mp h)))
        (fun h ↦ Or.inr ((hlit gc.2.2 h1.2.2).mp h)))
  · intro hgc c hc
    rcases List.mem_pmap.mp hc with ⟨gc, hgc', rfl⟩
    have hsat := hgc gc hgc'
    rw [evalGadgetClause_def, Bool.or_eq_true, Bool.or_eq_true] at hsat
    rw [ThreeSATClause.satisfies_iff]
    have h1 := hauxLt gc hgc'
    exact hsat.elim
      (fun h ↦ h.elim (fun h ↦ Or.inl ((hlit gc.1 h1.1).mpr h))
        (fun h ↦ Or.inr (Or.inl ((hlit gc.2.1 h1.2.1).mpr h))))
      (fun h ↦ Or.inr (Or.inr ((hlit gc.2.2 h1.2.2).mpr h)))

/-- Parsimonious bijection between satisfying assignments of `parsInstGadgetList B gs hB` and
base assignments `Fin N₀ → Bool` satisfying every gadget in `gs`. -/
noncomputable def parsInstGadgetListEquiv {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    {τ : Fin (N₀ + gs.length * B) → Bool //
      ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} ≃
    {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} := by
  classical
  let toFun : {τ : Fin (N₀ + gs.length * B) → Bool //
      ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} →
      {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} := fun ⟨τ, hτ⟩ ↦
    ⟨fun u ↦ τ ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩, fun g hg ↦ by
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
      have hzip : (gs[s], s) ∈ gs.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
      have hslot : ∀ c ∈ parsInstSlot B gs.length gs[s] s (hB _ (List.getElem_mem hs)) hs,
          c.Satisfies τ := fun c hc ↦
        hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
      have hgc := (slot_clauses_iff gs[s] (hB _ (List.getElem_mem hs)) hs τ).mp hslot
      exact eval_of_parsCompiledClauses B (gs[s]).2.1 (hB _ (List.getElem_mem hs)) _ _ hgc⟩
  let chs (base : Fin N₀ → Bool) (hbase : ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true)
      (s : ℕ) (hs : s < gs.length) :=
    (parsCompiledClauses_spec B (gs[s]).2.1 (hB _ (List.getElem_mem hs))
      (base ∘ (gs[s]).2.2)).mp (hbase gs[s] (List.getElem_mem hs))
  let slotAux (base : Fin N₀ → Bool) (hbase : ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true)
      (s : ℕ) : Fin B → Bool := fun a ↦
    if hs : s < gs.length then Classical.choose (chs base hbase s hs).exists a else false
  let mkTau (base : Fin N₀ → Bool) (hbase : ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true) :
      Fin (N₀ + gs.length * B) → Bool := fun v ↦
    if hv : v.val < N₀ then base ⟨v.val, hv⟩
    else
      have hBpos : 0 < B := by
        by_contra hB0
        have hBeq : B = 0 := by omega
        subst hBeq
        omega
      slotAux base hbase ((v.val - N₀) / B) ⟨(v.val - N₀) % B, Nat.mod_lt _ hBpos⟩
  let invFun : {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} →
      {τ : Fin (N₀ + gs.length * B) → Bool //
        ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} := fun ⟨base, hbase⟩ ↦
    ⟨mkTau base hbase, fun c hc ↦ by
      rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc'⟩
      rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
      have hs : s < gs.length := (mem_and_lt_of_mem_zipIdx hzip).2
      have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
      have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget)
      subst hgs
      refine (slot_clauses_iff gs[s] (hB _ (List.getElem_mem hs)) hs (mkTau base hbase)).mpr
        ?_ c hc'
      intro gc hgc
      have hspec := Classical.choose_spec (chs base hbase s hs).exists gc hgc
      have hbase_eq :
          (fun i ↦ mkTau base hbase
            ⟨((gs[s]).2.2 i).val, lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _)⟩) =
          base ∘ (gs[s]).2.2 := funext fun i ↦ by
        simp [mkTau, ((gs[s]).2.2 i).isLt]
      have haux_eq :
          (fun a : Fin B ↦ mkTau base hbase
            ⟨N₀ + s * B + a.val,
              lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _)
                (slot_aux_bound le_rfl hs)⟩) =
          Classical.choose (chs base hbase s hs).exists := funext fun a ↦ by
        have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
        have hnlt : ¬ (N₀ + s * B + a.val < N₀) := by omega
        have hdiv : (N₀ + s * B + a.val - N₀) / B = s := by
          rw [show N₀ + s * B + a.val - N₀ = a.val + s * B by omega, Nat.mul_comm s B,
            Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
        have hmod : (N₀ + s * B + a.val - N₀) % B = a.val := by
          rw [show N₀ + s * B + a.val - N₀ = a.val + s * B by omega, Nat.mul_comm s B,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        have hfin : (⟨(N₀ + s * B + a.val - N₀) % B, Nat.mod_lt _ hBpos⟩ : Fin B) = a :=
          Fin.ext hmod
        dsimp only [mkTau]
        rw [dite_eq_right hnlt, hfin, hdiv]
        dsimp only [slotAux]
        exact dite_eq_left hs
      rw [hbase_eq, haux_eq]
      exact hspec⟩
  refine ⟨toFun, invFun, fun ⟨τ, hτ⟩ ↦ Subtype.ext <| funext fun v ↦ ?_,
    fun ⟨base, hbase⟩ ↦ Subtype.ext <| funext fun u ↦ ?_⟩
  · by_cases hv : v.val < N₀
    · simp [toFun, invFun, mkTau, hv]
    · have hv_ge : N₀ ≤ v.val := by omega
      have hBpos : 0 < B := by
        by_contra hB0
        have hBeq : B = 0 := by omega
        subst hBeq
        omega
      let s := (v.val - N₀) / B
      let a : Fin B := ⟨(v.val - N₀) % B, Nat.mod_lt _ hBpos⟩
      have hsub_lt : v.val - N₀ < B * gs.length := calc
        v.val - N₀ < gs.length * B := by have := v.isLt; omega
        _ = B * gs.length := Nat.mul_comm _ _
      have hs : s < gs.length := Nat.div_lt_of_lt_mul hsub_lt
      have hv_eq : N₀ + s * B + a.val = v.val := by
        have hdm : B * s + a.val = v.val - N₀ := Nat.div_add_mod (v.val - N₀) B
        rw [Nat.mul_comm] at hdm
        omega
      have hzip : (gs[s], s) ∈ gs.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
      have hslot : ∀ c ∈ parsInstSlot B gs.length gs[s] s (hB _ (List.getElem_mem hs)) hs,
          c.Satisfies τ := fun c hc ↦
        hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
      have hgc := (slot_clauses_iff gs[s] (hB _ (List.getElem_mem hs)) hs τ).mp hslot
      have hch := chs (toFun ⟨τ, hτ⟩).val (toFun ⟨τ, hτ⟩).property s hs
      have huniq : (fun b : Fin B ↦ τ ⟨N₀ + s * B + b.val,
          lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _)
            (slot_aux_bound le_rfl hs)⟩) =
          Classical.choose hch.exists :=
        hch.unique hgc (Classical.choose_spec hch.exists)
      have ha_eq : τ ⟨N₀ + s * B + a.val,
          lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _)
            (slot_aux_bound le_rfl hs)⟩ =
          Classical.choose hch.exists a := congrFun huniq a
      dsimp only [invFun, mkTau]
      rw [dite_eq_right hv]
      change slotAux (toFun ⟨τ, hτ⟩).val (toFun ⟨τ, hτ⟩).property s a = τ v
      dsimp only [slotAux]
      rw [dite_eq_left hs, ← ha_eq]
      exact congrArg τ (Fin.ext hv_eq)
  · simp [toFun, invFun, mkTau, u.isLt]

/-- Exact cardinality of satisfying assignments of `parsInstGadgetList B gs hB` equals `Nat.card`
of satisfying base assignments `Fin N₀ → Bool`. -/
theorem natCard_parsInstGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (parsCompileBoolRel g.2.1).2 ≤ B) :
    Nat.card {τ : Fin (parsInstGadgetList B gs hB).numVars → Bool //
        ∀ c ∈ (parsInstGadgetList B gs hB).clauses, c.Satisfies τ} =
      Nat.card {base : Fin N₀ → Bool // ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true} :=
  Nat.card_congr (parsInstGadgetListEquiv B gs hB)

end Computability


/-!
# Canonical Bit Codecs and Parsimonious Local Tableau Relations

Establishes injectivity and canonicality predicates (`Computability.isCanonOptFinBits`,
`Computability.isCanonCtrlBits`) for fixed-width little-endian binary codecs from
`PaperLib.Computability.Complexity.CookLevin.Tableau`, and defines the parsimonious local
Boolean transition relations (`Computability.parsRelCtrl`, `Computability.parsRelHead`,
`Computability.parsRelCell`, `Computability.parsRelFixSym`, `Computability.parsRelWitnessCell`)
together with the uniform auxiliary-variable bound `Computability.parsMicroAuxBound`.

## Main declarations

- **Canonical bit-vector codecs**: `Computability.decodeNatBits_lt_two_pow`,
  `Computability.decodeNatBits_injective`, `Computability.decodeNatBits_eq_iff`,
  `Computability.isCanonOptFinBits`, `Computability.isCanonOptFinBits_and_decodeOptFinBits_iff`,
  `Computability.decodeOptFinBits_eq_some_iff`, `Computability.isCanonCtrlBits`,
  `Computability.isCanonCtrlBits_and_decodeCtrlBits_iff`,
  `Computability.decodeCtrlBits_eq_some_iff`.
- **Parsimonious local tableau relations**: `Computability.parsRelCtrl`,
  `Computability.parsRelHead`, `Computability.parsRelCell`, `Computability.parsRelFixSym`,
  `Computability.parsRelWitnessCell`, `Computability.parsMicroAuxBound`,
  `Computability.parsMicroAuxBound_pos`.
-/



namespace Computability

open Turing

/-! ### Section 1: Canonical Fixed-Width Binary Codecs and Injectivity -/

/-- Every `w`-bit little-endian vector decodes strictly below `2 ^ w`. -/
theorem decodeNatBits_lt_two_pow {w : ℕ} (f : Fin w → Bool) : decodeNatBits f < 2 ^ w := by
  induction w with
  | zero =>
    rw [decodeNatBits_zero]
    decide
  | succ w ih =>
    rw [decodeNatBits_succ, pow_succ']
    have h := ih (f ∘ Fin.succ)
    cases f 0 <;> simp <;> omega

/-- Little-endian `w`-bit decoding `decodeNatBits` is injective on `Fin w → Bool`. -/
theorem decodeNatBits_injective {w : ℕ} : Function.Injective (decodeNatBits (w := w)) := by
  induction w with
  | zero =>
    intro f g _
    funext i
    exact Fin.elim0 i
  | succ w ih =>
    intro f g h
    rw [decodeNatBits_succ, decodeNatBits_succ] at h
    have hf0 : f 0 = g 0 := by
      have hmod := congrArg (· % 2) h
      cases hfb : f 0 <;> cases hgb : g 0 <;> simp [hfb, hgb] at hmod ⊢
    have htl : f ∘ Fin.succ = g ∘ Fin.succ := by
      apply ih
      rw [hf0] at h
      omega
    funext i
    exact Fin.cases hf0 (fun j ↦ congrFun htl j) i

private lemma decodeNatBits_testBit {w x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits (fun i : Fin w ↦ Nat.testBit x i.val) = x := by
  induction w generalizing x with
  | zero =>
    rw [decodeNatBits_zero]
    simp only [pow_zero] at hx
    omega
  | succ w ih =>
    rw [decodeNatBits_succ]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.val) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.val) := by
      funext i
      simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this
      simp
      omega

/-- Exact bit-vector characterization for `decodeNatBits f = x` when `x < 2 ^ w`. -/
theorem decodeNatBits_eq_iff {w : ℕ} (f : Fin w → Bool) {x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits f = x ↔ f = fun i : Fin w ↦ Nat.testBit x i.val :=
  ⟨fun h ↦ decodeNatBits_injective (h.trans (decodeNatBits_testBit hx).symm),
   fun h ↦ h ▸ decodeNatBits_testBit hx⟩

private lemma decodeNatBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    decodeNatBits (encodeOptFinBits N o) = match o with | none => 0 | some x => x.val + 1 := by
  let k := match o with | none => 0 | some x => x.val + 1
  have hfun : encodeOptFinBits N o = fun i : Fin (bitWidth (N + 1)) ↦ Nat.testBit k i.val :=
    funext fun i ↦ encodeOptFinBits_def N o i
  rw [hfun]
  refine decodeNatBits_testBit (lt_two_pow_bitWidth ?_)
  cases o with
  | none => exact Nat.zero_lt_succ N
  | some x => exact Nat.succ_lt_succ x.isLt

/-- Canonicality predicate for `Option (Fin N)` bit-vectors (`decodeNatBits f ≤ N`). -/
@[expose] def isCanonOptFinBits (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) : Bool :=
  decide (decodeNatBits f ≤ N)

/-- Definitional unfolding of `Computability.isCanonOptFinBits`. -/
lemma isCanonOptFinBits_def (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) :
    isCanonOptFinBits N f = decide (decodeNatBits f ≤ N) := rfl

/-- Canonicality holds for every `encodeOptFinBits N o`. -/
@[simp] lemma isCanonOptFinBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    isCanonOptFinBits N (encodeOptFinBits N o) = true := by
  rw [isCanonOptFinBits_def, decodeNatBits_encodeOptFinBits, decide_eq_true_eq]
  cases o with
  | none => exact Nat.zero_le N
  | some x => exact x.isLt

/-- Exact canonical encoding characterization for `Option (Fin N)` bit-vectors. -/
theorem isCanonOptFinBits_and_decodeOptFinBits_iff (N : ℕ)
    (f : Fin (bitWidth (N + 1)) → Bool) (o : Option (Fin N)) :
    (isCanonOptFinBits N f = true ∧ decodeOptFinBits N f = o) ↔
      f = encodeOptFinBits N o := by
  constructor
  · rintro ⟨hcan, hdec⟩
    rw [isCanonOptFinBits_def, decide_eq_true_eq] at hcan
    rw [decodeOptFinBits_def] at hdec
    cases o with
    | none =>
      have h0 : decodeNatBits f = 0 := by
        rcases hd : decodeNatBits f with _ | k
        · rfl
        · rw [hd] at hdec hcan
          dsimp only at hdec
          have hk : k < N := by omega
          rw [dite_eq_left hk] at hdec
          cases hdec
      exact decodeNatBits_injective (h0.trans (decodeNatBits_encodeOptFinBits N none).symm)
    | some x =>
      rcases hd : decodeNatBits f with _ | k
      · rw [hd] at hdec
        cases hdec
      · rw [hd] at hdec hcan
        dsimp only at hdec
        have hk : k < N := by omega
        rw [dite_eq_left hk] at hdec
        have hx : k = x.val := congrArg Fin.val (Option.some.inj hdec)
        exact decodeNatBits_injective (by
          rw [hd, hx, decodeNatBits_encodeOptFinBits])
  · rintro rfl
    exact ⟨isCanonOptFinBits_encodeOptFinBits N o, decodeOptFinBits_encodeOptFinBits N o⟩

/-- Decoding `some x : Option (Fin N)` automatically forces canonical bit representation. -/
theorem decodeOptFinBits_eq_some_iff {N : ℕ} (f : Fin (bitWidth (N + 1)) → Bool) (x : Fin N) :
    decodeOptFinBits N f = some x ↔ f = encodeOptFinBits N (some x) := by
  constructor
  · intro hdec
    have hcan : isCanonOptFinBits N f = true := by
      rw [isCanonOptFinBits_def, decide_eq_true_eq]
      rw [decodeOptFinBits_def] at hdec
      rcases hd : decodeNatBits f with _ | k
      · rw [hd] at hdec; cases hdec
      · rw [hd] at hdec
        dsimp only at hdec
        split_ifs at hdec with hk
        omega
    exact (isCanonOptFinBits_and_decodeOptFinBits_iff N f (some x)).mp ⟨hcan, hdec⟩
  · rintro rfl
    exact decodeOptFinBits_encodeOptFinBits N (some x)

/-- Canonicality predicate for control bit-vectors `(opc, v)` of width
`bitWidth (nPC + 1) + bitWidth nσ`. -/
@[expose] def isCanonCtrlBits (nPC nσ : ℕ)
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) : Bool :=
  let opcBits : Fin (bitWidth (nPC + 1)) → Bool :=
    fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  let vn := decodeNatBits fun i : Fin (bitWidth nσ) ↦
    f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩
  isCanonOptFinBits nPC opcBits && decide (vn < nσ)

/-- Definitional unfolding of `Computability.isCanonCtrlBits`. -/
lemma isCanonCtrlBits_def (nPC nσ : ℕ)
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    isCanonCtrlBits nPC nσ f =
      let opcBits : Fin (bitWidth (nPC + 1)) → Bool :=
        fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let vn := decodeNatBits fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩
      isCanonOptFinBits nPC opcBits && decide (vn < nσ) := rfl

/-- Canonicality holds for every `encodeCtrlBits nPC nσ opc v`. -/
@[simp] lemma isCanonCtrlBits_encodeCtrlBits {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    isCanonCtrlBits nPC nσ (encodeCtrlBits nPC nσ opc v) = true := by
  rw [isCanonCtrlBits_def, Bool.and_eq_true, decide_eq_true_eq]
  have hopc_eq :
      (fun i : Fin (bitWidth (nPC + 1)) ↦
        encodeCtrlBits nPC nσ opc v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
      encodeOptFinBits nPC opc := by
    funext i
    rw [encodeCtrlBits_def, dite_eq_left i.isLt]
  have hv_eq :
      (fun i : Fin (bitWidth nσ) ↦
        encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
      fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.val i.val := by
    funext i
    rw [encodeCtrlBits_def, dite_eq_right (by dsimp only; omega)]
    simp
  refine ⟨?_, ?_⟩
  · rw [hopc_eq]
    exact isCanonOptFinBits_encodeOptFinBits nPC opc
  · rw [hv_eq, decodeNatBits_testBit (lt_two_pow_bitWidth v.isLt)]
    exact v.isLt

/-- Exact canonical encoding characterization for control bit-vectors `encodeCtrlBits`. -/
theorem isCanonCtrlBits_and_decodeCtrlBits_iff {nPC nσ : ℕ}
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool)
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    (isCanonCtrlBits nPC nσ f = true ∧ decodeCtrlBits nPC nσ f = (opc, some v)) ↔
      f = encodeCtrlBits nPC nσ opc v := by
  constructor
  · rintro ⟨hcan, hdec⟩
    rw [isCanonCtrlBits_def, Bool.and_eq_true, decide_eq_true_eq] at hcan
    rw [decodeCtrlBits_def] at hdec
    dsimp only at hcan hdec
    have hopc_bits :
        (fun i : Fin (bitWidth (nPC + 1)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = encodeOptFinBits nPC opc :=
      (isCanonOptFinBits_and_decodeOptFinBits_iff nPC _ opc).mp
        ⟨hcan.1, congrArg Prod.fst hdec⟩
    have hvn : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) = v.val := by
      have hv2 := congrArg Prod.snd hdec
      dsimp only at hv2
      rw [dite_eq_left hcan.2] at hv2
      exact congrArg Fin.val (Option.some.inj hv2)
    have hv_bits :
        (fun i : Fin (bitWidth nσ) ↦
          f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
        fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.val i.val :=
      (decodeNatBits_eq_iff _ (lt_two_pow_bitWidth v.isLt)).mp hvn
    funext i
    rw [encodeCtrlBits_def]
    by_cases hi : i.val < bitWidth (nPC + 1)
    · rw [dite_eq_left hi]
      exact congrFun hopc_bits ⟨i.val, hi⟩
    · rw [dite_eq_right hi]
      have hj : i.val - bitWidth (nPC + 1) < bitWidth nσ := by omega
      have heq : (⟨bitWidth (nPC + 1) + (i.val - bitWidth (nPC + 1)),
          Nat.add_lt_add_left hj _⟩ : Fin (bitWidth (nPC + 1) + bitWidth nσ)) = i :=
        Fin.ext (by dsimp only; omega)
      have hv_i := congrFun hv_bits ⟨i.val - bitWidth (nPC + 1), hj⟩
      dsimp only at hv_i
      rwa [heq] at hv_i
  · rintro rfl
    exact ⟨isCanonCtrlBits_encodeCtrlBits opc v, decodeCtrlBits_encodeCtrlBits opc v⟩

/-- Decoding `(some pc, some v)` automatically forces canonical control bit representation. -/
theorem decodeCtrlBits_eq_some_iff {nPC nσ : ℕ}
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool)
    (pc : Fin nPC) (v : Fin nσ) :
    decodeCtrlBits nPC nσ f = (some pc, some v) ↔ f = encodeCtrlBits nPC nσ (some pc) v := by
  constructor
  · intro hdec
    rw [decodeCtrlBits_def] at hdec
    dsimp only at hdec
    have hopc : decodeOptFinBits nPC
        (fun i : Fin (bitWidth (nPC + 1)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = some pc :=
      congrArg Prod.fst hdec
    have hv2 := congrArg Prod.snd hdec
    dsimp only at hv2
    have hvn : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) < nσ := by
      split_ifs at hv2 with hlt
      exact hlt
    have hopc_can : isCanonOptFinBits nPC
        (fun i : Fin (bitWidth (nPC + 1)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = true :=
      ((isCanonOptFinBits_and_decodeOptFinBits_iff nPC _ (some pc)).mpr
        ((decodeOptFinBits_eq_some_iff _ pc).mp hopc)).1
    have hcan : isCanonCtrlBits nPC nσ f = true := by
      rw [isCanonCtrlBits_def, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hopc_can, hvn⟩
    exact (isCanonCtrlBits_and_decodeCtrlBits_iff f (some pc) v).mp ⟨hcan, by
      rw [decodeCtrlBits_def]; exact hdec⟩
  · rintro rfl
    exact decodeCtrlBits_encodeCtrlBits (some pc) v

/-! ### Section 2: Parsimonious Local Boolean Relations and Auxiliary Bound -/

/-- Parsimonious control-step relation: enforces `microRelCtrl M` together with canonicality
of the target control slot `ctrl(t + 1)`. -/
@[expose] def parsRelCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (2 * microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c1Bits : Fin (microBCtrl M) → Bool :=
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by have hi : i.val < microBCtrl M := i.isLt; omega⟩
  microRelCtrl M w && isCanonCtrlBits M.nPC M.nσ c1Bits

/-- Definitional unfolding of `Computability.parsRelCtrl`. -/
lemma parsRelCtrl_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (2 * microBCtrl M + microBSym M) → Bool) :
    parsRelCtrl M w =
      let c1Bits : Fin (microBCtrl M) → Bool :=
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by have hi : i.val < microBCtrl M := i.isLt; omega⟩
      microRelCtrl M w && isCanonCtrlBits M.nPC M.nσ c1Bits := rfl

/-- Parsimonious head-symbol relation at `(ctrl(t), headSym(t), cell(t, k, 0))`: enforces
canonicality of `headSym(t)`, equals `cell(t, k, 0)` when reading stack `k`, and forces `hs = none`
for halted or non-reading instructions. -/
@[expose] def parsRelHead {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) :
    (Fin (microBCtrl M + 2 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by have hi : i.val < microBCtrl M := i.isLt; omega⟩
  let hsBits : Fin (microBSym M) → Bool :=
    fun i ↦ w ⟨microBCtrl M + i.val, by have hi : i.val < microBSym M := i.isLt; omega⟩
  let hs := decodeOptFinBits M.C hsBits
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by have hi : i.val < microBSym M := i.isLt; omega⟩
  isCanonOptFinBits M.C hsBits &&
    match c0.1, c0.2 with
    | none, some _ => decide (hs = none)
    | some pc, some _ =>
      match M.prog pc with
      | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
      | _ => decide (hs = none)
    | _, _ => false

/-- Definitional unfolding of `Computability.parsRelHead`. -/
lemma parsRelHead_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (w : Fin (microBCtrl M + 2 * microBSym M) → Bool) :
    parsRelHead M k w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by have hi : i.val < microBCtrl M := i.isLt; omega⟩
      let hsBits : Fin (microBSym M) → Bool :=
        fun i ↦ w ⟨microBCtrl M + i.val, by have hi : i.val < microBSym M := i.isLt; omega⟩
      let hs := decodeOptFinBits M.C hsBits
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by have hi : i.val < microBSym M := i.isLt; omega⟩
      isCanonOptFinBits M.C hsBits &&
        match c0.1, c0.2 with
        | none, some _ => decide (hs = none)
        | some pc, some _ =>
          match M.prog pc with
          | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
          | _ => decide (hs = none)
        | _, _ => false := rfl

/-- Parsimonious cell transition relation: enforces `microRelCell M k isZero isLast` together with
canonicality of the target cell `cell(t + 1, k, j)`. -/
@[expose] def parsRelCell {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (isZero isLast : Bool) : (Fin (microBCtrl M + 4 * microBSym M) → Bool) → Bool := fun w ↦
  let nextBits : Fin (microBSym M) → Bool :=
    fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
      by have hi : i.val < microBSym M := i.isLt; omega⟩
  microRelCell M k isZero isLast w && isCanonOptFinBits M.C nextBits

/-- Definitional unfolding of `Computability.parsRelCell`. -/
lemma parsRelCell_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (isZero isLast : Bool) (w : Fin (microBCtrl M + 4 * microBSym M) → Bool) :
    parsRelCell M k isZero isLast w =
      let nextBits : Fin (microBSym M) → Bool :=
        fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
          by have hi : i.val < microBSym M := i.isLt; omega⟩
      microRelCell M k isZero isLast w && isCanonOptFinBits M.C nextBits := rfl

/-- Parsimonious fixed-symbol relation: forces `w = encodeOptFinBits M.C o`. -/
@[expose] def parsRelFixSym {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  isCanonOptFinBits M.C w && microRelFixSym M o w

/-- Definitional unfolding of `Computability.parsRelFixSym`. -/
lemma parsRelFixSym_def {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C))
    (w : Fin (microBSym M) → Bool) :
    parsRelFixSym M o w = (isCanonOptFinBits M.C w && microRelFixSym M o w) := rfl

/-- Exact characterization of `parsRelFixSym`. -/
@[simp] theorem parsRelFixSym_eq_true_iff {tm : FinTM2} (M : MicroCompiled tm)
    (o : Option (Fin M.C)) (w : Fin (microBSym M) → Bool) :
    parsRelFixSym M o w = true ↔ w = encodeOptFinBits M.C o := by
  rw [parsRelFixSym_def, microRelFixSym_def, Bool.and_eq_true, decide_eq_true_eq]
  exact isCanonOptFinBits_and_decodeOptFinBits_iff M.C w o

/-- Parsimonious witness-cell relation: enforces canonical encoding of `none` or `some (inR b)`. -/
@[expose] def parsRelWitnessCell {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  isCanonOptFinBits M.C w && microRelWitnessCell M inR w

/-- Definitional unfolding of `Computability.parsRelWitnessCell`. -/
lemma parsRelWitnessCell_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (w : Fin (microBSym M) → Bool) :
    parsRelWitnessCell M inR w = (isCanonOptFinBits M.C w && microRelWitnessCell M inR w) := rfl

@[simp] lemma parsRelWitnessCell_encodeOptFinBits_none {tm : FinTM2} (M : MicroCompiled tm)
    (inR : Bool → Fin M.C) :
    parsRelWitnessCell M inR (encodeOptFinBits M.C none) = true := by
  rw [parsRelWitnessCell_def, isCanonOptFinBits_encodeOptFinBits, Bool.true_and,
    microRelWitnessCell_def, decodeOptFinBits_encodeOptFinBits]

@[simp] lemma parsRelWitnessCell_encodeOptFinBits_some {tm : FinTM2} (M : MicroCompiled tm)
    (inR : Bool → Fin M.C) (b : Bool) :
    parsRelWitnessCell M inR (encodeOptFinBits M.C (some (inR b))) = true := by
  rw [parsRelWitnessCell_def, isCanonOptFinBits_encodeOptFinBits, Bool.true_and,
    microRelWitnessCell_def, decodeOptFinBits_encodeOptFinBits]
  cases b <;> simp

/-- Machine-static uniform upper bound `≥ 1` on auxiliary variable counts of all parsimonious
compiled tableau gadgets. -/
@[expose] def parsMicroAuxBound {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : ℕ :=
  let b1 := max (parsCompileBoolRel (microRelInitCtrl M)).2 (parsCompileBoolRel (parsRelCtrl M)).2
  let b2 := max (parsCompileBoolRel (parsRelFixSym M none)).2
    (max (parsCompileBoolRel (parsRelWitnessCell M inR)).2
      (max (parsCompileBoolRel (microRelWitnessBlank M)).2
        (parsCompileBoolRel (microRelAccept M isAcceptSym)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (parsCompileBoolRel (parsRelHead M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (parsCompileBoolRel (parsRelFixSym M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (parsCompileBoolRel (parsRelCell M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

/-- Definitional unfolding of `Computability.parsMicroAuxBound`. -/
lemma parsMicroAuxBound_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) :
    parsMicroAuxBound M inR isAcceptSym =
      let b1 := max (parsCompileBoolRel (microRelInitCtrl M)).2
        (parsCompileBoolRel (parsRelCtrl M)).2
      let b2 := max (parsCompileBoolRel (parsRelFixSym M none)).2
        (max (parsCompileBoolRel (parsRelWitnessCell M inR)).2
          (max (parsCompileBoolRel (microRelWitnessBlank M)).2
            (parsCompileBoolRel (microRelAccept M isAcceptSym)).2))
      let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (parsCompileBoolRel (parsRelHead M k)).2
      let b4 := Finset.univ.sup fun c : Fin M.C ↦ (parsCompileBoolRel (parsRelFixSym M (some c))).2
      let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
        (parsCompileBoolRel (parsRelCell M p.1 p.2.1 p.2.2)).2
      max 1 (max b1 (max b2 (max b3 (max b4 b5)))) := rfl

/-- `parsMicroAuxBound M inR isAcceptSym` is strictly positive. -/
lemma parsMicroAuxBound_pos {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : 0 < parsMicroAuxBound M inR isAcceptSym :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

end Computability


/-!
# Parsimonious Cook–Levin Spacetime Tableau and Witness Bijection

Strengthens `PaperLib.Computability.Complexity.CookLevin.Tableau` to a strictly parsimonious
Boolean gadget tableau (`Computability.TableauParams.parsTableauGadgets`,
`Computability.TableauParams.parsTableauInstance`) over canonical finite-width bit codecs from
`PaperLib.Computability.Complexity.CookLevin.ParsimoniousCodecs`, and establishes an explicit
bijection (`Computability.TableauParams.parsTableauInstanceEquiv`) between satisfying truth
assignments of `P.parsTableauInstance` and accepting binary witnesses `w : List Bool` with
`w.length ≤ P.Q`.

## Main declarations

- `Computability.TableauParams.parsInitCellGadget`: parsimonious initial tape cell gadget.
- `Computability.TableauParams.parsStepGadgets`: parsimonious transition gadgets at step `t`.
- `Computability.TableauParams.parsTableauGadgets`: complete parsimonious tableau gadget list.
- `Computability.TableauParams.parsTableauGadgets_aux_le`: uniform auxiliary variable bound.
- `Computability.TableauParams.parsTableauInstance`: compiled parsimonious 3-SAT instance.
- `Computability.TableauParams.parsTableauInstanceEquiv`: exact satisfying-assignment / witness
  bijection.
- `Computability.TableauParams.natCard_parsTableauInstance`: exact satisfying-assignment
  cardinality identity.

## References

* Gäher & Kunze (2021), Mechanising Complexity Theory: The Cook-Levin Theorem in Coq, ITP 2021 —
  prior Coq mechanization of the Cook–Levin theorem.
* Balbach (2023), The Cook-Levin Theorem, Archive of Formal Proofs — prior Isabelle/HOL
  mechanization of the Cook–Levin theorem.
* Cook (1971), The complexity of theorem-proving procedures, STOC 1971; Levin (1973), Universal
  sequential search problems — classical Cook–Levin theorem missing from annotations.
* Simon (1975/1977), On Some Central Problems in Computational Complexity / On the difference
  between one and many, ICALP 1977 — classical parsimonious Cook–Levin reduction.
* Prior mechanization — Coq (Coq Library of Undecidability Proofs): Gäher & Kunze (ITP 2021),
  Mechanising Complexity Theory: The Cook-Levin Theorem in Coq.
* Prior mechanization — Isabelle/HOL (AFP): Frank J. Balbach (2023), The Cook-Levin Theorem.
-/



namespace Computability

open Turing

private lemma parsCompile_initCtrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (microRelInitCtrl M)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma parsCompile_ctrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (parsRelCtrl M)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma parsCompile_fixNone_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (parsRelFixSym M none)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma parsCompile_witnessCell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (parsRelWitnessCell M inR)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma parsCompile_witnessBlank_le {tm : FinTM2} (M : MicroCompiled tm)
    (inR : Bool → Fin M.C) (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (microRelWitnessBlank M)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma parsCompile_accept_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (parsCompileBoolRel (microRelAccept M acc)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma parsCompile_head_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (parsCompileBoolRel (parsRelHead M k)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (Finset.le_sup (f := fun k' ↦ (parsCompileBoolRel (parsRelHead M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma parsCompile_fixSome_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (parsCompileBoolRel (parsRelFixSym M (some c))).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (Finset.le_sup (f := fun c' ↦ (parsCompileBoolRel (parsRelFixSym M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma parsCompile_cell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (parsCompileBoolRel (parsRelCell M k z l)).2 ≤ parsMicroAuxBound M inR acc := by
  rw [parsMicroAuxBound_def]
  exact le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (parsCompileBoolRel (parsRelCell M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-! ### Section 1: Parsimonious Tableau Gadgets and Instance -/

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

/-- Parsimonious initial cell gadget for `(k, j)` at `t = 0`. -/
@[expose] def parsInitCellGadget (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    GSpec P.numBaseVars :=
  let w := P.wiresCell 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.inSyms.length then
      ⟨microBSym P.M, parsRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
    else if j < P.inSyms.length + P.Q then
      ⟨microBSym P.M, parsRelWitnessCell P.M P.inR, w⟩
    else
      ⟨microBSym P.M, parsRelFixSym P.M none, w⟩
  else
    ⟨microBSym P.M, parsRelFixSym P.M none, w⟩

/-- Definitional unfolding of `TableauParams.parsInitCellGadget`. -/
lemma parsInitCellGadget_def (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.parsInitCellGadget k j hj =
      let w := P.wiresCell 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.inSyms.length then
          ⟨microBSym P.M, parsRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
        else if j < P.inSyms.length + P.Q then
          ⟨microBSym P.M, parsRelWitnessCell P.M P.inR, w⟩
        else
          ⟨microBSym P.M, parsRelFixSym P.M none, w⟩
      else
        ⟨microBSym P.M, parsRelFixSym P.M none, w⟩ := rfl

/-- Parsimonious gadgets at time step `t < T`: one `parsRelCtrl`, `nK` parsimonious head checks,
and `nK * S` parsimonious cell steps. -/
@[expose] def parsStepGadgets (t : ℕ) (ht : t < P.T) : List (GSpec P.numBaseVars) :=
  (⟨2 * microBCtrl P.M + microBSym P.M, parsRelCtrl P.M,
      P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨microBCtrl P.M + 2 * microBSym P.M, parsRelHead P.M k,
        P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨microBCtrl P.M + 4 * microBSym P.M, parsRelCell P.M k (j.val == 0) (j.val + 1 == P.S),
          P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars))

/-- Definitional unfolding of `TableauParams.parsStepGadgets`. -/
lemma parsStepGadgets_def (t : ℕ) (ht : t < P.T) :
    P.parsStepGadgets t ht =
      (⟨2 * microBCtrl P.M + microBSym P.M, parsRelCtrl P.M,
          P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨microBCtrl P.M + 2 * microBSym P.M, parsRelHead P.M k,
            P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨microBCtrl P.M + 4 * microBSym P.M, parsRelCell P.M k (j.val == 0) (j.val + 1 == P.S),
              P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars)) := rfl

/-- Exact gadget count in `P.parsStepGadgets t ht`. -/
@[simp] lemma length_parsStepGadgets (t : ℕ) (ht : t < P.T) :
    (P.parsStepGadgets t ht).length = 1 + P.M.nK + P.M.nK * P.S := by
  rw [parsStepGadgets_def]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_flatMap,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- Complete parsimonious gadget list for the Cook–Levin tableau (adding a final canonical `none`
head-symbol check on `headSym(T)` alongside `microRelAccept`). -/
@[expose] def parsTableauGadgets : List (GSpec P.numBaseVars) :=
  [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.parsInitCellGadget k j.val j.isLt) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
    fun r _ ↦ by have := r.isLt; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.parsStepGadgets t.val t.isLt) ++
  [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
    appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩,
   ⟨microBSym P.M, parsRelFixSym P.M none, P.wiresHead P.T le_rfl⟩]

/-- Definitional unfolding of `TableauParams.parsTableauGadgets`. -/
lemma parsTableauGadgets_def :
    P.parsTableauGadgets =
      [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.parsInitCellGadget k j.val j.isLt) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
        fun r _ ↦ by have := r.isLt; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.parsStepGadgets t.val t.isLt) ++
      [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
        appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩,
       ⟨microBSym P.M, parsRelFixSym P.M none, P.wiresHead P.T le_rfl⟩] := rfl

/-- Exact total gadget count in `P.parsTableauGadgets`. -/
@[simp] lemma length_parsTableauGadgets :
    P.parsTableauGadgets.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 2 := by
  rw [parsTableauGadgets_def]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.length_map, List.length_pmap, List.length_finRange, length_parsStepGadgets,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- Every gadget in `P.parsTableauGadgets` uses at most
`parsMicroAuxBound P.M P.inR P.isAcceptSym` auxiliary variables. -/
theorem parsTableauGadgets_aux_le :
    ∀ g ∈ P.parsTableauGadgets,
      (parsCompileBoolRel g.2.1).2 ≤ parsMicroAuxBound P.M P.inR P.isAcceptSym := by
  intro g hg
  simp only [parsTableauGadgets_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | (rfl | rfl)
  · exact parsCompile_initCtrl_le P.M P.inR P.isAcceptSym
  · rw [parsInitCellGadget_def]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [ite_eq_left hk]
      by_cases h1 : j.val < P.inSyms.length
      · rw [dite_eq_left h1]; exact parsCompile_fixSome_le P.M P.inR P.isAcceptSym _
      · rw [dite_eq_right h1]
        by_cases h2 : j.val < P.inSyms.length + P.Q
        · rw [ite_eq_left h2]; exact parsCompile_witnessCell_le P.M P.inR P.isAcceptSym
        · rw [ite_eq_right h2]; exact parsCompile_fixNone_le P.M P.inR P.isAcceptSym
    · rw [ite_eq_right hk]; exact parsCompile_fixNone_le P.M P.inR P.isAcceptSym
  · exact parsCompile_witnessBlank_le P.M P.inR P.isAcceptSym
  · simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact parsCompile_ctrl_le P.M P.inR P.isAcceptSym
    · exact parsCompile_head_le P.M P.inR P.isAcceptSym k
    · exact parsCompile_cell_le P.M P.inR P.isAcceptSym k _ _
  · exact parsCompile_accept_le P.M P.inR P.isAcceptSym
  · exact parsCompile_fixNone_le P.M P.inR P.isAcceptSym

/-- The canonical parsimonious 3-SAT instance produced by compiling `P.parsTableauGadgets`. -/
@[expose] def parsTableauInstance : ThreeSATInstance :=
  parsInstGadgetList (parsMicroAuxBound P.M P.inR P.isAcceptSym) P.parsTableauGadgets
    P.parsTableauGadgets_aux_le

/-- Definitional unfolding of `TableauParams.parsTableauInstance`. -/
lemma parsTableauInstance_def :
    P.parsTableauInstance =
      parsInstGadgetList (parsMicroAuxBound P.M P.inR P.isAcceptSym) P.parsTableauGadgets
        P.parsTableauGadgets_aux_le := rfl

/-- Exact variable count of `P.parsTableauInstance`. -/
@[simp] lemma parsTableauInstance_numVars :
    P.parsTableauInstance.numVars =
      P.numBaseVars +
        (1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 2) *
          parsMicroAuxBound P.M P.inR P.isAcceptSym := by
  rw [parsTableauInstance_def, parsInstGadgetList_def]
  dsimp only
  rw [length_parsTableauGadgets]

/-! ### Section 2: Wire-Composition Helpers & Canonical Base Equivalence -/

private lemma getElem?_microStepStk' {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (microStepStk prog k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match prog pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [microStepStk_def]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases prog pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [ite_eq_left hjS]; exact List.getElem?_eq_none (by omega)
        · rw [ite_eq_right hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

private lemma microRelWitnessBlank_comp_appendWires' (base : Fin P.numBaseVars → Bool)
    (u v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelWitnessBlank P.M (base ∘ appendWires u v) =
      match decodeOptFinBits P.M.C (base ∘ u) with
      | none => decide (decodeOptFinBits P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBSym P.M + i.val, Nat.add_lt_add_left i.isLt _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelWitnessBlank_def, h0, h1]; simp only
  cases decodeOptFinBits P.M.C (base ∘ u) <;> rfl

private lemma microRelAccept_comp_appendWires' (base : Fin P.numBaseVars → Bool)
    (u : Fin (microBCtrl P.M) → Fin P.numBaseVars)
    (v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelAccept P.M P.isAcceptSym (base ∘ appendWires u v) =
      match (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).1,
            (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).2,
            decodeOptFinBits P.M.C (base ∘ v) with
      | none, some _, some sym => P.isAcceptSym sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ appendWires u v) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBCtrl P.M + i.val, Nat.add_lt_add_left i.isLt _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelAccept_def, h0, h1]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases decodeOptFinBits P.M.C (base ∘ v) <;> rfl

private lemma parsRelCtrl_comp_wiresCtrlStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) :
    parsRelCtrl P.M (base ∘ P.wiresCtrlStep t ht) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht))
      let hs := decodeOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht))
      let c1Bits := base ∘ P.wiresCtrl (t + 1) ht
      let c1 := decodeCtrlBits P.M.nPC P.M.nσ c1Bits
      (match c0.2, c1.2 with
       | some v0, some v1 =>
         let nxt := microStepCtrl P.M.prog c0.1 v0 hs
         decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
       | _, _ => false) && isCanonCtrlBits P.M.nPC P.M.nσ c1Bits := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]; rw [dite_eq_left i.isLt]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨microBCtrl P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresHead t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresHead t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht)
        ⟨microBCtrl P.M + microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl (t + 1) ht := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg (base ∘ P.wiresCtrl (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [parsRelCtrl_def, microRelCtrl_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
    rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

private lemma parsRelHead_comp_wiresHeadCheck (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    parsRelHead P.M k (base ∘ P.wiresHeadCheck t ht k) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht)
      let hsBits := base ∘ P.wiresHead t ht
      let hs := decodeOptFinBits P.M.C hsBits
      let top := decodeOptFinBits P.M.C (base ∘ P.wiresCell t ht k 0 P.S_pos)
      isCanonOptFinBits P.M.C hsBits &&
        match c0.1, c0.2 with
        | none, some _ => decide (hs = none)
        | some pc, some _ =>
          match P.M.prog pc with
          | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
          | _ => decide (hs = none)
        | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl t ht := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]; rw [dite_eq_left i.isLt]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨microBCtrl P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresHead t ht := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresHead t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k)
        ⟨microBCtrl P.M + microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t ht k 0 P.S_pos := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg (base ∘ P.wiresCell t ht k 0 P.S_pos) (Fin.ext (by dsimp only; omega))
  rw [parsRelHead_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

private lemma parsRelCell_comp_wiresCellStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    parsRelCell P.M k (j == 0) (j + 1 == P.S) (base ∘ P.wiresCellStep t ht k j hj) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht))
      let left := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (Nat.le_of_lt ht) k (j - 1) (by omega))
      let cur := decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht) k j hj)
      let right := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (Nat.le_of_lt ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let nextBits := base ∘ P.wiresCell (t + 1) ht k j hj
      let next := decodeOptFinBits P.M.C nextBits
      (match c0.1, c0.2 with
       | none, some _ => decide (next = cur)
       | some pc, some v0 =>
         match P.M.prog pc with
         | .push k' f _ =>
           if k' = k then decide (next = if j == 0 then some (f v0) else left)
           else decide (next = cur)
         | .pop k' _ _ =>
           if k' = k then decide (next = if j + 1 == P.S then none else right)
           else decide (next = cur)
         | _ => decide (next = cur)
       | _, _ => false) && isCanonOptFinBits P.M.C nextBits := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCtrl t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]; rw [dite_eq_left i.isLt]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨microBCtrl P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k j hj := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 2 * microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 3 * microBSym P.M + i.val, by have := i.isLt; omega⟩) =
      base ∘ P.wiresCell (t + 1) ht k j hj := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]
    exact congrArg (base ∘ P.wiresCell (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [parsRelCell_def, microRelCell_def, h0, h1, h2, h3, h4]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

private lemma filterMap_range_getElem?_of_mono' {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((List.range Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((List.range m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [List.range_succ, List.filterMap_append]
      have hs' := hm' m' (Nat.lt_succ_self m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((List.range m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [List.range_succ, List.filterMap_append]
      rcases hfm : f m with _ | bm
      · have hs := hall m (Nat.lt_succ_self m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [List.filterMap_cons_some hfm, List.filterMap_nil]
        by_cases hrm : r < m
        · rw [List.getElem?_append_left (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((List.range Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := List.mem_range.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (List.range Q) = (List.range (Q - m)).map (m + ·) := by
          have hsplit : List.range Q = List.range m ++ (List.range (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_singleton, List.append_assoc]
          rw [hsplit, List.drop_left' (List.length_range (n := m))]
        rw [hdrop] at hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (List.range Q).filterMap f = (List.range m).filterMap f := by
      rw [← List.take_append_drop m (List.range Q), List.filterMap_append, hpost_nil,
        List.append_nil, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp; omega))

private def parsCanonicalBaseNat
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.rowStride
  let r := u % P.rowStride
  let cfg := cfgAt t
  if hr1 : r < microBCtrl P.M then
    encodeCtrlBits P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < microBCtrl P.M + microBSym P.M then
    encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2)
      ⟨r - microBCtrl P.M, by rw [microBSym_def] at hr2; omega⟩
  else
    let rem := r - (microBCtrl P.M + microBSym P.M)
    let kj := rem / microBSym P.M
    let b := rem % microBSym P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      encodeOptFinBits P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?)
        ⟨b, Nat.mod_lt _ (by rw [microBSym_def]; exact bitWidth_pos _)⟩
    else false

private def parsCanonicalBase
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : Fin P.numBaseVars) : Bool :=
  P.parsCanonicalBaseNat cfgAt u.val

private lemma rowStride_pos' : 0 < P.rowStride := by
  have := bitWidth_pos (P.M.C + 1)
  rw [rowStride_def, microBSym_def]
  omega

private lemma parsCanonicalBase_wiresCtrl
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.parsCanonicalBase cfgAt ∘ P.wiresCtrl t ht =
      encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.val < P.rowStride := by have := i.isLt; rw [rowStride_def]; omega
  change P.parsCanonicalBaseNat cfgAt (t * P.rowStride + i.val) = _
  dsimp only [parsCanonicalBaseNat]
  have hdiv : (t * P.rowStride + i.val) / P.rowStride = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.rowStride_pos', Nat.div_eq_of_lt hi_rs, Nat.add_zero]
  have hmod : (t * P.rowStride + i.val) % P.rowStride = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, i.isLt, ↓reduceDIte]

private lemma parsCanonicalBase_wiresHead
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.parsCanonicalBase cfgAt ∘ P.wiresHead t ht =
      encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : microBCtrl P.M + i.val < P.rowStride := by have := i.isLt; rw [rowStride_def]; omega
  change P.parsCanonicalBaseNat cfgAt (t * P.rowStride + microBCtrl P.M + i.val) = _
  dsimp only [parsCanonicalBaseNat]
  have hdiv : (t * P.rowStride + microBCtrl P.M + i.val) / P.rowStride = t := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.rowStride_pos', Nat.div_eq_of_lt hi_rs,
      Nat.add_zero]
  have hmod : (t * P.rowStride + microBCtrl P.M + i.val) % P.rowStride =
      microBCtrl P.M + i.val := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, show ¬ (microBCtrl P.M + i.val < microBCtrl P.M) by omega,
    Nat.add_lt_add_left i.isLt (microBCtrl P.M), ↓reduceDIte]
  exact congrArg (encodeOptFinBits P.M.C _) (Fin.ext (by simp))

private lemma parsCanonicalBase_wiresCell
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.parsCanonicalBase cfgAt ∘ P.wiresCell t ht k j hj =
      encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.val * P.S + j < P.M.nK * P.S := by
    calc k.val * P.S + j < k.val * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k.val + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.isLt
  have hkjb : (k.val * P.S + j) * microBSym P.M + i.val < P.M.nK * P.S * microBSym P.M := by
    calc (k.val * P.S + j) * microBSym P.M + i.val
        < (k.val * P.S + j) * microBSym P.M + microBSym P.M := Nat.add_lt_add_left i.isLt _
      _ = (k.val * P.S + j + 1) * microBSym P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * microBSym P.M := Nat.mul_le_mul_right _ hkj
  let off := microBCtrl P.M + microBSym P.M + ((k.val * P.S + j) * microBSym P.M + i.val)
  have hoff_rs : off < P.rowStride := by dsimp only [off]; rw [rowStride_def]; omega
  change P.parsCanonicalBaseNat cfgAt
    (t * P.rowStride + microBCtrl P.M + microBSym P.M + (k.val * P.S + j) * microBSym P.M +
        i.val) = _
  have hval : t * P.rowStride + microBCtrl P.M + microBSym P.M +
      (k.val * P.S + j) * microBSym P.M + i.val = t * P.rowStride + off := by
          dsimp only [off]; omega
  rw [hval]
  dsimp only [parsCanonicalBaseNat]
  have hdiv : (t * P.rowStride + off) / P.rowStride = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.rowStride_pos', Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
  have hmod : (t * P.rowStride + off) % P.rowStride = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
  have hrem : off - (microBCtrl P.M + microBSym P.M) =
      (k.val * P.S + j) * microBSym P.M + i.val := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < microBSym P.M := by rw [microBSym_def]; exact bitWidth_pos _
  have hdiv1 : ((k.val * P.S + j) * microBSym P.M + i.val) / microBSym P.M = k.val * P.S + j := by
    rw [Nat.mul_comm _ (microBSym P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.isLt,
      Nat.add_zero]
  have hmod1 : ((k.val * P.S + j) * microBSym P.M + i.val) % microBSym P.M = i.val := by
    rw [Nat.mul_comm _ (microBSym P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hdiv2 : (k.val * P.S + j) / P.S = k.val := by
    rw [Nat.mul_comm k.val P.S, Nat.mul_add_div P.S_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod2 : (k.val * P.S + j) % P.S = j := by
    rw [Nat.mul_comm k.val P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < microBCtrl P.M) by dsimp only [off]; omega,
    show ¬ (off < microBCtrl P.M + microBSym P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.isLt, hk_eq]

private lemma eq_parsCanonicalBase_of_wires (base : Fin P.numBaseVars → Bool)
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hctrl : ∀ t (ht : t ≤ P.T),
      base ∘ P.wiresCtrl t ht = encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1)
    (hhead : ∀ t (ht : t ≤ P.T),
      base ∘ P.wiresHead t ht =
        encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2))
    (hcell : ∀ t (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      base ∘ P.wiresCell t ht k j hj = encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?)) :
    base = P.parsCanonicalBase cfgAt := by
  funext u
  let t := u.val / P.rowStride
  let r := u.val % P.rowStride
  have hu_num : u.val < (P.T + 1) * P.rowStride := by
    rw [← numBaseVars_def]; exact u.isLt
  have ht_lt : t < P.T + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ht : t ≤ P.T := Nat.lt_succ_iff.mp ht_lt
  have hr_lt : r < P.rowStride := Nat.mod_lt _ P.rowStride_pos'
  have hut : u.val = t * P.rowStride + r := by
    have hdm := Nat.div_add_mod u.val P.rowStride
    dsimp only [t, r]; linarith
  by_cases hr1 : r < microBCtrl P.M
  · have hu_w : u = P.wiresCtrl t ht ⟨r, hr1⟩ :=
      Fin.ext (by rw [wiresCtrl_val, ctrlVar_def, hut])
    rw [hu_w]
    calc
      base (P.wiresCtrl t ht ⟨r, hr1⟩) = (base ∘ P.wiresCtrl t ht) ⟨r, hr1⟩ := rfl
      _ = encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 ⟨r, hr1⟩ :=
          congrFun (hctrl t ht) ⟨r, hr1⟩
      _ = (P.parsCanonicalBase cfgAt ∘ P.wiresCtrl t ht) ⟨r, hr1⟩ :=
          congrFun (P.parsCanonicalBase_wiresCtrl cfgAt t ht).symm ⟨r, hr1⟩
  · by_cases hr2 : r < microBCtrl P.M + microBSym P.M
    · let b : Fin (microBSym P.M) := ⟨r - microBCtrl P.M, by omega⟩
      have hu_w : u = P.wiresHead t ht b :=
        Fin.ext (by rw [wiresHead_val, headVar_def, hut]; dsimp only [b]; omega)
      rw [hu_w]
      calc
        base (P.wiresHead t ht b) = (base ∘ P.wiresHead t ht) b := rfl
        _ = encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) b :=
            congrFun (hhead t ht) b
        _ = (P.parsCanonicalBase cfgAt ∘ P.wiresHead t ht) b :=
            congrFun (P.parsCanonicalBase_wiresHead cfgAt t ht).symm b
    · have hrs : P.rowStride =
          microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M :=
        P.rowStride_def
      let rem := r - (microBCtrl P.M + microBSym P.M)
      have hrem_lt : rem < P.M.nK * P.S * microBSym P.M := by omega
      have hbSym_pos : 0 < microBSym P.M := by rw [microBSym_def]; exact bitWidth_pos _
      let kj := rem / microBSym P.M
      have hkj_lt : kj < P.M.nK * P.S := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      let b : Fin (microBSym P.M) := ⟨rem % microBSym P.M, Nat.mod_lt _ hbSym_pos⟩
      let k : Fin P.M.nK := ⟨kj / P.S, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j := kj % P.S
      have hj : j < P.S := Nat.mod_lt _ P.S_pos
      have hrem_eq : rem = (k.val * P.S + j) * microBSym P.M + b.val := by
        have h1 : P.S * (kj / P.S) + kj % P.S = kj := Nat.div_add_mod kj P.S
        have h2 : microBSym P.M * (rem / microBSym P.M) + rem % microBSym P.M = rem :=
          Nat.div_add_mod rem (microBSym P.M)
        have hk_eq : k.val * P.S + j = kj := by dsimp only [k, j]; rw [Nat.mul_comm]; exact h1
        dsimp only [b]; rw [hk_eq]; dsimp only [kj]; rw [Nat.mul_comm]; exact h2.symm
      have hu_w : u = P.wiresCell t ht k j hj b := Fin.ext (by
        rw [wiresCell_val, cellVar_def, hut]
        have hrem_sub : r = microBCtrl P.M + microBSym P.M + rem := by dsimp only [rem]; omega
        rw [hrem_sub, hrem_eq]; omega)
      rw [hu_w]
      calc
        base (P.wiresCell t ht k j hj b) = (base ∘ P.wiresCell t ht k j hj) b := rfl
        _ = encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) b :=
            congrFun (hcell t ht k j hj) b
        _ = (P.parsCanonicalBase cfgAt ∘ P.wiresCell t ht k j hj) b :=
            congrFun (P.parsCanonicalBase_wiresCell cfgAt t ht k j hj).symm b

private lemma parsTableau_sound_step (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.parsStepGadgets t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : base ∘ P.wiresCtrl t (Nat.le_of_lt ht0) =
      encodeCtrlBits P.M.nPC P.M.nσ cfg.1 cfg.2.1)
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      base ∘ P.wiresCell t (Nat.le_of_lt ht0) k j hj =
        encodeOptFinBits P.M.C ((cfg.2.2 k)[j]?)) :
    let cfg' := microStep P.M.prog cfg
    base ∘ P.wiresHead t (Nat.le_of_lt ht0) =
      encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2) ∧
    base ∘ P.wiresCtrl (t + 1) ht0 =
      encodeCtrlBits P.M.nPC P.M.nσ cfg'.1 cfg'.2.1 ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      base ∘ P.wiresCell (t + 1) ht0 k j hj =
        encodeOptFinBits P.M.C ((cfg'.2.2 k)[j]?) := by
  have hctrl_dec : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht0)) =
      (cfg.1, some cfg.2.1) := by
    rw [hctrl_t, decodeCtrlBits_encodeCtrlBits]
  have hcell_dec : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k j hj) =
        (cfg.2.2 k)[j]? := fun k j hj ↦ by
    rw [hcell_t k j hj, decodeOptFinBits_encodeOptFinBits]
  have hhead_k : ∀ k : Fin P.M.nK,
      parsRelHead P.M k (base ∘ P.wiresHeadCheck t (Nat.le_of_lt ht0) k) = true := fun k ↦
    h_step ⟨microBCtrl P.M + 2 * microBSym P.M, parsRelHead P.M k,
      P.wiresHeadCheck t (Nat.le_of_lt ht0) k⟩
      (by simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
  have hhead_canon : isCanonOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht0)) = true := by
    have h0 := hhead_k (P.M.eK tm.k₀)
    rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0)] at h0
    exact (Bool.and_eq_true _ _ |>.mp h0).1
  have hhead_val : decodeOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht0)) =
      microReadHead P.M.prog cfg.1 cfg.2.2 := by
    rw [microReadHead_def]
    rcases hcfg1 : cfg.1 with _ | pc
    · have h0 := hhead_k (P.M.eK tm.k₀)
      rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h0).2
    · rcases hprog : P.M.prog pc with
        ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k k'
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1,
          hcell_dec k' 0 P.S_pos] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        simp only [↓reduceIte] at hm
        dsimp only; rw [hprog]; dsimp only
        rw [of_decide_eq_true hm, List.head?_eq_getElem?]
      · have h0 := hhead_k k'
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1,
          hcell_dec k' 0 P.S_pos] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        simp only [↓reduceIte] at hm
        dsimp only; rw [hprog]; dsimp only
        rw [of_decide_eq_true hm, List.head?_eq_getElem?]
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
      · have h0 := hhead_k (P.M.eK tm.k₀)
        rw [P.parsRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0), hctrl_dec, hcfg1] at h0
        have hm := (Bool.and_eq_true _ _ |>.mp h0).2
        dsimp only at hm; rw [hprog] at hm; dsimp only at hm
        dsimp only; rw [hprog]; dsimp only
        exact of_decide_eq_true hm
  have hhead_bits : base ∘ P.wiresHead t (Nat.le_of_lt ht0) =
      encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2) :=
    (isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mp ⟨hhead_canon, hhead_val⟩
  refine ⟨hhead_bits, ?_, fun k j hj ↦ ?_⟩
  · have hctrl_sat : parsRelCtrl P.M (base ∘ P.wiresCtrlStep t ht0) = true :=
      h_step ⟨2 * microBCtrl P.M + microBSym P.M, parsRelCtrl P.M, P.wiresCtrlStep t ht0⟩
        (by simp [parsStepGadgets_def])
    rw [P.parsRelCtrl_comp_wiresCtrlStep base t ht0, hctrl_dec, hhead_val] at hctrl_sat
    dsimp only at hctrl_sat
    rcases Bool.and_eq_true _ _ |>.mp hctrl_sat with ⟨hrel, hcan⟩
    rcases hc1 : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) with
      ⟨opc1, _ | v1⟩
    · rw [hc1] at hrel; cases hrel
    · rw [hc1] at hrel; dsimp only at hrel
      rcases of_decide_eq_true hrel with ⟨hopc1, hv1⟩
      have hdec1 : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) =
          ((microStep P.M.prog cfg).1, some (microStep P.M.prog cfg).2.1) := by
        rw [hc1, microStep_def, hopc1, hv1]
      exact (isCanonCtrlBits_and_decodeCtrlBits_iff _ _ _).mp ⟨hcan, hdec1⟩
  · have hcs := h_step
      ⟨microBCtrl P.M + 4 * microBSym P.M, parsRelCell P.M k (j == 0) (j + 1 == P.S),
        P.wiresCellStep t ht0 k j hj⟩
      (by simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.parsRelCell_comp_wiresCellStep base t ht0 k j hj, hctrl_dec] at hcs
    dsimp only at hcs
    rcases Bool.and_eq_true _ _ |>.mp hcs with ⟨hrel, hcan⟩
    have hnext_dec : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
        ((microStep P.M.prog cfg).2.2 k)[j]? := by
      rw [microStep_def]; dsimp only
      rw [getElem?_microStepStk' P.M.prog k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
      rcases hcfg1 : cfg.1 with _ | pc
      · rw [hcfg1] at hrel; dsimp only at hrel ⊢
        exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
      · rw [hcfg1] at hrel; dsimp only at hrel ⊢
        rcases hprog : P.M.prog pc with
          ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          by_cases hk' : k' = k
          · rw [ite_eq_left hk'] at hrel ⊢
            have hnx := of_decide_eq_true hrel
            by_cases hj0 : j = 0
            · simpa [hj0] using hnx
            · have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                  decodeOptFinBits P.M.C
                    (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
                simpa [hj0] using hnx
              simpa [hj0] using hnx'.trans (hcell_dec k (j - 1) (by omega))
          · rw [ite_eq_right hk'] at hrel ⊢; exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          by_cases hk' : k' = k
          · rw [ite_eq_left hk'] at hrel ⊢
            have hnx := of_decide_eq_true hrel
            by_cases hjS : j + 1 = P.S
            · simpa [hjS] using hnx
            · have hjlt : j + 1 < P.S := by omega
              have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                  decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k
                    (if j + 1 < P.S then j + 1 else j)
                    (by rw [ite_eq_left hjlt]; exact hjlt)) := by
                simpa [hjS] using hnx
              simpa [hjS] using hnx'.trans ((hcell_dec k (if j + 1 < P.S then j + 1 else j)
                (by rw [ite_eq_left hjlt]; exact hjlt)).trans (by simp [hjlt]))
          · rw [ite_eq_right hk'] at hrel ⊢; exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
        · rw [hprog] at hrel; dsimp only at hrel ⊢
          exact (of_decide_eq_true hrel).trans (hcell_dec k j hj)
    exact (isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mp ⟨hcan, hnext_dec⟩

private lemma parsTableau_base_extract (base : Fin P.numBaseVars → Bool)
    (hg_mem : ∀ g ∈ P.parsTableauGadgets, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ (∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true) ∧
      base = P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t] initCfg) := by
  have h_initCtrl : microRelInitCtrl P.M (base ∘ P.wiresCtrl 0 (Nat.zero_le _)) = true :=
    hg_mem ⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩
      (by simp [parsTableauGadgets_def])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.parsInitCellGadget k j.val j.isLt).2.1
        (base ∘ (P.parsInitCellGadget k j.val j.isLt).2.2) = true := fun k j ↦ hg_mem _ (by
    simp only [parsTableauGadgets_def, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.witnessBlankGadget r hr).2.1 (base ∘ (P.witnessBlankGadget r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
      simp only [parsTableauGadgets_def, List.mem_append, List.mem_pmap]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : GSpec P.numBaseVars), g ∈ P.parsStepGadgets t.val t.isLt →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦ hg_mem _ (by
    simp only [parsTableauGadgets_def, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and]
    exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : microRelAccept P.M P.isAcceptSym
      (base ∘ appendWires (P.wiresCtrl P.T le_rfl)
        (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)) = true :=
    hg_mem ⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
      appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩
      (by simp [parsTableauGadgets_def])
  have h_headT : parsRelFixSym P.M none (base ∘ P.wiresHead P.T le_rfl) = true :=
    hg_mem ⟨microBSym P.M, parsRelFixSym P.M none, P.wiresHead P.T le_rfl⟩
      (by simp [parsTableauGadgets_def])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match decodeOptFinBits P.M.C
          (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (List.range P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [witnessBlankGadget_def] at hwb; dsimp only at hwb
    rw [P.microRelWitnessBlank_comp_appendWires'] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dite_eq_left (by omega : r < P.Q)] at h0
    rw [dite_eq_left hr]
    rcases hcell0 : decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.inSyms.length + r < P.S),
      base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj =
        encodeOptFinBits P.M.C ((w.map P.inR)[r]?) := by
    intro r hr hj
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.inSyms.length + r, hj⟩
    rw [parsInitCellGadget_def] at hwc; dsimp only at hwc
    rw [ite_eq_left rfl, dite_eq_right (by omega), ite_eq_left (by omega)] at hwc
    dsimp only at hwc; rw [parsRelWitnessCell_def, microRelWitnessCell_def] at hwc
    rcases Bool.and_eq_true _ _ |>.mp hwc with ⟨hcan, hrel⟩
    have hval : (w.map P.inR)[r]? = decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj) := by
      dsimp only [w]
      rw [List.getElem?_map, filterMap_range_getElem?_of_mono' witOpt hwit_mono r hr]
      dsimp only [witOpt]; rw [dite_eq_left hr]
      rcases hcell : decodeOptFinBits P.M.C
          (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj) with
        _ | c
      · rfl
      · rw [hcell] at hrel
        rcases of_decide_eq_true hrel with rfl | rfl
        · simp [P.inR_injective.ne Bool.false_ne_true]
        · simp
    exact (isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mp ⟨hcan, hval.symm⟩
  let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.pcMain, P.M.vInit,
      fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (microStep P.M.prog)^[t] initCfg
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      base ∘ P.wiresCtrl t ht = encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        base ∘ P.wiresCell t ht k j hj = encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [microRelInitCtrl_def] at h_initCtrl
      refine ⟨(decodeCtrlBits_eq_some_iff _ P.M.pcMain P.M.vInit).mp
        (of_decide_eq_true h_initCtrl), fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [parsInitCellGadget_def] at hic
      dsimp only [cfgAt, initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [ite_eq_left rfl] at hic ⊢
        by_cases h1 : j < P.inSyms.length
        · rw [dite_eq_left h1] at hic; dsimp only at hic
          rw [parsRelFixSym_eq_true_iff] at hic
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          exact hic
        · rw [dite_eq_right h1] at hic
          by_cases h2 : j < P.inSyms.length + P.Q
          · rw [List.getElem?_append_right (by omega)]
            have hr : j - P.inSyms.length < P.Q := by omega
            have hjeq : P.inSyms.length + (j - P.inSyms.length) = j := by omega
            have hw' := hwit_cell (j - P.inSyms.length) hr (by omega)
            have hwires : P.wiresCell 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
                (P.inSyms.length + (j - P.inSyms.length)) (by omega) =
                P.wiresCell 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [wiresCell_def, hjeq])
            rwa [hwires] at hw'
          · rw [ite_eq_right h2] at hic; dsimp only at hic
            rw [parsRelFixSym_eq_true_iff] at hic
            rw [List.getElem?_eq_none (by simp; omega)]
            exact hic
      · rw [ite_eq_right hk] at hic ⊢; dsimp only at hic
        rw [parsRelFixSym_eq_true_iff] at hic
        simpa using hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
      have hlen_t : ∀ k : Fin P.M.nK, ((cfgAt t).2.2 k).length < P.S := fun k ↦ by
        have h1 : ((cfgAt t).2.2 k).length ≤ (initCfg.2.2 k).length + t :=
          length_iterate_microStep_le P.M.prog initCfg t k
        have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
          dsimp only [initCfg]; split_ifs <;> simp; omega
        have := P.hS; omega
      have hst := P.parsTableau_sound_step base t ht (h_step ⟨t, ht⟩) (cfgAt t)
        hlen_t hctrl_t hcell_t
      simpa only [cfgAt, Function.iterate_succ_apply'] using hst.2
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  rw [P.microRelAccept_comp_appendWires', hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.S_pos,
    decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits] at h_acc
  dsimp only at h_acc
  rcases hres1 : (cfgAt P.T).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : ((cfgAt P.T).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      have hhead : ∀ (t : ℕ) (ht : t ≤ P.T),
          base ∘ P.wiresHead t ht =
            encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
        intro t ht
        by_cases hlt : t < P.T
        · obtain ⟨hctrl_t, hcell_t⟩ := hsim t (Nat.le_of_lt hlt)
          have hlen_t : ∀ k : Fin P.M.nK, ((cfgAt t).2.2 k).length < P.S := fun k ↦ by
            have h1 : ((cfgAt t).2.2 k).length ≤ (initCfg.2.2 k).length + t :=
              length_iterate_microStep_le P.M.prog initCfg t k
            have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
              dsimp only [initCfg]; split_ifs <;> simp; omega
            have := P.hS; omega
          exact (P.parsTableau_sound_step base t hlt (h_step ⟨t, hlt⟩) (cfgAt t)
            hlen_t hctrl_t hcell_t).1
        · obtain rfl : t = P.T := by omega
          rw [parsRelFixSym_eq_true_iff] at h_headT
          rw [microReadHead_def, hres1]
          exact h_headT
      refine ⟨w, hw_len, hres1, ⟨sym, by rwa [List.head?_eq_getElem?], h_acc⟩, ?_⟩
      exact P.eq_parsCanonicalBase_of_wires base cfgAt (fun t ht ↦ (hsim t ht).1) hhead
        (fun t ht k j hj ↦ (hsim t ht).2 k j hj)
  · rw [hres1] at h_acc; cases h_acc

private lemma parsTableau_complete_step (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : GSpec P.numBaseVars) (hg : g ∈ P.parsStepGadgets t.val t.isLt) :
    let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (microStep P.M.prog)^[s] initCfg
    g.2.1 (P.parsCanonicalBase cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [parsStepGadgets_def, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.parsRelCtrl_comp_wiresCtrlStep]
    dsimp only
    rw [P.parsCanonicalBase_wiresCtrl, P.parsCanonicalBase_wiresHead,
      P.parsCanonicalBase_wiresCtrl, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits, decodeCtrlBits_encodeCtrlBits]
    have hstep : cfgAt (t.val + 1) = microStep P.M.prog (cfgAt t.val) :=
      Function.iterate_succ_apply' _ t.val initCfg
    rw [hstep, microStep_def]
    have hcan : isCanonCtrlBits P.M.nPC P.M.nσ
        (encodeCtrlBits P.M.nPC P.M.nσ
          (microStepCtrl P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.1
            (microReadHead P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.2)).1
          (microStepCtrl P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.1
            (microReadHead P.M.prog (cfgAt t.val).1 (cfgAt t.val).2.2)).2) = true :=
      ((isCanonCtrlBits_and_decodeCtrlBits_iff _ _ _).mpr rfl).1
    simp [hcan]
  · dsimp only
    rw [P.parsRelHead_comp_wiresHeadCheck]
    dsimp only
    rw [P.parsCanonicalBase_wiresCtrl, P.parsCanonicalBase_wiresHead,
      P.parsCanonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits, microReadHead_def]
    rw [isCanonOptFinBits_encodeOptFinBits, Bool.true_and]
    rcases hpc : (cfgAt t.val).1 with _ | pc
    · simp
    · dsimp only
      obtain ⟨op, hop⟩ : ∃ op, P.M.prog pc = op := ⟨_, rfl⟩
      simp only [hop]
      rcases op with ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · simp
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · simp
      · simp
      · simp
      · simp
  · dsimp only
    rw [P.parsRelCell_comp_wiresCellStep]
    dsimp only
    rw [P.parsCanonicalBase_wiresCtrl, P.parsCanonicalBase_wiresCell,
      P.parsCanonicalBase_wiresCell, P.parsCanonicalBase_wiresCell,
      P.parsCanonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits]
    rw [isCanonOptFinBits_encodeOptFinBits, Bool.and_true]
    have hlen_t : ((cfgAt t.val).2.2 k).length < P.S := by
      have h1 : ((cfgAt t.val).2.2 k).length ≤ (initCfg.2.2 k).length + t.val :=
        length_iterate_microStep_le P.M.prog initCfg t.val k
      have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.isLt; omega
    have hstep : (cfgAt (t.val + 1)).2.2 k =
        microStepStk P.M.prog k (cfgAt t.val).1 (cfgAt t.val).2.1 ((cfgAt t.val).2.2 k) := by
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply', microStep_def]
    rw [hstep, getElem?_microStepStk' P.M.prog k (cfgAt t.val).1 (cfgAt t.val).2.1
      ((cfgAt t.val).2.2 k) hlen_t j.val j.isLt]
    rcases hpc : (cfgAt t.val).1 with _ | pc
    · simp
    · dsimp only
      obtain ⟨op, hop⟩ : ∃ op, P.M.prog pc = op := ⟨_, rfl⟩
      simp only [hop]
      rcases op with ⟨k', _, _⟩ | _ | ⟨k', _, _⟩ | _ | _ | _ | _
      · dsimp only
        by_cases hk' : k' = k <;> by_cases hj0 : j.val = 0 <;> simp [hk', hj0]
      · simp
      · dsimp only
        by_cases hk' : k' = k
        · by_cases hjS : j.val + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.val + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

private lemma parsTableau_complete_of_witness (w : List Bool) (hw_len : w.length ≤ P.Q)
    (hpc_T : ((microStep P.M.prog)^[P.T]
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])).1 = none)
    (hsym : ∃ sym : Fin P.M.C, (((microStep P.M.prog)^[P.T]
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])).2.2
        (P.M.eK tm.k₁)).head? = some sym ∧ P.isAcceptSym sym = true) :
    let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
    ∀ g ∈ P.parsTableauGadgets,
      g.2.1 (P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t] initCfg) ∘ g.2.2) = true := by
  intro initCfg g hg
  rcases hsym with ⟨sym, hhead_T, hacc_sym⟩
  let cfgAt (t : ℕ) := (microStep P.M.prog)^[t] initCfg
  simp only [parsTableauGadgets_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | (rfl | rfl)
  · dsimp only; rw [microRelInitCtrl_def]
    rw [P.parsCanonicalBase_wiresCtrl cfgAt 0 (Nat.zero_le _), decodeCtrlBits_encodeCtrlBits]
    simp [cfgAt, initCfg]
  · rw [parsInitCellGadget_def]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [ite_eq_left hk]
      have hstk0 : (cfgAt 0).2.2 k = P.inSyms ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.val < P.inSyms.length
      · rw [dite_eq_left hj_in]; dsimp only; rw [parsRelFixSym_eq_true_iff]
        rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt,
          hstk0, List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
      · rw [dite_eq_right hj_in]
        by_cases hj_w : j.val < P.inSyms.length + P.Q
        · rw [ite_eq_left hj_w]; dsimp only
          rw [parsRelWitnessCell_def, microRelWitnessCell_def]
          rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt]
          have hcan : isCanonOptFinBits P.M.C
              (encodeOptFinBits P.M.C (((cfgAt 0).2.2 k)[j.val]?)) = true :=
            ((isCanonOptFinBits_and_decodeOptFinBits_iff P.M.C _ _).mpr rfl).1
          rw [hcan, Bool.true_and, decodeOptFinBits_encodeOptFinBits, hstk0,
            List.getElem?_append_right (by omega), List.getElem?_map]
          rcases w[j.val - P.inSyms.length]? with _ | (_ | _) <;> simp
        · rw [ite_eq_right hj_w]; dsimp only; rw [parsRelFixSym_eq_true_iff]
          rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt,
            hstk0, List.getElem?_eq_none (by simp; omega)]
    · rw [ite_eq_right hk]; dsimp only; rw [parsRelFixSym_eq_true_iff]
      rw [P.parsCanonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.val j.isLt]
      simp [cfgAt, initCfg, hk]
  · rw [witnessBlankGadget_def]; dsimp only
    rw [P.microRelWitnessBlank_comp_appendWires', P.parsCanonicalBase_wiresCell,
      P.parsCanonicalBase_wiresCell, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.inSyms ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.inSyms ++ w.map P.inR)[P.inSyms.length + r.val]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.inSyms ++ w.map P.inR)[P.inSyms.length + (r.val + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.parsTableau_complete_step w hw_len t g hg
  · dsimp only
    rw [P.microRelAccept_comp_appendWires', P.parsCanonicalBase_wiresCtrl,
      P.parsCanonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits,
      decodeOptFinBits_encodeOptFinBits]
    rw [List.head?_eq_getElem?] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym
  · dsimp only
    rw [parsRelFixSym_eq_true_iff, P.parsCanonicalBase_wiresHead cfgAt P.T le_rfl]
    dsimp only [cfgAt]
    rw [microReadHead_def, hpc_T]

private lemma parsCanonicalBase_witness_inj {w₁ w₂ : List Bool}
    (hw₁ : w₁.length ≤ P.Q) (hw₂ : w₂.length ≤ P.Q)
    (heq :
      P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w₁.map P.inR else [])) =
      P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w₂.map P.inR else []))) :
    w₁ = w₂ := by
  refine List.ext_getElem? fun r ↦ ?_
  by_cases hr : r < P.Q
  · have hj : P.inSyms.length + r < P.S := by have := P.hS; omega
    have hcomp := congrArg (· ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
      (P.inSyms.length + r) hj) heq
    rw [P.parsCanonicalBase_wiresCell, P.parsCanonicalBase_wiresCell] at hcomp
    have hdec := congrArg (decodeOptFinBits P.M.C) hcomp
    rw [decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits] at hdec
    simp only [Function.iterate_zero_apply, ↓reduceIte,
      List.getElem?_append_right (Nat.le_add_right _ _),
      show P.inSyms.length + r - P.inSyms.length = r by omega, List.getElem?_map] at hdec
    rcases h1 : w₁[r]? with _ | b1 <;> rcases h2 : w₂[r]? with _ | b2
    · rfl
    · rw [h1, h2] at hdec; simp at hdec
    · rw [h1, h2] at hdec; simp at hdec
    · rw [h1, h2] at hdec
      exact congrArg some (P.inR_injective (Option.some.inj hdec))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Parsimonious bijection between satisfying truth assignments of `P.parsTableauInstance` and
accepting binary witnesses `w : List Bool` with `w.length ≤ P.Q`. -/
noncomputable def parsTableauInstanceEquiv :
    {τ : Fin P.parsTableauInstance.numVars → Bool //
      ∀ c ∈ P.parsTableauInstance.clauses, c.Satisfies τ} ≃
    {w : List Bool //
      w.length ≤ P.Q ∧
        let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
        let res := (microStep P.M.prog)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.isAcceptSym sym = true} := by
  classical
  let W := {w : List Bool //
    w.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true}
  let Base := {base : Fin P.numBaseVars → Bool //
    ∀ g ∈ P.parsTableauGadgets, g.2.1 (base ∘ g.2.2) = true}
  have hBaseW : Base ≃ W :=
    { toFun := fun ⟨base, hbase⟩ ↦
        let hex := P.parsTableau_base_extract base hbase
        ⟨Classical.choose hex,
          (Classical.choose_spec hex).1,
          (Classical.choose_spec hex).2.1,
          (Classical.choose_spec hex).2.2.1⟩
      invFun := fun ⟨w, hw, hpc, hsym⟩ ↦
        ⟨P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])),
          P.parsTableau_complete_of_witness w hw hpc hsym⟩
      left_inv := fun ⟨base, hbase⟩ ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (P.parsTableau_base_extract base hbase)).2.2.2.symm
      right_inv := fun ⟨w, hw, hpc, hsym⟩ ↦ by
        apply Subtype.ext
        let base := P.parsCanonicalBase (fun t ↦ (microStep P.M.prog)^[t]
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else []))
        have hbase : ∀ g ∈ P.parsTableauGadgets, g.2.1 (base ∘ g.2.2) = true :=
          P.parsTableau_complete_of_witness w hw hpc hsym
        have hspec := Classical.choose_spec (P.parsTableau_base_extract base hbase)
        exact P.parsCanonicalBase_witness_inj hspec.1 hw hspec.2.2.2.symm }
  exact (parsInstGadgetListEquiv (parsMicroAuxBound P.M P.inR P.isAcceptSym)
    P.parsTableauGadgets P.parsTableauGadgets_aux_le).trans hBaseW

/-- Exact cardinality of satisfying truth assignments of `P.parsTableauInstance` equals the number
of accepting binary witnesses `w : List Bool` of length `≤ P.Q`. -/
theorem natCard_parsTableauInstance :
    Nat.card {τ : Fin P.parsTableauInstance.numVars → Bool //
        ∀ c ∈ P.parsTableauInstance.clauses, c.Satisfies τ} =
      Nat.card {w : List Bool //
        w.length ≤ P.Q ∧
          let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
            (some P.M.pcMain, P.M.vInit,
              fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
          let res := (microStep P.M.prog)^[P.T] initCfg
          res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
            P.isAcceptSym sym = true} :=
  Nat.card_congr P.parsTableauInstanceEquiv

end TableauParams

end Computability


/-!
# Polynomial-Time Parsimonious Cook–Levin Reduction

Proves polynomial-time constructibility of the parsimonious Cook–Levin 3-SAT tableau
(`Computability.computableInPolyTime_parsTableauInstance`) from any finite-alphabet encoding
`ea : α → List αΓ`, and establishes the parsimonious `#P`-to-3-SAT cardinality reduction
(`Computability.polyTimeParsimonious_of_inSharpP_threeSAT`) under standard Lean axioms.

## Main declarations

- `Computability.computableInPolyTime_parsTableauInstance`: unconditional polynomial-time
  computability of
  `x ↦ (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).parsTableauInstance`.
- `Computability.polyTimeParsimonious_of_inSharpP_threeSAT`: every `f ∈ InSharpP ea` admits a
  polynomial-time reduction `red : α → ThreeSATInstance` preserving exact assignment cardinality
  `f x = Nat.card {τ : Fin (red x).numVars → Bool // ∀ c ∈ (red x).clauses, c.Satisfies τ}`.

## References

* Stephen A. Cook (1971), The complexity of theorem-proving procedures, STOC 1971 — foundational
  Cook–Levin theorem (missing from docstring and JSONL annotations).
* Leonid A. Levin (1973), Universal sequential search problems, Problems of Information
  Transmission 9(3) — independent formulation of NP-completeness / Cook–Levin reduction.
* Leslie G. Valiant (1979), The complexity of computing the permanent, Theoretical Computer
  Science 8(2) — foundational definition of #P and parsimonious completeness of #3-SAT.
* Lennard Gäher & Fabian Kunze (2021), Mechanising Complexity Theory: The Cook-Levin Theorem in
  Coq (CPP 2021) / Frank J. Balbach (Isabelle/AFP), The Cook-Levin Theorem — landmark prior
  mechanizations of Cook–Levin.
* Prior mechanization — Coq (CPP 2021 / Coq Library of Undecidability Proofs): Lennard Gäher &
  Fabian Kunze, 'Mechanising Complexity Theory: The Cook-Levin Theorem in Coq' (decision
  Cook–Levin)
* Prior mechanization — Isabelle/HOL (Archive of Formal Proofs): Frank J. Balbach, 'The
  Cook-Levin Theorem' (decision Cook–Levin)
-/



namespace Computability
open Turing
@[expose] def verifierTableauParams {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) : TableauParams tm where
  M := M
  inR := inR
  inR_injective := hinR
  isAcceptSym := isAcceptSym
  inSyms := (ea x).map inL
  Q := q.eval (ea x).length
  T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
  S := (ea x).length + q.eval (ea x).length +
    M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
  hS := by simp only [List.length_map]; exact le_rfl

/-- Definitional unfolding of `Computability.verifierTableauParams`. -/
lemma verifierTableauParams_def {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x =
      { M := M, inR := inR, inR_injective := hinR, isAcceptSym := isAcceptSym,
        inSyms := (ea x).map inL, Q := q.eval (ea x).length,
        T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length),
        S := (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1,
        hS := by simp only [List.length_map]; exact le_rfl } := rfl

@[simp] lemma verifierTableauParams_M {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).M = M := rfl

@[simp] lemma verifierTableauParams_inR {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inR = inR := rfl

@[simp] lemma verifierTableauParams_isAcceptSym {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym = isAcceptSym := rfl

@[simp] lemma verifierTableauParams_inSyms {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inSyms = (ea x).map inL := rfl

@[simp] lemma verifierTableauParams_Q {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).Q = q.eval (ea x).length := rfl

@[simp] lemma verifierTableauParams_T {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).T =
      M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl

@[simp] lemma verifierTableauParams_S {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).S =
      (ea x).length + q.eval (ea x).length +
        M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl



open Turing

/-! ### Section 1: List `zipIdx` Splitting & Local Polytime Combinators -/

private lemma zipIdx_append_flatMap {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, List.flatMap_append]

private lemma map_range_zipIdx {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
      (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

private lemma pmap_range_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ List.range n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((List.range n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (Nat.zero_lt_succ m)
    have hpmap : (List.range (m + 1)).pmap f hmem =
        (List.range (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, Nat.zero_add,
        fTot, dite_eq_left hi]
    rw [hpmap, map_range_zipIdx fTot (m + 1) 0 k, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m + 1 := List.mem_range.mp hi
    simp only [Nat.zero_add, fTot, dite_eq_left hi']
    exact hFG i hi'

private lemma map_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).map f =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

private lemma pmap_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ List.finRange n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)), k + i) =
      G i) :
    (((List.finRange n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).pmap f hmem =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)))
        (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap _ _ k F G hFG

private lemma flatMap_const_length_zipIdx_flatMap {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F =
      (List.finRange n).flatMap fun t ↦ ((f t).zipIdx (k + t.val * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [List.flatMap_cons, zipIdx_append_flatMap, hlen x, ih (k₀ + c),
        List.zipIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [List.zipIdx_cons, List.flatMap_cons, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [Nat.add_one_mul]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (List.finRange n) k]
  have hfin : (List.finRange n).zipIdx 0 = (List.finRange n).map fun t ↦ (t, t.val) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfin, List.flatMap_map]

private lemma flatMap_const_length_zipIdx_range {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  rw [flatMap_const_length_zipIdx_flatMap f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hG t ht

private lemma length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst' [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp' {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private noncomputable def parsClauses (B : ℕ) {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (GadgetClause arity) :=
  parsCompiledClauses B R

private lemma parsClauses_eq (B : ℕ) {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    parsClauses B R = parsCompiledClauses B R := rfl

attribute [irreducible] parsClauses

private lemma pencodeParsRel [Finite αΓ] (B : ℕ) {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B R) (fun i ↦ wires i x) (auxBase x)) :=
  computableInPolyTime_encodeGadget (parsClauses B R) wires auxBase hw ha

private lemma pfinFlatMap [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, ComputableInPolyTime ea (id : List Bool → List Bool) (f k)) →
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => pconst' []
  | _ + 1, f, hf =>
    (papp' (hf 0) (pfinFlatMap (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

private def finCascade {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else finCascade pred branch r (Nat.le_of_lt hr) x

private lemma finCascade_eq {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.val < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      finCascade pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [finCascade]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.val ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [ite_eq_right (by simp [hcr])]
      exact finCascade_eq pred branch r (Nat.le_of_lt hr) x c (by omega) hpred

private lemma pfinCascade [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, ComputableInPolyTime ea encodeBool (pred c))
    (hbr : ∀ c, ComputableInPolyTime ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      ComputableInPolyTime ea (id : List Bool → List Bool) (finCascade pred branch r hr)
  | 0, _ => pconst' []
  | r + 1, hr =>
    ComputableInPolyTime.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (pfinCascade pred branch hpred hbr r (Nat.le_of_lt hr))

end LocalCombinators

/-! ### Section 2: Polynomial-Time Computability of `parsTableauInstance` -/

section ParsTableauPolyTime

private noncomputable def encParsSlot {N₀ : ℕ} (B : ℕ) (p : GSpec N₀ × ℕ) : List Bool :=
  encodeGadget (parsClauses B p.1.2.1) (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

private abbrev vP (x : α) : TableauParams tm :=
  verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x

private lemma polyTime_vP_Q :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).Q) :=
  computableInPolyTime_evalPoly_unary ea q

private lemma polyTime_vP_T :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).T) :=
  (pmul' (pconst' M.maxDepth)
    (computableInPolyTime_evalPoly_unary ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
      simp [vP, Polynomial.eval_comp]

private lemma polyTime_vP_S :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
  padd' (padd' (padd' (computableInPolyTime_length ea)
    (polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime))
    (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime)) (pconst' 1)

private lemma polyTime_vP_rowStride :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).rowStride) :=
  (padd' (pconst' (microBCtrl M + microBSym M))
    (pmul' (pmul' (pconst' M.nK) (polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime))
      (pconst' (microBSym M)))).of_eq fun x ↦ by
        rw [TableauParams.rowStride_def]; simp [vP]

private lemma polyTime_vP_numBaseVars :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars) :=
  (pmul' (padd' (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime) (pconst' 1))
    (polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime)).of_eq fun x ↦ by
      rw [TableauParams.numBaseVars_def]

private lemma parsInitCellGadget_eq_in {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.inSyms.length) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelFixSym P.M (some (P.inSyms[j]'hj1)),
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_left hk, dite_eq_left hj1]

private lemma parsInitCellGadget_eq_wit {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : j < P.inSyms.length + P.Q) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelWitnessCell P.M P.inR,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_left hk, dite_eq_right hj1, ite_eq_left hj2]

private lemma parsInitCellGadget_eq_none_ge {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : ¬ j < P.inSyms.length + P.Q) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelFixSym P.M none,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_left hk, dite_eq_right hj1, ite_eq_right hj2]

private lemma parsInitCellGadget_eq_none_ne {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelFixSym P.M none,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_right hk]

private lemma polyTime_parsBlock1 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt).zipIdx
        1).flatMap
        (encParsSlot (parsMicroAuxBound M inR isAcceptSym))) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  refine (pfinFlatMap (m := M.nK)
    (fun k x ↦ (((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt).zipIdx
      (1 + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (encParsSlot B))
    fun k ↦ ?_).of_eq fun x ↦
    (flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map
        fun j ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt)
      (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (encParsSlot B)).symm
  let eaJ := encodeProdList ea unaryUnit
  have hx : ComputableInPolyTime eaJ ea Prod.fst := pfst'
  have hj : ComputableInPolyTime eaJ unaryUnit Prod.snd := psnd'
  let cellWire (p : α × ℕ) (i : Fin (microBSym M)) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 k.val p.2 i.val
  have hwCell (i : Fin (microBSym M)) :
      ComputableInPolyTime eaJ unaryUnit (fun p : α × ℕ ↦ cellWire p i) :=
    (padd' (pconst' (microBCtrl M + microBSym M))
      (padd' (pmul' (padd' (pmul' (pconst' k.val) (hx.comp hS)) hj)
        (pconst' (microBSym M))) (pconst' i.val))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [TableauParams.cellVar_def]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (1 + k.val * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B
  have haux : ComputableInPolyTime eaJ unaryUnit auxSlot :=
    padd' (hx.comp hN0)
      (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' k.val) (hx.comp hS))) hj) (pconst' B))
  have hNone := pencodeParsRel B (parsRelFixSym M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := pencodeParsRel B (parsRelWitnessCell M inR)
    (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : ComputableInPolyTime eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        finCascade (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ encodeGadget (parsClauses B (parsRelFixSym M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine pfinCascade _ _ (fun c ↦ ?_)
      (fun c ↦ pencodeParsRel B (parsRelFixSym M (some c))
        (fun i p ↦ cellWire p i) auxSlot hwCell haux) M.C le_rfl
    have hmap : ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((computableInPolyTime_id (id : List αΓ → List αΓ)).comp
        (computableInPolyTime_map (fun a : αΓ ↦ decide (inL a = c)))).reencode fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp computableInPolyTime_list_getD
  have hBody := ComputableInPolyTime.ite (pconst' (decide (k = M.eK tm.k₀)))
    (ComputableInPolyTime.ite (plt' hj (hx.comp hn)) hInputSym
      (ComputableInPolyTime.ite (plt' hj (padd' (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.build_flatMap_bool hBody).of_eq fun x ↦ ?_
  symm
  refine map_finRange_zipIdx_flatMap
    (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt)
    (1 + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encParsSlot B) _
    fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR isAcceptSym q pTime x
  let kP : Fin P.M.nK := ⟨k.val, k.isLt⟩
  change encParsSlot B (P.parsInitCellGadget kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.inSyms.length := by simp [P, vP, hj1]
      rw [parsInitCellGadget_eq_in kP j hj_lt hk' hj1']
      dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
      rw [ite_eq_left (decide_eq_true hk), ite_eq_left (decide_eq_true hj1)]
      symm
      refine (finCascade_eq _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).isLt
        fun c' ↦ ?_).trans ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
      · have hsym : P.inSyms[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ (TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.inSyms.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.inSyms.length + P.Q := by simp [P, vP, hj2]
        rw [parsInitCellGadget_eq_wit kP j hj_lt hk' hj1' hj2']
        dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [ite_eq_left (decide_eq_true hk), ite_eq_right hnd1, ite_eq_left hd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.inSyms.length + P.Q) := by simp [P, vP, hj2]
        rw [parsInitCellGadget_eq_none_ge kP j hj_lt hk' hj1' hj2']
        dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [ite_eq_left (decide_eq_true hk), ite_eq_right hnd1, ite_eq_right hnd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [parsInitCellGadget_eq_none_ne kP j hj_lt hk']
    dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [ite_eq_right hnd]
    exact congrArg (fun w ↦ encodeGadget _ w _)
      (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)

private def parsStepStartIdx (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S +
    ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)

private def parsStepCellWireVal (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (microBCtrl M + 4 * microBSym M)) : ℕ :=
  let P := vP ea M inL inR hinR isAcceptSym q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.val < microBCtrl M then P.ctrlVar t i.val
  else if i.val < microBCtrl M + microBSym M then P.cellVar t k.val (j - 1) (i.val - microBCtrl M)
  else if i.val < microBCtrl M + 2 * microBSym M then
    P.cellVar t k.val j (i.val - (microBCtrl M + microBSym M))
  else if i.val < microBCtrl M + 3 * microBSym M then
    P.cellVar t k.val jRight (i.val - (microBCtrl M + 2 * microBSym M))
  else P.cellVar (t + 1) k.val j (i.val - (microBCtrl M + 3 * microBSym M))

private noncomputable def parsStepCellEncItem (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let B := parsMicroAuxBound M inR isAcceptSym
  let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
  let aux := P.numBaseVars +
    (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.val * P.S + j) * B
  let w := fun i ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      encodeGadget (parsClauses B (parsRelCell M k true true)) w aux
    else encodeGadget (parsClauses B (parsRelCell M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      encodeGadget (parsClauses B (parsRelCell M k false true)) w aux
    else encodeGadget (parsClauses B (parsRelCell M k false false)) w aux

private lemma polyTime_parsStepCellPart :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        (List.range (vP ea M inL inR hinR isAcceptSym q pTime p.1).S).flatMap fun j ↦
          parsStepCellEncItem ea M inL inR hinR isAcceptSym q pTime k p j) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSP : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let eaTJ := encodeProdList eaT unaryUnit
  refine pfinFlatMap _ fun k ↦ ?_
  have hCellBody : ComputableInPolyTime eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        parsStepCellEncItem ea M inL inR hinR isAcceptSym q pTime k q0.1 q0.2) := by
    have hp : ComputableInPolyTime eaTJ eaT Prod.fst := pfst'
    have hj : ComputableInPolyTime eaTJ unaryUnit Prod.snd := psnd'
    have hx' : ComputableInPolyTime eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : ComputableInPolyTime eaTJ unaryUnit (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).rowStride) := hx'.comp hRS
    have hjR : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      ComputableInPolyTime.ite (plt' (padd' hj (pconst' 1)) hS') (padd' hj (pconst' 1)) hj
    have hw (i : Fin (microBCtrl M + 4 * microBSym M)) :
        ComputableInPolyTime eaTJ unaryUnit
          (fun q0 ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) := by
      dsimp only [parsStepCellWireVal]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : ComputableInPolyTime eaTJ unaryUnit tF)
          (hjF : ComputableInPolyTime eaTJ unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaTJ unaryUnit
            (fun q0 ↦
              (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).cellVar (tF q0) k.val (jF q0) b) :=
        (padd' (padd' (pmul' htF hRS') (pconst' (microBCtrl M + microBSym M)))
          (padd' (pmul' (padd' (pmul' (pconst' k.val) hS') hjF) (pconst' (microBSym M)))
            (pconst' b))).of_eq fun _ ↦ by
              rw [TableauParams.cellVar_def]
              dsimp only [vP]
              simp only [verifierTableauParams_M]
              omega
      split_ifs
      · exact (padd' (pmul' ht' hRS') (pconst' i.val)).of_eq fun _ ↦ by
          rw [TableauParams.ctrlVar_def]
      · exact mkCell _ _ ht' (psub' hj (pconst' 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (padd' ht' (pconst' 1)) hj _
    have haux : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).numBaseVars +
            (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) +
              1 + M.nK + k.val * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S + q0.2) * B) :=
      padd' (hx'.comp hN0)
        (pmul' (padd' (padd' (padd' (padd' (hp.comp hSlotT) (pconst' 1)) (pconst' M.nK))
          (pmul' (pconst' k.val) hS')) hj) (pconst' B))
    let encG (z l : Bool) :=
      pencodeParsRel B (parsRelCell M k z l)
        (fun i q0 ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) _ hw haux
    exact (ComputableInPolyTime.ite (peq' hj (pconst' 0))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG true true) (encG true false))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [parsStepCellEncItem, B]
  exact hSP.build_flatMap_bool hCellBody

private lemma polyTime_parsBlock3 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt).zipIdx
        (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x)).flatMap
        (encParsSlot (parsMicroAuxBound M inR isAcceptSym))) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.val < microBCtrl M then P.ctrlVar p.2 i.val
    else if i.val < microBCtrl M + microBSym M then P.headVar p.2 (i.val - microBCtrl M)
    else P.ctrlVar (p.2 + 1) (i.val - (microBCtrl M + microBSym M))
  have hwCtrlStep (i : Fin (2 * microBCtrl M + microBSym M)) :
      ComputableInPolyTime eaT unaryUnit (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.val)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.val - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (pmul' (padd' htT (pconst' 1)) (hxT.comp hRS))
        (pconst' (i.val - (microBCtrl M + microBSym M)))).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
  have hCtrlPart := pencodeParsRel B (parsRelCtrl M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) * B)
    hwCtrlStep (padd' (hxT.comp hN0) (pmul' hSlotT (pconst' B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (microBCtrl M + 2 * microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.val < microBCtrl M then P.ctrlVar p.2 i.val
    else if i.val < microBCtrl M + microBSym M then P.headVar p.2 (i.val - microBCtrl M)
    else P.cellVar p.2 k.val 0 (i.val - (microBCtrl M + microBSym M))
  have hHeadPart : ComputableInPolyTime eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        encodeGadget (parsClauses B (parsRelHead M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
            (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) +
              1 + k.val) * B)) := by
    refine pfinFlatMap _ fun k ↦ pencodeParsRel B (parsRelHead M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (padd' (hxT.comp hN0) (pmul' (padd' (padd' hSlotT (pconst' 1)) (pconst' k.val)) (pconst' B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.val)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.val - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS))
        (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' k.val) (hxT.comp hS)) (pconst' (microBSym M)))
          (pconst' (i.val - (microBCtrl M + microBSym M))))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  have hCellPart := polyTime_parsStepCellPart ea M inL inR hinR isAcceptSym q pTime
  refine (hT.build_flatMap_bool (papp' (papp' hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T,
      ((vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    intro t
    exact TableauParams.length_parsStepGadgets _ t.val t.isLt
  refine flatMap_const_length_zipIdx_range
    (fun t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt) hstep_len
    (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x) (encParsSlot B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t ht =
      [⟨2 * microBCtrl M + microBSym M, parsRelCtrl M,
        (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCtrlStep t ht⟩] ++
      ((List.finRange M.nK).map fun k ↦
        (⟨microBCtrl M + 2 * microBSym M, parsRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (Nat.le_of_lt ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) ++
      ((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, parsRelCell M k (j.val == 0)
            (j.val + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.val j.isLt⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) := by
    rw [TableauParams.parsStepGadgets_def]; rfl
  rw [hsplit, zipIdx_append_flatMap, zipIdx_append_flatMap]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  congr 1
  · congr 1
    · simp only [List.zipIdx_singleton, List.flatMap_singleton, encParsSlot]
      congr 2; funext i
      refine (TableauParams.wiresCtrlStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP]
      simp only [verifierTableauParams_M]
      by_cases h1 : i.val < microBCtrl M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.val < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
    · have hhd := map_finRange_zipIdx_flatMap
        (fun k : Fin M.nK ↦ (⟨microBCtrl M + 2 * microBSym M, parsRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (Nat.le_of_lt ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
        (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + 1)
        (encParsSlot B)
        (fun k ↦ if hk : k < M.nK then
          encodeGadget (parsClauses B (parsRelHead M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, encParsSlot]
          congr 2; funext i
          refine (TableauParams.wiresHeadCheck_val (vP ea M inL inR hinR isAcceptSym q pTime x)
            t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP]
          simp only [verifierTableauParams_M]
          by_cases h1 : i.val < microBCtrl M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.val < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.val) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      have hfin : (List.finRange M.nK).flatMap (fun k ↦
          encodeGadget (parsClauses B (parsRelHead M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k.val) * B)) =
          (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            encodeGadget (parsClauses B (parsRelHead M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
                (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                  1 + q0.1.val) * B) := by
        rw [List.map_id, hz, List.flatMap_map]
      rw [hfin]
      symm
      exact map_finRange_zipIdx_flatMap id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, parsRelCell M k (j.val == 0)
            (j.val + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.val j.isLt⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (fun _ ↦ by rw [List.length_map, List.length_finRange])
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + (1 + M.nK))
      (encParsSlot B)]
    refine List.flatMap_congr fun k _ ↦ ?_
    refine map_finRange_zipIdx_flatMap
      (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
        (⟨microBCtrl M + 4 * microBSym M, parsRelCell M k (j.val == 0)
          (j.val + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.val j.isLt⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
        (1 + M.nK) + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (encParsSlot B) _ fun j hj ↦ ?_
    dsimp only [encParsSlot, parsStepCellEncItem]
    have haux_eq :
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              (1 + M.nK) + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) * B =
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              1 + M.nK + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) *
            parsMicroAuxBound M inR isAcceptSym := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j hj) i).val) =
        fun i ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k ((x, t), j) i := by
      funext i
      refine (TableauParams.wiresCellStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [parsStepCellWireVal, vP]
      simp only [verifierTableauParams_M, verifierTableauParams_S]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (microBCtrl M + 4 * microBSym M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        encodeGadget (parsClauses B (parsRelCell M k z l)) w1 a1 =
        encodeGadget (parsClauses B (parsRelCell M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, ite_eq_left (decide_eq_true hj0), ite_eq_left (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, ite_eq_left (decide_eq_true hj0), ite_eq_right hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, ite_eq_right hnd0, ite_eq_left (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, ite_eq_right hnd0, ite_eq_right hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

/-- Unconditional polynomial-time computability of
`x ↦ (verifierTableauParams ... x).parsTableauInstance` from any finite-alphabet encoding
`ea : α → List αΓ` into `encodeThreeSAT`. -/
theorem computableInPolyTime_parsTableauInstance :
    ComputableInPolyTime ea encodeThreeSAT
      (fun x ↦
        (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).parsTableauInstance) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hLenGs : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).parsTableauGadgets.length) :=
    (padd' (padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS))
      (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))) (pconst' 2)).of_eq
      fun x ↦ (TableauParams.length_parsTableauGadgets
        (vP ea M inL inR hinR isAcceptSym q pTime x)).symm
  have hHeader : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
        (vP ea M inL inR hinR isAcceptSym q pTime x).parsTableauGadgets.length * B)) :=
    (padd' hN0 (pmul' hLenGs (pconst' B))).comp computableInPolyTime_encodeUnaryNat
  have hBlk0 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B (microRelInitCtrl M))
        (fun i ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.val)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + 0 * B)) :=
    pencodeParsRel B (microRelInitCtrl M)
      (fun i x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.val) _
      (fun i ↦ (pconst' i.val).of_eq fun _ ↦ by simp [TableauParams.ctrlVar_def])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := polyTime_parsBlock1 ea M inL inR hinR isAcceptSym q pTime
  have hBlk2 : ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.val hr)
        fun r _ ↦ by have := r.isLt; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap
          (encParsSlot B)) := by
    let eaR := encodeProdList ea unaryUnit
    have hxR : ComputableInPolyTime eaR ea Prod.fst := pfst'
    have hrR : ComputableInPolyTime eaR unaryUnit Prod.snd := psnd'
    let wWB (p : α × ℕ) (i : Fin (microBSym M + microBSym M)) : ℕ :=
      let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
      if i.val < microBSym M then P.cellVar 0 (M.eK tm.k₀).val ((ea p.1).length + p.2) i.val
      else P.cellVar 0 (M.eK tm.k₀).val ((ea p.1).length + (p.2 + 1)) (i.val - microBSym M)
    have hwWB (i : Fin (microBSym M + microBSym M)) :
        ComputableInPolyTime eaR unaryUnit (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : ComputableInPolyTime eaR unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaR unaryUnit
            (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 (M.eK tm.k₀).val
              (jF p) b) :=
        (padd' (pconst' (microBCtrl M + microBSym M))
          (padd' (pmul' (padd' (pmul' (pconst' (M.eK tm.k₀).val) (hxR.comp hS)) hjF)
            (pconst' (microBSym M))) (pconst' b))).of_eq fun _ ↦ by
          rw [TableauParams.cellVar_def]; simp [vP]; omega
      split_ifs
      · exact mkC _ (padd' (hxR.comp hn) hrR) i.val
      · exact mkC _ (padd' (hxR.comp hn) (padd' hrR (pconst' 1))) (i.val - microBSym M)
    have hauxWB : ComputableInPolyTime eaR unaryUnit
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
          (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B) :=
      padd' (hxR.comp hN0)
        (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) (hxR.comp hS))) hrR) (pconst' B))
    refine ((psub' hQ (pconst' 1)).build_flatMap_bool
      (pencodeParsRel B (microRelWitnessBlank M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq
      fun x ↦ ?_
    symm
    refine pmap_finRange_zipIdx_flatMap
      (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.val hr)
      (fun r _ ↦ by have := r.isLt; omega)
      (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encParsSlot B) _
      fun r hr ↦ ?_
    dsimp only [encParsSlot]; rw [TableauParams.witnessBlankGadget_def]; dsimp only
    congr 2; funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wWB]
    by_cases hi : i.val < microBSym M
    · have hi' : i.val < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dite_eq_left hi', ite_eq_left hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, List.length_map]; rfl
    · have hi' : ¬ (i.val < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dite_eq_right hi', ite_eq_right hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, List.length_map]; rfl
  have hBlk3 := polyTime_parsBlock3 ea M inL inR hinR isAcceptSym q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : ComputableInPolyTime ea unaryUnit s4 :=
    padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))
  let wAcc (x : α) (i : Fin (microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    if i.val < microBCtrl M then P.ctrlVar P.T i.val
    else P.cellVar P.T (M.eK tm.k₁).val 0 (i.val - microBCtrl M)
  have hBlk4Acc : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B (microRelAccept M isAcceptSym))
        (wAcc x) ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + s4 x * B)) := by
    refine pencodeParsRel B (microRelAccept M isAcceptSym)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (padd' hN0 (pmul' hs4 (pconst' B)))
    dsimp only [wAcc]
    split_ifs
    · exact (padd' (pmul' hT hRS) (pconst' i.val)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]
    · exact (padd' (padd' (pmul' hT hRS) (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' (M.eK tm.k₁).val) hS) (pconst' (microBSym M)))
          (pconst' (i.val - microBCtrl M)))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  let wHeadEnd (x : α) (i : Fin (microBSym M)) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime x).headVar
      (vP ea M inL inR hinR isAcceptSym q pTime x).T i.val
  have hBlk4Head : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B (parsRelFixSym M none))
        (wHeadEnd x)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + (s4 x + 1) * B)) := by
    refine pencodeParsRel B (parsRelFixSym M none)
      (fun i x ↦ wHeadEnd x i) _ (fun i ↦ ?_)
      (padd' hN0 (pmul' (padd' hs4 (pconst' 1)) (pconst' B)))
    exact (padd' (padd' (pmul' hT hRS) (pconst' (microBCtrl M))) (pconst' i.val)).of_eq fun _ ↦ by
      dsimp only [wHeadEnd]
      rw [TableauParams.headVar_def]
      rfl
  have hAll := papp' hHeader
    (papp' (papp' (papp' (papp' hBlk0 hBlk1) hBlk2) hBlk3) (papp' hBlk4Acc hBlk4Head))
  refine hAll.of_encode_eq fun x ↦ ?_
  change encodeThreeSAT
    (vP ea M inL inR hinR isAcceptSym q pTime x).parsTableauInstance = _
  rw [TableauParams.parsTableauInstance_def, encode_parsInstGadgetList]
  congr 1
  have hslot_fn : (fun p : GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars × ℕ ↦
      encodeGadget (parsCompiledClauses
        (parsMicroAuxBound (vP ea M inL inR hinR isAcceptSym q pTime x).M
          (vP ea M inL inR hinR isAcceptSym q pTime x).inR
          (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym) p.1.2.1)
        (fun i ↦ (p.1.2.2 i).val)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          p.2 * parsMicroAuxBound (vP ea M inL inR hinR isAcceptSym q pTime x).M
            (vP ea M inL inR hinR isAcceptSym q pTime x).inR
            (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym)) =
      encParsSlot B := by
    funext p; dsimp only [encParsSlot]; rw [parsClauses_eq]; rfl
  rw [hslot_fn, TableauParams.parsTableauGadgets_def, zipIdx_append_flatMap, zipIdx_append_flatMap,
    zipIdx_append_flatMap, zipIdx_append_flatMap]
  have hcell_len : ((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).M.nK).flatMap
      fun k ↦ (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt).length =
      M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    rw [length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]; rfl
  have hstep_len : ((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt).length =
      (vP ea M inL inR hinR isAcceptSym q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) := by
    refine (length_flatMap_const _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [List.length_finRange])
    exact TableauParams.length_parsStepGadgets _ t.val t.isLt
  simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
    List.length_finRange, hstep_len, Nat.zero_add]
  congr 1
  · congr 1
    · congr 1
      simp only [List.zipIdx_singleton, List.flatMap_singleton, encParsSlot]
      congr 2
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, encParsSlot]
    congr 1
    congr 2
    funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wAcc]
    by_cases hi : i.val < microBCtrl M
    · have hi' : i.val < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dite_eq_left hi', ite_eq_left hi]
      exact TableauParams.wiresCtrl_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl ⟨i.val, hi'⟩
    · have hi' : ¬ (i.val < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dite_eq_right hi', ite_eq_right hi]
      exact TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl _ 0 _ _

end ParsTableauPolyTime

/-! ### Section 3: Parsimonious `#P`-to-3-SAT Reduction -/

/-- **Parsimonious Cook–Levin Theorem**: every counting function `f : α → ℕ` in `InSharpP ea` over
a finite alphabet `αΓ` admits a polynomial-time computable reduction `red : α → ThreeSATInstance`
preserving the exact cardinality of satisfying assignments for every `x : α`. -/
theorem polyTimeParsimonious_of_inSharpP_threeSAT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {f : α → ℕ} (hf : InSharpP ea f) :
    ∃ red : α → ThreeSATInstance,
      ComputableInPolyTime ea encodeThreeSAT red ∧
        ∀ x, f x = Nat.card {τ : Fin (red x).numVars → Bool //
          ∀ c ∈ (red x).clauses, c.Satisfies τ} := by
  rcases inSharpP_iff_natCard.mp hf with ⟨q, V, hVP, hcnt⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let M : MicroCompiled MV.tm := compileFinTM2 MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.inSym (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let red : α → ThreeSATInstance := fun x ↦
    (verifierTableauParams ea M inL inR hinR isAcceptSym q MV.time x).parsTableauInstance
  refine ⟨red, computableInPolyTime_parsTableauInstance ea M inL inR hinR isAcceptSym q MV.time,
    fun x ↦ ?_⟩
  have hrun : ∀ (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.pcMain, M.vInit,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (isAcceptSym sym = true ↔ V (x, w) = true) := by
    intro w hw initCfg res
    have hlen_le :
        (encodeProdList ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.monotone_eval_nat hlen_le)
    have hmap : ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym =
        (ea x).map inL ++ w.map inR := by
      rw [encodeProdList_apply, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym else [])
    let res0 :=
      (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [isAcceptSym]; rw [hs]; simp [Equiv.apply_symm_apply]
  rw [hcnt x, TableauParams.natCard_parsTableauInstance]
  refine Nat.card_congr
    { toFun := fun ⟨w, hw, hV⟩ ↦
        ⟨w, hw, by
          obtain ⟨hpc, sym, hhd, hacc⟩ := hrun w hw
          exact ⟨hpc, sym, hhd, hacc.mpr hV⟩⟩
      invFun := fun ⟨w, hw, h⟩ ↦
        ⟨w, hw, by
          obtain ⟨_, sym, hhd, hacc⟩ := h
          obtain ⟨_, sym', hhd', hacc'⟩ := hrun w hw
          have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
          exact hacc'.mp (hsym ▸ hacc)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

end Computability


namespace TemporalFiber.CookTableau
open Computability ComplexityClasses

theorem parsimoniousThree {F : Code → ℕ} (h : InSharpP id F) :
    ∃ red : Code → ThreeSATInstance, ComputableInPolyTime id encodeThreeSAT red ∧
      ∀ x, F x = Nat.card (RawSol (encodeThreeSAT (red x))) := by
  obtain ⟨red, hp, hc⟩ := polyTimeParsimonious_of_inSharpP_threeSAT h
  exact ⟨red, hp, fun x => (hc x).trans (rawSol_card (red x)).symm⟩

end TemporalFiber.CookTableau
/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
