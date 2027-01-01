module
public import TemporalFiber.CookReduction
public import TemporalFiber.TriangleStageCost
public import TemporalFiber.PanelProgram
public import TemporalFiber.Frequencies

@[expose] public section
noncomputable section
namespace TemporalFiber.StandardHardness
open ComplexityClasses StrongMatching StandardClasses Hardness PositiveSAT

def spec : Spec ThreeSol := (TriangleStage.route first).result

def cost : Cost standard spec threeWitness NumericProgram.inst NumericProgram.witness :=
  TriangleStageCost.routeCost firstCost NumericProgram.numeric_cost

def build : Build standard PanelCodec.parse spec := PanelProgram.panel_build cost

def three_to_panel : Reduction standard (number ThreeSol) (PanelVerifier.count PanelCodec.parse) :=
  Hardness.reduce build

theorem preserves (x : Code) : Nat.card (ThreeSol x) =
    PanelVerifier.count PanelCodec.parse (three_to_panel.f x) :=
  three_to_panel.preserves x

theorem output_eq (x : Code) :
    three_to_panel.f x = PanelCodec.encode (Fiber.output spec x) := by
  change PanelProgram.panelCode (cost.build.run x) = _
  rw [cost.builds]
  exact PanelProgram.panel_inst _ (spec.ready x)

theorem restricted (x : Code) : PanelVerifier.Restricted (Fiber.output spec x) :=
  Fiber.restricted spec x

theorem known_program : ∃ p : Program standard, ∀ x a,
    p.run (threeWitness x a) =
      PanelCodec.observation (Fiber.output spec x) (Fiber.forward spec x a).val :=
  PanelProgram.known_program cost

theorem alternative_iff (x : Code) (s : ThreeSol x) :
    (∃ P, realizes P (Fiber.output spec x) ∧ P ≠ (Fiber.forward spec x s).val) ↔
      ∃ t : ThreeSol x, t ≠ s := Fiber.different spec x s

theorem complete :
    NPComplete standard (support (PanelVerifier.count PanelCodec.parse)) ∧
    ParsimoniousComplete standard (PanelVerifier.count PanelCodec.parse) := by
  obtain ⟨t,h⟩ := PanelCodec.verify_program
  exact theorem_six build CookReduction.cookLevin t (.const 1) h

theorem count_complete :
    ParsimoniousComplete standard (PanelVerifier.count PanelCodec.parse) := complete.2

theorem feasible_complete :
    NPComplete standard (support (PanelVerifier.count PanelCodec.parse)) := complete.1

open Matching Finset
variable {n T : ℕ}

def starts (L : Blocks.Layout T (n+n)) (w : Word (n+n)) :=
  univ.filter fun t => w (L.block t) = true ∧ ∀ u, u < t → L.block u ≠ L.block t

theorem starts_card (L : Blocks.Layout T (n+n)) (w : Word (n+n)) :
    (starts L w).card = (Data.supp w).card := by
  apply card_bij (fun t _ => L.block t)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.1⟩
  · intro t ht u hu e
    rcases lt_trichotomy t u with h|h|h
    · exact ((mem_filter.mp hu).2.2 t h e).elim
    · exact h
    · exact ((mem_filter.mp ht).2.2 u h e.symm).elim
  · intro j hj
    let s := univ.filter fun t => L.block t = j
    obtain ⟨t,ht⟩ := L.onto j
    have hs : s.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    have he := (mem_filter.mp (s.min'_mem hs)).2
    refine ⟨s.min' hs,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,he⟩
    · rw [he]
      exact (mem_filter.mp hj).2
    · intro u hu e
      exact (not_le.mpr hu) (s.min'_le u (mem_filter.mpr ⟨mem_univ _,e.trans he⟩))

/-- A change of block advances by one. Adjacent active blocks would
merge two runs, so the separation hypothesis is essential. -/
theorem runs_expand (L : Blocks.Layout T (n+n)) (w : Word (n+n))
    (sep : ∀ j : Boundary (n+n), (w (left j) && w (right j)) = false) :
    Frequency.runs (fun t => w (L.block t)) = (Data.supp w).card := by
  rw [← starts_card L w,starts,Finset.card_filter]
  cases T with
  | zero => simp [Frequency.runs]
  | succ T =>
    rw [Frequency.runs,Fin.sum_univ_succ]
    congr 1
    · simp
      cases w (L.block 0) <;> rfl
    · apply sum_congr rfl
      intro t _
      have h : (∀ u, u < t.succ → L.block u ≠ L.block t.succ) ↔
          L.block t.castSucc ≠ L.block t.succ := by
        refine ⟨fun h => h _ (Fin.castSucc_lt_succ),fun h u hu e => h ?_⟩
        exact le_antisymm (L.mono (Fin.castSucc_lt_succ).le)
          (e ▸ L.mono (show u ≤ t.castSucc by simpa only [Fin.lt_def,Fin.val_succ,Fin.le_def,Fin.val_castSucc,Nat.lt_succ_iff] using hu) : L.block t.succ ≤ L.block t.castSucc)
      simp only [h]
      by_cases eq : L.block t.castSucc = L.block t.succ
      · simp [eq]
      · have he : (L.block t.castSucc).val + 1 = (L.block t.succ).val :=
          Data.consecutive L t eq
        let j : Boundary (n+n) := ⟨(L.block t.castSucc).val,by omega⟩
        have hd := sep j
        rw [show left j = L.block t.castSucc from Fin.ext rfl,
          show right j = L.block t.succ from Fin.ext he] at hd
        cases ha : w (L.block t.castSucc) <;> cases hb : w (L.block t.succ) <;>
          simp [ha,hb,eq] at hd ⊢

theorem panel_runs (d : Matching.Data n) (P : {P // realizes P d.output}) (i : Fin n) :
    Frequency.runs (P.val i) = 2 := by
  obtain ⟨s,rfl⟩ := d.panelEquiv.surjective P
  change Frequency.runs (fun t => d.encode s i (d.blocks.block t)) = 2
  rw [runs_expand d.blocks (d.encode s i) (fun j => d.encode_cross s j i),d.encode_supp]
  simp [Data.distinct]

theorem two_runs (x : Code) (P : {P // realizes P (Fiber.output spec x)})
    (i : Fin (spec.out x).n) : Frequency.runs (P.val i) = 2 :=
  panel_runs (MatchingTransport.data (spec.out x) (spec.ready x)) P i


/-- The same reduction witnesses hardness and the two-run restriction on
every input, including inputs whose count is zero. -/
theorem restricted_reduction (F : Code → ℕ) (hf : SharpP standard F) :
    ∃ r : Reduction standard F (PanelVerifier.count PanelCodec.parse),
      ∀ x, ∃ n T, ∃ M : Margins n T, r.f x = PanelCodec.encode M ∧
        PanelVerifier.Restricted M ∧
        ∀ P, realizes P M → ∀ i, Frequency.runs (P i) = 2 := by
  obtain ⟨s⟩ := CookReduction.cookLevin F hf
  refine ⟨s.trans three_to_panel, fun x => ?_⟩
  exact ⟨_,_,Fiber.output spec (s.f x),output_eq (s.f x),restricted (s.f x),
    fun P h i => two_runs (s.f x) ⟨P,h⟩ i⟩

end TemporalFiber.StandardHardness
