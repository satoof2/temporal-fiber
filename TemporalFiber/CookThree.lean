/-
Adapted from Google DeepMind Formal Papers, Apache-2.0 (license below).
https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Computability/Complexity/ThreeSAT.lean
Original reference: Garrison, Heule and Subercaseaux, PackIt! Gamified Rectangle
Packing, arXiv:2403.12195 (CC BY 4.0).
Changes: extract the carrier, satisfaction and encoder in TemporalFiber.CookThree.
Use local unary codes, new decoding, length and injectivity proofs and total
solution family instead of the source's machine and language dependencies.
-/
module
public import TemporalFiber.ComplexityClasses
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace TemporalFiber.CookThree
open ComplexityClasses

abbrev ThreeSATLiteral (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive 3-SAT clause consisting of three literals over `Fin n`. -/
abbrev ThreeSATClause (n : ℕ) : Type := ThreeSATLiteral n × ThreeSATLiteral n × ThreeSATLiteral n

namespace ThreeSATClause
/-- Satisfaction of a 3-SAT clause `c` under truth assignment `τ : Fin n → Bool`. -/
def Satisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

lemma satisfies_def {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) :
    c.Satisfies τ = (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2) := rfl

@[simp, grind =] lemma satisfies_iff {n : ℕ} {c : ThreeSATClause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

/-- Decidability of `ThreeSATClause.Satisfies`. -/
instance instDecidableSatisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))
end ThreeSATClause

/-- A canonical instance of 3-SAT: a variable count `numVars` and a list of 3-literal clauses. -/
structure ThreeSATInstance where
  /-- The number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- The list of 3-literal clauses over `Fin numVars`. -/
  clauses : List (ThreeSATClause numVars)
  deriving DecidableEq

def encodeUnaryNat (k : ℕ) : Code := List.replicate k true ++ [false]

def encodeThreeSAT (Φ : ThreeSATInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
    encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
    encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)

variable {n : ℕ}

def clauseCode (c : ThreeSATClause n) : Code :=
  encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
  encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
  encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)

theorem encodeThreeSAT_def (I : ThreeSATInstance) :
    encodeThreeSAT I = encodeUnaryNat I.numVars ++ I.clauses.flatMap clauseCode := rfl

theorem le_length_encodeThreeSAT (I : ThreeSATInstance) :
    I.numVars ≤ (encodeThreeSAT I).length := by
  rw [encodeThreeSAT_def, List.length_append]
  simp [encodeUnaryNat]
  omega

theorem clause_length (cs : List (ThreeSATClause n)) :
    6 * cs.length ≤ (cs.flatMap clauseCode).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.mul_add]
    have h : 6 ≤ (clauseCode c).length := by
      simp only [clauseCode, encodeUnaryNat, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
      omega
    omega

theorem one_add_six_mul_clauses_le_length_encodeThreeSAT (I : ThreeSATInstance) :
    1 + 6 * I.clauses.length ≤ (encodeThreeSAT I).length := by
  rw [encodeThreeSAT_def, List.length_append]
  exact Nat.add_le_add (by simp [encodeUnaryNat]) (clause_length _)

/-- A run of ones must end in a zero, including at the end of the input. -/
def tokens : Code → Option (List ℕ)
  | [] => some []
  | false :: xs => (tokens xs).map (0 :: ·)
  | true :: xs => match tokens xs with
    | some (k :: ks) => some ((k+1) :: ks)
    | _ => none

theorem tokens_unary (k : ℕ) (xs : Code) :
    tokens (encodeUnaryNat k ++ xs) = (tokens xs).map (k :: ·) := by
  induction k with
  | zero => simp [encodeUnaryNat, tokens]
  | succ k ih =>
    rw [show encodeUnaryNat (k+1) = true :: encodeUnaryNat k by
          simp [encodeUnaryNat, List.replicate_succ], List.cons_append, tokens, ih]
    cases tokens xs <;> rfl

def readClauses (n : ℕ) : List ℕ → Option (List (ThreeSATClause n))
  | [] => some []
  | i :: p :: j :: q :: k :: r :: rest =>
    if h : i < n ∧ j < n ∧ k < n ∧ p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 then
      let c : ThreeSATClause n :=
        ((⟨i,h.1⟩,p == 1), (⟨j,h.2.1⟩,q == 1), (⟨k,h.2.2.1⟩,r == 1))
      (readClauses n rest).map (c :: ·)
    else none
  | _ => none

def parse (x : Code) : Option ThreeSATInstance := do
  let some (n :: rest) := tokens x | none
  let cs ← readClauses n rest
  return ⟨n,cs⟩

theorem clauses_roundtrip (cs : List (ThreeSATClause n)) :
    ∃ ks, tokens (cs.flatMap clauseCode) = some ks ∧ readClauses n ks = some cs := by
  induction cs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨ks,ht,hr⟩ := ih
    refine ⟨c.1.1.val :: cond c.1.2 1 0 :: c.2.1.1.val :: cond c.2.1.2 1 0 ::
      c.2.2.1.val :: cond c.2.2.2 1 0 :: ks, ?_, ?_⟩
    · simp only [List.flatMap_cons, clauseCode, List.append_assoc, tokens_unary, ht,
        Option.map_some]
    · have pol (b : Bool) : (cond b 1 0 : ℕ) ≤ 1 := by cases b <;> decide
      have inv (b : Bool) : ((cond b 1 0 : ℕ) == 1) = b := by cases b <;> rfl
      rw [readClauses, dite_eq_left ⟨c.1.1.isLt, c.2.1.1.isLt, c.2.2.1.isLt,
        pol _, pol _, pol _⟩, hr]
      simp only [Option.map_some, inv]

theorem parse_encode (I : ThreeSATInstance) : parse (encodeThreeSAT I) = some I := by
  obtain ⟨ks,ht,hr⟩ := clauses_roundtrip I.clauses
  simp [parse, encodeThreeSAT_def, tokens_unary, ht, hr]

/-- Accept only canonical words, so successful decoding also gives a right inverse. -/
def decode (x : Code) : Option ThreeSATInstance := do
  let I ← parse x
  if encodeThreeSAT I = x then some I else none

@[simp] theorem decode_encode (I : ThreeSATInstance) :
    decode (encodeThreeSAT I) = some I := by simp [decode, parse_encode]

theorem decode_eq_some {I : ThreeSATInstance} {x : Code} :
    decode x = some I ↔ encodeThreeSAT I = x := by
  constructor
  · unfold decode
    cases h : parse x with
    | none => simp
    | some J =>
      by_cases e : encodeThreeSAT J = x
      · simp [e]
        rintro rfl
        exact e
      · simp [e]
  · rintro rfl
    exact decode_encode _

theorem encodeThreeSAT_injective : Function.Injective encodeThreeSAT := by
  intro I J h
  exact Option.some.inj (by rw [← decode_encode I, h, decode_encode])

abbrev Solutions (I : ThreeSATInstance) :=
  {τ : Fin I.numVars → Bool // ∀ c ∈ I.clauses, c.Satisfies τ}

def solutionFamily : Option ThreeSATInstance → Type
  | none => Empty
  | some I => Solutions I

def RawSol (x : Code) := solutionFamily (decode x)

instance (x : Code) : Finite (RawSol x) := by
  unfold RawSol
  cases decode x <;> simp only [solutionFamily] <;> infer_instance

def rawSolEquiv (I : ThreeSATInstance) : RawSol (encodeThreeSAT I) ≃ Solutions I :=
  Equiv.cast (congrArg solutionFamily (decode_encode I))

theorem rawSol_card (I : ThreeSATInstance) :
    Nat.card (RawSol (encodeThreeSAT I)) = Nat.card (Solutions I) :=
  Nat.card_congr (rawSolEquiv I)

theorem invalid_empty (x : Code) (h : ∀ I, encodeThreeSAT I ≠ x) : IsEmpty (RawSol x) := by
  unfold RawSol
  cases e : decode x with
  | none => exact inferInstanceAs (IsEmpty Empty)
  | some I => exact (h I (decode_eq_some.mp e)).elim

theorem empty_clauses (n : ℕ) :
    Nat.card (RawSol (encodeThreeSAT ⟨n,[]⟩)) = 2^n := by
  rw [rawSol_card]
  simp [Solutions, Nat.card_eq_fintype_card]

end TemporalFiber.CookThree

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
