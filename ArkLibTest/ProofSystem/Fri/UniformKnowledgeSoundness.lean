/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import ArkLib.ProofSystem.Fri.UniformKnowledgeSoundness

/-!
# What zero budget means for FRI

The statement-indexed contract admits a program with no instructions that returns the very
same FRI extractor result. In the uniform contract even one fold rules this out. Fix the
transcript, including the final polynomial `1`. On the constant input words `0` and `1`
the result changes. A program in FRI's read model therefore needs a word read, regardless
of its budget for other operations.

Parts of this file were produced with Codex.
-/

namespace Fri.UniformTest

open Interactive Interaction Domain CompPoly OracleComp PFunctor FreeM
open scoped ENNReal

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

private theorem guarded_zero (α : Fin (k + 1) → F) :
    guardedExtract ω s hs d ((α, 1), fun _ _ => 0) = 0 := by
  unfold guardedExtract
  split
  · apply CPolynomial.toPoly_injective
    rw [extractPolynomial_eq_interpolate, CPolynomial.CLagrange.cinterpolate_eq_interpolate,
      CPolynomial.toPoly_zero]
    exact map_zero _
  · rfl

private theorem guarded_one (α : Fin (k + 1) → F) :
    guardedExtract ω s hs d ((α, 1), fun _ _ => 1) = 1 := by
  have check (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
      foldConsistent ω s hs (fun _ _ => 1) α 1 z i = true := by
    rw [foldConsistent, RoundConsistency.roundConsistencyCheck_eq_true_iff]
    have hne : (Finset.univ : Finset (Fin (2 ^ (s i : ℕ)))).Nonempty :=
      ⟨⟨0, Nat.two_pow_pos _⟩, Finset.mem_univ _⟩
    have h := Lagrange.interpolate_one (fiberPoint_injective ω s hs z i).injOn hne
    simp only [Pi.one_def] at h
    rw [h, Polynomial.eval_one]
    simp [CPolynomial.eval_toPoly]
  have hsize : (1 : CPolynomial F).val.size ≤ (d : ℕ) :=
    CPolynomial.size_le_of_natDegree_lt _ (by rw [CPolynomial.natDegree_one]; exact d.pos)
  rw [guardedExtract, ite_eq_left hsize]
  apply CPolynomial.toPoly_injective
  rw [extractPolynomial_eq_interpolate, CPolynomial.CLagrange.cinterpolate_eq_interpolate,
    CPolynomial.toPoly_one]
  let zs := selectedPositions ω s hs d (fun _ _ => 1) α 1
  have hzs : zs = (List.finRange (2 ^ n)).take (2 ^ (∑ j, (s j : ℕ)) * d.val) := by
    unfold zs selectedPositions
    rw [takeFilterFin_eq, List.filter_eq_self.mpr]
    exact fun z _ => List.all_eq_true.mpr fun i _ => check z i
  have nd : zs.Nodup := by rw [hzs]; exact (List.nodup_finRange _).take
  have pos : 0 < zs.length := by
    rw [hzs, List.length_take, List.length_finRange]
    exact lt_min (mul_pos (Nat.two_pow_pos _) d.pos) (Nat.two_pow_pos _)
  exact Lagrange.interpolate_one
    (fun i _ j _ h => Fin.ext (nd.getElem_inj_iff.mp (CosetFftDomainClass.injective ω h)))
    ⟨⟨0, pos⟩, Finset.mem_univ _⟩

/-! ## The original contract -/

/-- Select a constant program from the statement and transcript. Retain the arithmetic
operation set and prices, but ask for no operation. -/
private def freeProgram (l : ℕ)
    {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} :
    Extractor.StraightLineProgram oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) WitOut ArithmeticCost :=
  fun stmt tr =>
    { View := Unit
      view := fun _ => ()
      Op := ArithmeticOp F
      spec := fun _ => ArithmeticSpec F
      program := fun _ => pure (some (guardedExtract ω s hs d (extractionHistory s stmt tr)))
      answer := fun _ op => arithmeticAnswer op
      cost := arithmeticCost }

-- Keep the named extractor, knowledge error and decoder fixed. The old contract holds at zero
-- cost because it puts the computation of the answer in the choice of program.
example [SampleableType F] (l : ℕ) (θ δ : ℝ)
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (Choreo.oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨Choreo.uniformDraw (friProtocolSpec F n k l)⟩)
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
      (freeProgram ω s hs d l) (fun _ _ => 0) :=
  ⟨(fri_nonAdaptiveKnowledgeSoundnessWithResources_le ω s hs d l θ δ outputRelation D).1,
    fun stmt tr out => friStraightLineExtractor_run ω s hs d θ δ stmt tr out,
    fun _ _ _ _ => le_rfl⟩

/-! ## A fixed program -/

section
variable (s : Fin 1 → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (l : ℕ) (θ δ : ℝ)

private def input (a : F) :
    Extractor.OracleInput (friProtocolSpec F n 0 l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ => Unit) :=
  ⟨(Fin.elim0, fun _ _ => a),
    ⟨(0 : F), ⟨(1 : CPolynomial F), ⟨fun _ => 0, ⟨⟩⟩⟩⟩, ()⟩

-- The two words differ in the statement only. Realization is required even on the inconsistent
-- all-zero input with final polynomial 1.
private theorem outputs_ne {J : Type}
    (A : Extractor.Access
      (Extractor.OracleInput (friProtocolSpec F n 0 l)
        ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ => Unit)) J)
    (code : FreeM A.ops (Option (CPolynomial F)))
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy A code) :
    A.run code (input (n := n) l 0) ≠ A.run code (input (n := n) l 1) := by
  let t := input (F := F) (n := n) l
  have eq (a : F) := h (t a).stmt (t a).tr ()
  have hz := eq 0
  have ho := eq 1
  rw [friStraightLineExtractor_run, OracleComp.pure_inj] at hz ho
  have hz' : some (0 : CPolynomial F) = A.run code (t 0) :=
    (congrArg some (guarded_zero ω s hs d (Fin.snoc Fin.elim0 0))).symm.trans hz
  have ho' : some (1 : CPolynomial F) = A.run code (t 1) :=
    (congrArg some (guarded_one ω s hs d (Fin.snoc Fin.elim0 0))).symm.trans ho
  exact fun he => zero_ne_one (Option.some.inj (hz'.trans (he.trans ho'.symm)))

-- Every fixed program for this extractor needs a charged read, for every lawful access model.
example {J : Type}
    (A : Extractor.Access
      (Extractor.OracleInput (friProtocolSpec F n 0 l)
        ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ => Unit)) J)
    (code : FreeM A.ops (Option (CPolynomial F)))
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy A code) :
    ¬ A.CostAtMost code 0 := fun hzero =>
  outputs_ne ω d s hs l θ δ A code h (A.run_eq_of_zero hzero _ _)

-- The other coordinates cannot compensate for omitting word reads. In particular this
-- remains true when arithmetic operations have an unrestricted budget.
example
    (code : FreeM (Extraction.interface ω s hs d (l := l) (fun _ => Unit)).ops
      (Option (CPolynomial F)))
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (Extraction.interface ω s hs d (fun _ => Unit)) code)
    (B : Extraction.Cost) (hw : B (.inl .word) = 0) :
    ¬ (Extraction.interface ω s hs d (l := l) (fun _ => Unit)).CostAtMost code B := by
  intro hb
  refine outputs_ne ω d s hs l θ δ _ code h (Extractor.Access.run_eq_of_agree _ hb _ _ ?_)
  intro op price
  cases op with
  | inr p => rfl
  | inl r =>
    cases r with
    | word i j =>
      have hm := price (.inl .word)
      rw [hw] at hm
      exact False.elim (Nat.not_succ_le_zero 0 hm)
    | _ => rfl

end
end Fri.UniformTest
