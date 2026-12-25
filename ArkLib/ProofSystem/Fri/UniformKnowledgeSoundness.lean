/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.ExtractionReads

/-!
# Knowledge soundness of FRI with a fixed extractor program

`fri_nonAdaptiveKnowledgeSoundnessWithUniformResources` retains the extractor and the error of
`fri_nonAdaptiveKnowledgeSoundnessWithResources_le`. At fixed public parameters one program
now handles every input word and every oracle transcript. It checks the coefficient cap and,
if the guard passes, copies the challenges, final coefficients and committed words before
running the arithmetic extractor on the copies.

The program makes fewer than twice as many word reads as there are points in the initial
domain (`Extraction.wordReads_lt`). Its other input operations are one guard read, at most
`k + 1` challenge reads and at most `d` coefficient reads. Its arithmetic budget is unchanged.

The counts exclude extracting the fold history inside the handler, computing domain and
fiber points, searching the local tables and all other computation between operations.
They bound requests to the declared interfaces. They give no bound on running time.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp PFunctor FreeM
open scoped ENNReal

variable {F : Type} [Field F] [DecidableEq F]
variable {n k l : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)
  (WitOut : OracleTranscript (friProtocolSpec F n k l) → Type)

namespace Extraction

/-- Place the arithmetic counts in their own coordinates. -/
def arithmeticCounts : ArithmeticCost →+ Cost where
  toFun c := Sum.elim 0 c
  map_zero' := by ext (i | i) <;> rfl
  map_add' _ _ := by ext (i | i) <;> rfl

private theorem arithmeticCounts_mono : Monotone arithmeticCounts := by
  intro a b hab i
  cases i with
  | inl => exact le_rfl
  | inr i => exact hab i

/-- Interpolate on the retained words, returning zero when the coefficient guard failed. -/
def compute : MeasuredProgram (Option (ExtractorInput F k d)) (Option (CPolynomial F)) Cost :=
  ((extractBudgetedProgram ω s hs d d).program.optionMap.map fun r => some (r.getD 0)).mapCost
    arithmeticCounts

theorem run_compute (x : Option (ExtractorInput F k d)) :
    (compute ω s hs d).run x =
      some ((x.map fun y => extractPolynomial ω s hs d y.1.1 y.1.2.1 y.1.2.2).getD 0) := by
  let B := extractBudgetedProgram ω s hs d d
  change (B.program.optionMap.map fun r => some (r.getD 0)).run x = _
  rw [MeasuredProgram.run_map, MeasuredProgram.run_optionMap]
  cases x with
  | none => rfl
  | some y => exact congrArg some (B.realizes y).symm

theorem costAtMost_compute :
    (compute ω s hs d).CostAtMost (arithmeticCounts (extractCostBound n s d d)) := by
  let B := extractBudgetedProgram ω s hs d d
  let M := B.program.optionMap.map fun r => some (r.getD 0)
  have h : M.CostAtMost B.budget := (B.costAtMost.optionMap zero_le).map _
  intro v path
  exact (Path.charge_map_addMonoidHom (c := M.cost) arithmeticCounts (M.program v) path).trans_le
    (arithmeticCounts_mono (h v path))

/-- The read interface extended with the arithmetic operations of the local computation. -/
def interface : Extractor.Access
    (Extractor.OracleInput (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) WitOut) Kind :=
  (access ω s d WitOut).withLocal (compute ω s hs d)

/-- A single program at fixed FRI parameters. Its only input information comes from reads. -/
def program : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F)) :=
  (access ω s d WitOut).postprocess (compute ω s hs d) (readInput ω s d)

variable (n) in
/-- Budget for all input and arithmetic operations of the fixed program. -/
def budget : Cost :=
  readBudget n s d + arithmeticCounts (extractCostBound n s d d)

/-- The fixed program returns the same guarded extraction as the existing state function. -/
theorem run_program (x : Extractor.OracleInput (friProtocolSpec F n k l)
    ((Fin 0 → F) × (historySlot F 0).bundle.Data) WitOut) :
    (interface ω s hs d WitOut).run (program ω s hs d WitOut) x =
      some (guardedExtract ω s hs d (extractionHistory s x.stmt x.tr)) := by
  unfold program interface
  erw [Extractor.Access.run_postprocess, run_compute, extract_readInput]

theorem costAtMost_program :
    (interface ω s hs d WitOut).CostAtMost (program ω s hs d WitOut) (budget n s d) :=
  (access ω s d WitOut).costAtMost_postprocess _ (costAtMost_readInput ω s d WitOut)
    (costAtMost_compute ω s hs d)

end Extraction

/-- The guarded FRI extractor computes the run of the same fixed program for every statement,
transcript and output witness. -/
theorem friStraightLineExtractor_uniformlyRealizedBy (θ δ : ℝ) :
    (friStraightLineExtractor ω s hs d l θ δ (WitOut := WitOut)).UniformlyRealizedBy
      (Extraction.interface ω s hs d WitOut) (Extraction.program ω s hs d WitOut) := by
  intro stmt tr out
  rw [friStraightLineExtractor_run, Extraction.run_program]

/-- Non-adaptive FRI knowledge soundness with a fixed program and a budget for its input reads
and arithmetic. The query sampler, output decoder, named extractor and error are those of
`fri_nonAdaptiveKnowledgeSoundnessWithResources_le`. -/
theorem fri_nonAdaptiveKnowledgeSoundnessWithUniformResources [SampleableType F]
    (l : ℕ) (θ δ : ℝ)
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithUniformResources
      (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
      (Extraction.interface ω s hs d WitOut) (Extraction.program ω s hs d WitOut)
      (Extraction.budget n s d) :=
  ⟨(fri_nonAdaptiveKnowledgeSoundnessWithResources_le ω s hs d l θ δ outputRelation D).1,
    friStraightLineExtractor_uniformlyRealizedBy ω s hs d WitOut θ δ,
    Extraction.costAtMost_program ω s hs d WitOut⟩

end Fri
