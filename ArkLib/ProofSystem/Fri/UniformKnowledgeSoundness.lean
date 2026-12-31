/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.UniformKnowledgeSoundness
public import ArkLib.ProofSystem.Fri.ExtractionHistory
public import ArkLib.ProofSystem.Fri.ExtractionReads
public import PolyFun.PFunctor.Free.Cost.Count

/-!
# Knowledge soundness of FRI with a fixed extractor program

`fri_nonAdaptiveKnowledgeSoundnessWithUniformResources` retains the extractor and the error of
`fri_nonAdaptiveKnowledgeSoundnessWithResources_le`. At fixed public parameters one program
handles every input word and every oracle transcript. It checks the coefficient cap and,
if the guard passes, copies the challenges, final coefficients and committed words before
running the arithmetic extractor on the copies.

The program makes fewer than twice as many word reads as there are points in the initial
domain (`Extraction.wordReads_lt`). Its other input operations are one guard read, at most
`k + 1` challenge reads and at most `d` coefficient reads. Its arithmetic budget is unchanged.
`Extraction.length_program_le` adds these read counts to the nine arithmetic counts to bound
the number of calls on every path. `Extraction.runWithCost_program` identifies every charge
recorded by VCVio's writer. The arithmetic counts agree with those on the original words.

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
  (DecodedWit : Type)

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
      some ((x.map fun y => extractPolynomial ω s hs d y.val.1 y.val.2.1 y.val.2.2).getD 0) := by
  let B := extractBudgetedProgram ω s hs d d
  change (B.program.optionMap.map fun r => some (r.getD 0)).run x = _
  rw [MeasuredProgram.run_map, MeasuredProgram.run_optionMap]
  cases x with
  | none => rfl
  | some y => exact congrArg some (B.realizes y).symm

private theorem charge_compute (x : Option (ExtractorInput F k d)) :
    let M := compute ω s hs d
    let v := M.view x
    Path.charge M.cost (M.program v) (Path.ofHandler (M.answer v) (M.program v)) =
      arithmeticCounts ((x.map fun y =>
        (profileArithmetic (extractProgram ω s hs d y.val.1 y.val.2.1 y.val.2.2)).2).getD 0) := by
  intro M v
  let B := extractBudgetedProgram ω s hs d d
  let N := B.program.optionMap.map fun r => some (r.getD 0)
  refine (Path.charge_map_addMonoidHom (c := N.cost) arithmeticCounts (N.program v)
    (Path.ofHandler (N.answer v) (N.program v))).trans ?_
  apply congrArg arithmeticCounts
  cases x with
  | none => rfl
  | some y =>
    let p := extractProgram ω s hs d y.val.1 y.val.2.1 y.val.2.2
    let finish := fun r : Option (CPolynomial F) => some (r.getD 0)
    have h := congrArg Prod.snd (profileArithmetic_eq_charge
      (finish <$> (some <$> (Subtype.val <$> p))))
    simp only [profileArithmetic_map] at h
    exact h.symm

theorem costAtMost_compute :
    (compute ω s hs d).CostAtMost (arithmeticCounts (extractCostBound n s d d)) := by
  let B := extractBudgetedProgram ω s hs d d
  let M := B.program.optionMap.map fun r => some (r.getD 0)
  have h : M.CostAtMost B.budget := (B.costAtMost.optionMap zero_le).map _
  intro v path
  exact (Path.charge_map_addMonoidHom (c := M.cost) arithmeticCounts (M.program v) path).trans_le
    (arithmeticCounts_mono (h v path))

/-- Answer the reads from a fold history and perform the measured local computation. -/
def historyInterface : Extractor.Access
    (FinalStatement F k × (Fin (k + 1) → F → F)) Kind :=
  (historyAccess ω s d).withLocal (compute ω s hs d)

/-- The statement, transcript and decoded witness for one run. -/
abbrev RunInput (F : Type) [Field F] [DecidableEq F] (n k l : ℕ)
    (DecodedWit : Type) :=
  Extractor.OracleInput (friProtocolSpec F n k l)
    ((Fin 0 → F) × (historySlot F 0).bundle.Data) DecodedWit

/-- The statement and the transcript determine the history. The program never reads
the decoded witness or the final vector of query positions. -/
def interface : Extractor.Access (RunInput F n k l DecodedWit) Kind :=
  (historyInterface ω s hs d).contramap fun x => extractionHistory s x.stmt x.tr

/-- One program for all statements, transcripts, decoded witnesses and query counts. -/
def program : FreeM (historyInterface ω s hs d).ops (Option (CPolynomial F)) :=
  (historyAccess ω s d).postprocess (compute ω s hs d) (readInput ω s d)

variable (n) in
/-- Budget for all input and arithmetic operations of the fixed program. -/
def budget : Cost :=
  readBudget n s d + arithmeticCounts (extractCostBound n s d d)

theorem costAtMost_program :
    (historyInterface ω s hs d).CostAtMost (program ω s hs d) (budget n s d) :=
  (historyAccess ω s d).costAtMost_postprocess _
    (costAtMost_readInput ω s d)
    (costAtMost_compute ω s hs d)

/-- Reading a history and computing on the retained values has the same cost for
every source of that history. -/
theorem runWithCost_history (y : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (historyInterface ω s hs d).runWithCost
      (program ω s hs d) y =
      (some (guardedExtract ω s hs d y),
       if y.1.2.val.size ≤ d.val then
         readBudget n s d + arithmeticCounts (profileArithmetic
           (extractProgram ω s hs d y.2 y.1.1 y.1.2)).2
       else readCost .guard) := by
  apply Prod.ext
  · rw [Extractor.Access.runWithCost_eq]
    unfold program historyInterface
    erw [Extractor.Access.run_postprocess, run_compute,
      (extract_readInput ω s d hs y).1]
  unfold program historyInterface
  erw [Extractor.Access.runWithCost_postprocess, charge_compute,
    (extract_readInput ω s d hs y).2, Extractor.Access.runWithCost_eq]
  dsimp only
  erw [charge_readInput ω s d]
  change (if decide (y.1.2.val.size ≤ d.val) then readBudget n s d else readCost .guard) + _ = _
  simp only [decide_eq_true_eq]
  split <;> simp

/-- The fixed program returns guarded extraction from a history. -/
theorem run_history (y : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (historyInterface ω s hs d).run (program ω s hs d) y =
      some (guardedExtract ω s hs d y) := by
  have h := runWithCost_history ω s hs d y
  rw [Extractor.Access.runWithCost_eq] at h
  exact congrArg Prod.fst h

/-- Native extraction supplies the history of the statement and transcript. -/
theorem run_program (x : RunInput F n k l DecodedWit) :
    (interface ω s hs d (l := l) DecodedWit).run (program ω s hs d) x =
      some (guardedExtract ω s hs d (extractionHistory s x.stmt x.tr)) :=
  run_history ω s hs d (extractionHistory s x.stmt x.tr)

/-- The exact result and charges of the fixed extractor. For a polynomial within the cap,
the read vector adds to the original arithmetic profile, including any early exits in the
fold checks. For an oversized polynomial the guard is the only operation. -/
theorem runWithCost_program (x : RunInput F n k l DecodedWit) :
    let y := extractionHistory s x.stmt x.tr
    (interface ω s hs d (l := l) DecodedWit).runWithCost (program ω s hs d) x =
      (some (guardedExtract ω s hs d y),
       if y.1.2.val.size ≤ d.val then
         readBudget n s d + arithmeticCounts (profileArithmetic
           (extractProgram ω s hs d y.2 y.1.1 y.1.2)).2
       else readCost .guard) :=
  runWithCost_history ω s hs d (extractionHistory s x.stmt x.tr)

/-- When the transmitted polynomial fits the cap, the program copies each table in full.
Otherwise it pays for the guard alone. The local arithmetic adds no input reads. -/
theorem runWithCost_reads (x : RunInput F n k l DecodedWit) (r : ReadKind) :
    ((interface ω s hs d (l := l) DecodedWit).runWithCost (program ω s hs d) x).2 (.inl r) =
      if (extractionHistory s x.stmt x.tr).1.2.val.size ≤ d.val then readBudget n s d (.inl r)
      else readCost .guard (.inl r) := by
  rw [runWithCost_program]
  dsimp only
  split <;> simp [arithmeticCounts]

private theorem total_readCost (r : ReadKind) : CountCost.total (readCost r) = 1 := by
  simp [readCost, Fintype.sum_sum_type]

private theorem total_arithmeticCounts (c : ArithmeticCost) :
    CountCost.total (arithmeticCounts c) = ∑ i, c i := by
  simp [arithmeticCounts, Fintype.sum_sum_type]

variable (n) in
/-- Total of the four input budgets and the nine arithmetic budgets. -/
theorem total_budget :
    CountCost.total (budget n s d) =
      1 + d.val + (k + 1) + wordReads n s + ∑ i, extractCostBound n s d d i := by
  simp only [budget, readBudget, map_add, map_nsmul, total_readCost, total_arithmeticCounts,
    smul_eq_mul, mul_one, add_assoc]

/-- Each operation contributes exactly one unit to the sum of the thirteen counters. -/
theorem total_charge (p : Path (program ω s hs d)) :
    CountCost.total (Path.charge (historyInterface ω s hs d).cost _ p) =
      Path.length (program ω s hs d) p := by
  have priced : CountCost.total ∘ (historyInterface ω s hs d).cost =
      (fun _ => 1) := by
    funext op
    rcases op with r | ⟨_, op⟩
    · exact total_readCost r.kind
    · change CountCost.total (arithmeticCounts (arithmeticCost op)) = 1
      rw [total_arithmeticCounts]
      simp [arithmeticCost]
  rw [← Path.charge_map_addMonoidHom, priced, Path.length_eq_charge_one]

/-- The sum of the read and arithmetic budgets bounds the number of operations on
every completed path, even for inconsistent replies. -/
theorem length_program_le (p : Path (program ω s hs d)) :
    Path.length (program ω s hs d) p ≤
      1 + d.val + (k + 1) + wordReads n s + ∑ i, extractCostBound n s d d i := by
  rw [← total_budget, ← total_charge]
  exact CountCost.total_le_total (costAtMost_program ω s hs d p)

end Extraction

/-- The guarded FRI extractor computes the run of the same fixed program for every statement,
transcript and decoded witness. -/
theorem friStraightLineExtractor_uniformlyRealizedBy (θ δ : ℝ) :
    (friStraightLineExtractor ω s hs d l θ δ (DecodedWit := DecodedWit)).UniformlyRealizedBy
      (Extraction.interface ω s hs d (l := l) DecodedWit)
      (Extraction.program ω s hs d) := by
  intro stmt tr out
  rw [friStraightLineExtractor_run, Extraction.run_program]

/-- Non-adaptive FRI knowledge soundness with a fixed program and a budget for its input reads
and arithmetic. The query sampler, output decoder, named extractor and error are those of
`fri_nonAdaptiveKnowledgeSoundnessWithResources_le`. -/
theorem fri_nonAdaptiveKnowledgeSoundnessWithUniformResources [SampleableType F]
    (l : ℕ) (θ δ : ℝ)
    {ProverOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithUniformResources
      (proximityRelation ω s d δ) outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
      (Extraction.interface ω s hs d (l := l) DecodedWit)
      (Extraction.program ω s hs d)
      (Extraction.budget n s d) :=
  ⟨(fri_nonAdaptiveKnowledgeSoundnessWithResources_le ω s hs d l θ δ outputRelation D).1,
    friStraightLineExtractor_uniformlyRealizedBy ω s hs d (l := l) DecodedWit θ δ,
    Extraction.costAtMost_program ω s hs d⟩

end Fri
