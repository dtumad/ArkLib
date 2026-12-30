/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.ExtractionReads
public import PolyFun.PFunctor.Free.Cost.Count
public import VCVio.OracleComp.QueryTracking.RunFold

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
`Extraction.length_program_le` adds these read counts to the nine arithmetic counts to bound
the number of calls on every path. `Extraction.runWithCost_program` identifies every charge
recorded by VCVio's writer. The arithmetic counts agree with those on the original words.

`Extraction.prepareProgram` computes the public point table once for the handler and the
arithmetic scan. The resulting function returns the same polynomial and charges as the
program with direct evaluation. Its vector of thirteen counters agrees with the writer
by `Extraction.runWithPoints_eq`. The setup profile is separate. The counts exclude traversing
the transcript, implementing the word oracles, trimming zero coefficients when copying the
polynomial, index calculations, allocation and other work between operations. They give no
bound on running time.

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

/-- Including the local arithmetic coordinates preserves pointwise inequalities. -/
theorem arithmeticCounts_mono : Monotone arithmeticCounts := by
  intro a b hab i
  cases i with
  | inl => exact le_rfl
  | inr i => exact hab i

/-- Run the original extractor arithmetic on the indexed local copies. -/
def indexedProgram :
    BudgetedProgram
      (fun x : Retained ω s d =>
        extractPolynomial ω s hs d x.data.val.1 x.data.val.2.1 x.data.val.2.2)
      ArithmeticCost :=
  arithmeticBudgetedProgram _ (fun x =>
      extractProgram ω s hs d x.data.val.1 x.data.val.2.1 x.data.val.2.2 x.tables)
    (extractCostBound n s d d) fun x => by
      rw [extractProgram_tables]
      exact profileArithmetic_extractProgram_le ω s hs d _ _ _ x.data.property

/-- Interpolate on the retained words, returning zero when the coefficient guard failed. -/
def compute : MeasuredProgram (Option (Retained ω s d)) (Option (CPolynomial F)) Cost :=
  ((indexedProgram ω s hs d).program.optionMap.map fun r => some (r.getD 0)).mapCost
    arithmeticCounts

theorem run_compute (x : Option (Retained ω s d)) :
    (compute ω s hs d).run x =
      some ((x.map fun y =>
        extractPolynomial ω s hs d y.data.val.1 y.data.val.2.1 y.data.val.2.2).getD 0) := by
  let B := indexedProgram ω s hs d
  change (B.program.optionMap.map fun r => some (r.getD 0)).run x = _
  rw [MeasuredProgram.run_map, MeasuredProgram.run_optionMap]
  cases x with
  | none => rfl
  | some y => exact congrArg some (B.realizes y).symm

private theorem charge_compute (x : Option (Retained ω s d)) :
    let M := compute ω s hs d
    let v := M.view x
    Path.charge M.cost (M.program v) (Path.ofHandler (M.answer v) (M.program v)) =
      arithmeticCounts ((x.map fun y =>
        (profileArithmetic
          (extractProgram ω s hs d y.data.val.1 y.data.val.2.1 y.data.val.2.2)).2).getD 0) := by
  intro M v
  let B := indexedProgram ω s hs d
  let N := B.program.optionMap.map fun r => some (r.getD 0)
  refine (Path.charge_map_addMonoidHom (c := N.cost) arithmeticCounts (N.program v)
    (Path.ofHandler (N.answer v) (N.program v))).trans ?_
  apply congrArg arithmeticCounts
  cases x with
  | none => rfl
  | some y =>
    let p := extractProgram ω s hs d y.data.val.1 y.data.val.2.1 y.data.val.2.2 y.tables
    let finish := fun r : Option (CPolynomial F) => some (r.getD 0)
    have h := congrArg Prod.snd (profileArithmetic_eq_charge
      (finish <$> (some <$> (Subtype.val <$> p))))
    simp only [profileArithmetic_map, p, extractProgram_tables] at h
    exact h.symm

theorem costAtMost_compute :
    (compute ω s hs d).CostAtMost (arithmeticCounts (extractCostBound n s d d)) := by
  let B := indexedProgram ω s hs d
  let M := B.program.optionMap.map fun r => some (r.getD 0)
  have h : M.CostAtMost B.budget := (B.costAtMost.optionMap zero_le).map _
  intro v path
  exact (Path.charge_map_addMonoidHom (c := M.cost) arithmeticCounts (M.program v) path).trans_le
    (arithmeticCounts_mono (h v path))

/-- The read interface extended with the arithmetic operations of the local computation. -/
def interface : Extractor.Access
    (RunInput F n k l WitOut) Kind :=
  (access ω s d WitOut).withLocal (compute ω s hs d)

/-- The read and arithmetic operations on a history. The program depends only on
the domain, the fold schedule and the degree cap. -/
def historyInterface : Extractor.Access
    (FinalStatement F k × (Fin (k + 1) → F → F)) Kind :=
  (historyAccess ω s d (PointAt.direct ω)).withLocal (compute ω s hs d)

/-- Fix the executable code using a prepared public point table. -/
def withPoints (p : PointAt ω) :
    FreeM (historyInterface ω s hs d).ops (Option (CPolynomial F)) :=
  (historyAccess ω s d p).postprocess (compute ω s hs d) (readInput ω s d p)

/-- One program for native, state-restoration and compiled FRI at every query count. -/
def program : FreeM (historyInterface ω s hs d).ops (Option (CPolynomial F)) :=
  withPoints ω s hs d (PointAt.direct ω)

/-- Give the four data reads and the nine local instructions distinct vector entries. -/
private def counterSlot : Kind ↪ Fin 13 where
  toFun
    | .inl i => ⟨i.ctorIdx, by cases i <;> decide⟩
    | .inr i => ⟨4 + i.ctorIdx, by cases i <;> decide⟩
  inj' := by
    rintro (i | i) (j | j)
    all_goals cases i <;> cases j <;> decide

private def counterKind : (historyInterface ω s hs d).ops.A → Kind :=
  Sum.map Request.kind fun q => q.2.costKind

/-- Share the point table between the handler and the arithmetic computation. Prepare the
history once and accumulate all thirteen charges in one vector as the program runs. -/
@[no_expose] def runWithPoints (p : PointAt ω) :
    RunInput F n k l WitOut → Option (CPolynomial F) × Cost :=
  let A := (historyAccess ω s d p).withLocal (compute ω s hs d)
  let code := withPoints ω s hs d p
  fun x =>
    let y := extractionHistory s x.stmt x.tr
    runCounts (QueryImpl.ofFn (spec := A.ops.B) (A.answer y)) counterSlot
      (counterKind ω s hs d) code

/-- The counters and the writer agree on both the result and every charge. -/
theorem runWithPoints_eq (p : PointAt ω) :
    runWithPoints ω s hs d WitOut p =
      (interface ω s hs d WitOut).runWithCost (program ω s hs d) := by
  obtain rfl := PointAt.eq_direct ω p
  let A := interface ω s hs d WitOut
  let kind := counterKind ω s hs d
  have cost : (fun (q : A.ops.A) (i : Kind) => if i = kind q then 1 else 0) = A.cost := by
    funext q i
    rcases q with q | ⟨_, op⟩
    · change (if i = .inl q.kind then 1 else 0) = readCost q.kind i
      cases i <;> simp [readCost]
    · change (if i = .inr op.costKind then 1 else 0) = arithmeticCounts (arithmeticCost op) i
      cases i <;> simp [arithmeticCounts, arithmeticCost]
  funext x
  have h := runCounts_eq_withAddCost (QueryImpl.ofFn (spec := A.ops.B) (A.answer x))
    counterSlot kind (program ω s hs d)
  rw [cost] at h
  exact h

/-- Prepare the code and its read handler together. Apply the resulting function to
each statement, transcript and witness. -/
def prepareProgram : OracleComp (ArithmeticSpec F)
    (RunInput F n k l WitOut → Option (CPolynomial F) × Cost) :=
  runWithPoints ω s hs d WitOut <$> PointAt.prepare ω

/-- The prepared function has exactly the same result and charges as the uniform
extractor. Setup costs depend only on the initial domain size. -/
theorem profile_prepareProgram :
    profileArithmetic (prepareProgram ω s hs d WitOut) =
      ((interface ω s hs d WitOut).runWithCost (program ω s hs d),
        PointAt.preparationCost n) := by
  simp only [prepareProgram, profileArithmetic_map, PointAt.profile_prepare, runWithPoints_eq]

theorem charge_prepareProgram (p : Path (prepareProgram ω s hs d WitOut)) :
    Path.charge arithmeticCost (prepareProgram ω s hs d WitOut) p = PointAt.preparationCost n := by
  rw [charge_eq_profileArithmetic, profile_prepareProgram]

variable (n) in
/-- Budget for all input and arithmetic operations of the fixed program. -/
def budget : Cost :=
  readBudget n s d + arithmeticCounts (extractCostBound n s d d)

theorem costAtMost_program :
    (historyInterface ω s hs d).CostAtMost (program ω s hs d) (budget n s d) :=
  (historyAccess ω s d (PointAt.direct ω)).costAtMost_postprocess _
    (costAtMost_readInput ω s d (PointAt.direct ω))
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
    unfold program withPoints historyInterface
    erw [Extractor.Access.run_postprocess, run_compute,
      (extract_readInput ω s d (PointAt.direct ω) hs y).1]
  unfold program withPoints historyInterface
  erw [Extractor.Access.runWithCost_postprocess, charge_compute,
    (extract_readInput ω s d (PointAt.direct ω) hs y).2, Extractor.Access.runWithCost_eq]
  dsimp only
  erw [charge_readInput ω s d (PointAt.direct ω)]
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
theorem run_program (x : RunInput F n k l WitOut) :
    (interface ω s hs d WitOut).run (program ω s hs d) x =
      some (guardedExtract ω s hs d (extractionHistory s x.stmt x.tr)) :=
  run_history ω s hs d (extractionHistory s x.stmt x.tr)

/-- The exact result and charges of the fixed extractor. For a polynomial within the cap,
the read vector adds to the original arithmetic profile, including any early exits in the
fold checks. For an oversized polynomial the guard is the only operation. -/
theorem runWithCost_program (x : RunInput F n k l WitOut) :
    let y := extractionHistory s x.stmt x.tr
    (interface ω s hs d WitOut).runWithCost (program ω s hs d) x =
      (some (guardedExtract ω s hs d y),
       if y.1.2.val.size ≤ d.val then
         readBudget n s d + arithmeticCounts (profileArithmetic
           (extractProgram ω s hs d y.2 y.1.1 y.1.2)).2
       else readCost .guard) :=
  runWithCost_history ω s hs d (extractionHistory s x.stmt x.tr)

/-- When the transmitted polynomial fits the cap, the program copies each table in full.
Otherwise it pays for the guard alone. The local arithmetic adds no input reads. -/
theorem runWithCost_reads (x : RunInput F n k l WitOut) (r : ReadKind) :
    ((interface ω s hs d WitOut).runWithCost (program ω s hs d) x).2 (.inl r) =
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
  have priced : CountCost.total ∘ (historyInterface ω s hs d).cost = (fun _ => 1) := by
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
transcript and output witness. -/
theorem friStraightLineExtractor_uniformlyRealizedBy (θ δ : ℝ) :
    (friStraightLineExtractor ω s hs d l θ δ (WitOut := WitOut)).UniformlyRealizedBy
      (Extraction.interface ω s hs d WitOut) (Extraction.program ω s hs d) := by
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
      (Extraction.interface ω s hs d WitOut) (Extraction.program ω s hs d)
      (Extraction.budget n s d) :=
  ⟨(fri_nonAdaptiveKnowledgeSoundnessWithResources_le ω s hs d l θ δ outputRelation D).1,
    friStraightLineExtractor_uniformlyRealizedBy ω s hs d WitOut θ δ,
    Extraction.costAtMost_program ω s hs d⟩

end Fri
