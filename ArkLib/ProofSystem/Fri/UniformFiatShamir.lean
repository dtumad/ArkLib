/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.NonInteractive.UniformSecurity
public import ArkLib.ProofSystem.Fri.FoldLog

/-!
# Uniform extraction from the compiled FRI verifier log

The native straight-line program also serves the Fiat–Shamir verifier. Its challenge
requests go directly to log cells. No operation supplies the whole log, statement, word
or proof path. If the final polynomial exceeds the degree cap, the guard is the only
request. Otherwise the program needs one field reply for each of the `k + 1` folds.
The last challenge, a vector of query positions, is unused.

The statement and node tags in a cell need no equality test. The code reads the node's
constructors to project the field answer. It assumes the log order only in the proof
of knowledge soundness. On malformed logs it computes the total function specified by
`FoldLog.history`, which need not agree with lookup by key. List indexing, decoding
and local work outside the arithmetic profile are unpriced.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp OracleSpec
open PFunctor FreeM
open scoped ENNReal

variable {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
  (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n)
  (d : ℕ+) (l : ℕ)

local notation "Stmt" => ((Fin 0 → F) × OracleBundle.Data (OracleSlot.bundle (historySlot F 0)))
local notation "Out" => OracleVerifier.Output (FinalStatement F k)
  (OracleSlot.bundle (historySlot F k))
local notation "spec" => friProtocolSpec F n k l
local notation "compiled" => ProtocolSpec.narg (Path (OracleProtocolSpec.toPlain spec))
local notation "World" =>
  (([]ₒ : OracleSpec PEmpty) + keyedChallengeSpec Stmt (OracleProtocolSpec.toPlain spec))

namespace FoldLog

open Extraction

variable {DecodedWit : Type}

/-- Guarded interpolation from the proof messages and the field cells of the log. -/
def extractor : Extractor.StraightLine World compiled Stmt (CPolynomial F) DecodedWit :=
  fun stmt tr _ _ log => pure (guardedExtract ω s hs d (history stmt tr.1 log))

/-- The same operations and prices as for a native FRI transcript. Only the handler's
source of the replies changes. -/
def interface : Extractor.Access (Extractor.PlainInput World compiled Stmt DecodedWit) Kind :=
  (Extraction.historyInterface ω s hs d).contramap
    fun x => history x.stmt x.tr.1 x.verifyLog

/-- A field request for challenge `i` sees precisely the reply projected from cell `i`. -/
theorem answer_challenge (x : Extractor.PlainInput World compiled Stmt DecodedWit)
    (i : Fin (k + 1)) :
    (interface ω s hs d l).answer x (.inl (.challenge i)) = challenge x.verifyLog i :=
  congrFun (history_challenge x.stmt x.tr.1 x.verifyLog) i

/-- Every run pays for exactly the native data reads and the arithmetic on those data.
This covers arbitrary raw logs, including truncated ones. -/
theorem runWithCost_program (x : Extractor.PlainInput World compiled Stmt DecodedWit) :
    let y := history x.stmt x.tr.1 x.verifyLog
    (interface ω s hs d l).runWithCost (program ω s hs d) x =
      (some (guardedExtract ω s hs d y),
       if y.1.2.val.size ≤ d.val then
         readBudget n s d + arithmeticCounts (profileArithmetic
           (extractProgram ω s hs d y.2 y.1.1 y.1.2)).2
       else readCost .guard) :=
  runWithCost_history ω s hs d (history x.stmt x.tr.1 x.verifyLog)

/-- The program implements the log extractor on all inputs, with the field,
domain and protocol parameters fixed before any of the inputs are available. -/
theorem uniformlyRealizedBy :
    (extractor ω s hs d l (DecodedWit := DecodedWit)).UniformlyRealizedBy (interface ω s hs d l)
      (program ω s hs d) := by
  intro stmt tr out lp lv
  exact congrArg (fun y => (pure y : OracleComp (unifSpec + World) _))
    (run_history ω s hs d (history stmt tr.1 lv)).symm

/-- On compiler logs this is the source state-restoration extractor with the same
witness and the same output, including on a rejecting transcript. -/
theorem extractor_toSR (θ δ : ℝ) :
    (extractor ω s hs d l (DecodedWit := DecodedWit)).toSR =
      friSRExtractor ω s hs d l θ δ := by
  unfold Extractor.StraightLine.toSR friSRExtractor
  congr 1
  funext stmt path view out lp lv
  simp only [extractor, history_verifierLog s]
  exact congrArg (fun a => OptionT.mk (pure a : OracleComp (unifSpec + World) _))
    (friMeasuredForOutput_extractAlong ω s hs d (l := l) θ δ Set.univ stmt
      ((spec).ofPlainTranscript view.val) out).symm

end FoldLog

variable (θ δ : ℝ) [SampleableType F]
  [DecidableEq ((Fin 0 → F) × (historySlot F 0).bundle.Data)]
  [DecidableEq (ChallengeNode plainRoles (friProtocolSpec F n k l).toPlain)]
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ (((Fin 0 → F) × (historySlot F 0).bundle.Data) ×
    ChallengeNode plainRoles (friProtocolSpec F n k l).toPlain)) → Prop}
  [DecidablePred counts] {DecodedWit : Type}
  {outputRelation : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
    DecodedWit)}

/-- Knowledge soundness for the fixed extractor on the compiled verifier. The error is
the state-restoration bound at every prover budget, counting all keyed queries. -/
theorem fri_toPlain_fiatShamir_knowledgeSoundnessWithUniformResources
    {ProverOut : Transcript compiled → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : Stmt → Extractor.OutputDecoder (protocol := compiled)
      (roles := plainRoles) (ProverOut := ProverOut) Out DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundnessWithUniformResources
      (oracleVerifier (fri ω s hs d l)).toPlain.fiatShamir (world.prod (.cached _)) counts
      (proximityRelation ω s d δ) outputRelation D
      (FoldLog.extractor ω s hs d l) (friSRError ω s d l θ δ) (FoldLog.interface ω s hs d l)
      (Extraction.program ω s hs d) (Extraction.budget n s d) := by
  refine ⟨fun Q => ?_, FoldLog.uniformlyRealizedBy ω s hs d l,
    Extraction.costAtMost_program ω s hs d⟩
  apply (Verifier.fiatShamir_knowledgeSoundnessWithExtractor_iff_sr world
    (oracleVerifier (fri ω s hs d l)).toPlain counts Q _ D _ _).mpr
  rw [FoldLog.extractor_toSR ω s hs d l θ δ]
  exact (fri_toPlain_srKnowledgeSoundnessWithUniformResources ω s hs d l θ δ world hcounts
    (statement := FiatShamir.srClaim D) (witness := FiatShamir.srWitness D)).1 Q

end Fri
