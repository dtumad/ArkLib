/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Choreo.LoopExtraction
public import ArkLib.ProofSystem.Fri.MeasuredKnowledgeSoundness

/-!
# Which data the straight-line FRI extractor reads

`extractionHistory` collects the fold challenges, the final polynomial and the committed
words up to the query round. `friStraightLineExtractor_run` expresses the existing extractor
as `guardedExtract` on those data, including when a transcript is rejected. In particular,
the query positions and the decoded witness do not affect the result.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F]
variable {n k l : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (θ δ : ℝ)

/-- Collect the input of the FRI query round. Each fold appends a challenge and a word.
The last challenge and the final polynomial come from the next two messages. -/
def extractionHistory (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) :
    FinalStatement F k × (Fin (k + 1) → F → F) :=
  let t := repeatUpTail (q := (finalProtocolSpec F).append fun _ => queryProtocolSpec n l)
    (T := fun i => Fin i → F) (B := fun i => (historySlot F i).bundle)
    (W := fun _ => CPolynomial F) (p := fun _ => foldProtocolSpec F) k
    (fun i x => foldRound s i x) stmt tr
  ((Fin.snoc t.1.1 t.2.1, t.2.2.1), t.1.2)

private theorem finalQuery_extractAlong
    (x : (Fin k → F) × (historySlot F k).bundle.Data)
    (tr : OracleTranscript ((finalProtocolSpec F).append fun _ => queryProtocolSpec n l)) :
    (finalQueryKnowledgeStateFunction ω s hs d l θ δ (WitOut := Unit) Set.univ).extractAlong
      x tr () = some (guardedExtract ω s hs d ((Fin.snoc x.1 tr.1, tr.2.1), x.2)) := by
  refine (bindKnowledgeStateFunction_extractAlong_split (finalFold s d) (queryRound ω s hs l)
    (finalFoldKnowledgeStateFunction ω s d θ δ)
    (queryRoundKnowledgeStateFunction ω s hs d l θ δ (WitOut := Unit) Set.univ)
    x tr ()).trans ?_
  erw [queryRoundKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong,
    Option.bind_some, finalFoldKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong,
    oracleAccepts_claim]
  rfl

/-- The FRI knowledge state function is total on completed transcripts, with the guarded
extractor as its leaf map. This applies even to a rejected transcript. -/
theorem friKnowledgeStateFunction_extractAlong
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) :
    (friKnowledgeStateFunction ω s hs d l θ δ (WitOut := Unit) Set.univ).extractAlong
      stmt tr () = some (guardedExtract ω s hs d (extractionHistory s stmt tr)) := by
  erw [friKnowledgeStateFunction, KnowledgeStateFunction.extractAlong_weakenInput]
  erw [repeatUpKnowledgeStateFunction_extractAlong_of_identity]
  · exact finalQuery_extractAlong ω s hs d θ δ _ _
  · intro i x t w
    erw [foldRoundKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong]

/-- Changing the output relation or the decoded witness leaves the extracted polynomial
unchanged. The measured state function maps the witness to the unique element of `Unit`. -/
theorem friMeasuredForOutput_extractAlong {DecodedWit : Type}
    (R : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (out : DecodedWit) :
    (friMeasuredForOutput ω s hs d l θ δ R).extractAlong stmt tr out =
      some (guardedExtract ω s hs d (extractionHistory s stmt tr)) := by
  unfold friMeasuredForOutput
  rw [KnowledgeStateFunction.extractAlong_weakenInput, KnowledgeStateFunction.extractAlong_comap]
  exact congrArg (Option.map id)
    (friKnowledgeStateFunction_extractAlong ω s hs d (l := l) θ δ stmt tr)

/-- The straight-line extractor returns the guarded interpolation from the history of the
fold rounds. This equality needs neither honest messages nor a successful verifier check. -/
theorem friStraightLineExtractor_run {DecodedWit : Type}
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (out : DecodedWit) :
    (friStraightLineExtractor ω s hs d l θ δ (DecodedWit := DecodedWit) stmt tr out).run =
      pure (some (guardedExtract ω s hs d (extractionHistory s stmt tr))) :=
  congrArg pure (friMeasuredForOutput_extractAlong ω s hs d (l := l) θ δ Set.univ stmt tr out)

end Fri
