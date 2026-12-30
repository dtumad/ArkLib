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
the query positions and the output witness do not affect the result.
`decisionOn_eq_some_iff` characterizes the verifier's answer on that history using
the degree test and the fold checks at the requested positions.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F]
variable {n k l : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (θ δ : ℝ)

/-- The history against which the verifier checks the requested positions, together
with those positions in their original order. Positions may repeat. -/
def queryRoundData (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) :
    (FinalStatement F k × (Fin (k + 1) → F → F)) × (Fin l → Fin (2 ^ n)) :=
  let t := repeatUpTail (q := (finalProtocolSpec F).append fun _ => queryProtocolSpec n l)
    (T := fun i => Fin i → F) (B := fun i => (historySlot F i).bundle)
    (W := fun _ => CPolynomial F) (p := fun _ => foldProtocolSpec F) k
    (fun i x => foldRound s i x) stmt tr
  (((Fin.snoc t.1.1 t.2.1, t.2.2.1), t.1.2), t.2.2.2.1)

/-- Collect the input of the FRI extractor. Each fold appends a challenge and a word.
The last challenge and the final polynomial come from the next two messages. -/
def extractionHistory (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) :
    FinalStatement F k × (Fin (k + 1) → F → F) :=
  (queryRoundData s stmt tr).1

/-- On any transcript the verifier accepts exactly the history used for extraction,
provided the final degree fits and all requested positions pass every fold. -/
theorem decisionOn_eq_some_iff
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l))
    (y : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (oracleVerifier (fri ω s hs d l)).decisionOn stmt tr = some y ↔
      extractionHistory s stmt tr = y ∧ y.1.2.natDegree < d.val ∧
        ∀ m i, foldConsistent ω s hs y.2 y.1.1 y.1.2 ((queryRoundData s stmt tr).2 m) i = true := by
  have silent (i : Fin k) (a : Fin i → F) (v : (historySlot F i).bundle.Data)
      (t : OracleTranscript (foldProtocolSpec F)) : ((foldRound s i a).eval v t).1 = [] := by
    rcases t with ⟨_, _, ⟨⟩⟩
    rfl
  have ev := eval_repeatUp_of_no_checks (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k (q := (finalProtocolSpec F).append fun _ =>
      queryProtocolSpec n l) (fun i => foldRound s i)
    (fun a => (finalFold s d a).bind (queryRound ω s hs l)) silent stmt tr
  rw [oracleVerifier_decisionOn_eq _ stmt.1 stmt.2, fri_eq_repeatUp]
  erw [ev]
  unfold extractionHistory queryRoundData
  generalize repeatUpTail (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k (q := (finalProtocolSpec F).append fun _ =>
      queryProtocolSpec n l) (fun i => foldRound s i) stmt tr = tail
  obtain ⟨⟨a, w⟩, b, q, zs, ⟨⟩⟩ := tail
  dsimp only
  erw [eval_bind (finalFold s d a) (queryRound ω s hs l) w
    ⟨b, ⟨q, ⟨⟩⟩⟩ ⟨zs, ⟨⟩⟩]
  erw [eval_finalFold s d a w b q]
  dsimp only
  rw [ite_eq_iff]
  erw [eval_queryRound ω s hs l _ q w zs]
  by_cases hy : ((Fin.snoc a b, q), w) = y
  · subst y
    simp [List.all_eq_true]
  · simp [hy]


private theorem finalQuery_extractAlong
    (x : (Fin k → F) × (historySlot F k).bundle.Data)
    (tr : OracleTranscript ((finalProtocolSpec F).append fun _ => queryProtocolSpec n l)) :
    (finalQueryKnowledgeStateFunction ω s hs d l θ δ (fun _ (_ : Unit) => True)).extractAlong
      x tr () = some (guardedExtract ω s hs d ((Fin.snoc x.1 tr.1, tr.2.1), x.2)) := by
  refine (bindKnowledgeStateFunction_extractAlong_split (finalFold s d) (queryRound ω s hs l)
    (finalFoldKnowledgeStateFunction ω s d θ δ)
    (queryRoundKnowledgeStateFunction ω s hs d l θ δ (fun _ (_ : Unit) => True))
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
    (friKnowledgeStateFunction ω s hs d l θ δ (fun _ (_ : Unit) => True)).extractAlong
      stmt tr () = some (guardedExtract ω s hs d (extractionHistory s stmt tr)) := by
  erw [friKnowledgeStateFunction, KnowledgeStateFunction.extractAlong_weakenInput]
  erw [repeatUpKnowledgeStateFunction_extractAlong_of_identity]
  · exact finalQuery_extractAlong ω s hs d θ δ _ _
  · intro i x t w
    erw [foldRoundKnowledgeStateFunction, badEventsKnowledgeStateFunction_extractAlong]

/-- The straight-line extractor returns the guarded interpolation from the history of the
fold rounds. This equality needs neither honest messages nor a successful verifier check. -/
theorem friStraightLineExtractor_run
    {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    (stmt : (Fin 0 → F) × (historySlot F 0).bundle.Data)
    (tr : OracleTranscript (friProtocolSpec F n k l)) (out : WitOut tr) :
    (friStraightLineExtractor ω s hs d l θ δ (WitOut := WitOut) stmt tr out).run =
      pure (some (guardedExtract ω s hs d (extractionHistory s stmt tr))) :=
  congrArg pure (friKnowledgeStateFunction_extractAlong ω s hs d (l := l) θ δ stmt tr)

end Fri
