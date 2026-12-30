/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.FiatShamir.IndexedLog
public import ArkLib.Interactive.Choreo.MeasuredFiatShamir
public import ArkLib.Interactive.Choreo.Moves
public import ArkLib.ProofSystem.Fri.UniformKnowledgeSoundness

/-!
# Measured state restoration and Fiat–Shamir for FRI

The straight-line, state-restoration and Fiat–Shamir extractors all run the same guarded
interpolation on a completed transcript. `friSRProgram` supplies that transcript to the fixed
FRI program through its read interface. For a prover making at most `Q` counted queries,
`friSRError` adds `Q` times the largest of the round errors to the straight-line bound.

Fiat–Shamir first reconstructs the completed view from the verifier's log. The budget
charges each keyed lookup or indexed cell probe as a challenge read. The indexed
reader checks the key at the position given by the challenge node. It can reject a
permuted log that a search by key could read. Both readers retrieve the entire query
vector in one read. Searching or indexing a list, checking keys, converting the view,
running the handlers and work outside the arithmetic profile are uncharged.
The transfer uses the random oracle model. Every keyed query counts toward the prover budget.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp OracleSpec
open PFunctor FreeM
open scoped ENNReal

variable {F : Type} [Field F] {n k l : ℕ}

/-- A path meets one challenge per fold and one for the vector of queries. -/
theorem card_challengeNodesOn_friProtocolSpec_le (path : Path (friProtocolSpec F n k l)) :
    (challengeNodesOn oracleRoles (friProtocolSpec F n k l) path).card ≤ k + 2 := by
  have hf : ∀ p, (challengeNodesOn oracleRoles (foldProtocolSpec F) p).card ≤ 1 := by
    rintro ⟨a, b, ⟨⟩⟩
    rw [card_challengeNodesOn_receiver (h := rfl), card_challengeNodesOn_sender (h := rfl),
      challengeNodesOn_pure, Finset.card_empty]
  have hg : ∀ p, (challengeNodesOn oracleRoles (finalProtocolSpec F) p).card ≤ 1 := by
    rintro ⟨a, b, ⟨⟩⟩
    rw [card_challengeNodesOn_receiver (h := rfl), card_challengeNodesOn_sender (h := rfl),
      challengeNodesOn_pure, Finset.card_empty]
  have hq : ∀ p, (challengeNodesOn oracleRoles (queryProtocolSpec n l) p).card ≤ 1 := by
    rintro ⟨a, ⟨⟩⟩
    rw [card_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.card_empty]
  refine (card_challengeNodesOn_repeatProtocolSpec_le k _ (fun _ => 1) 2 (fun _ => hf)
    (card_challengeNodesOn_append_le hg (fun _ => hq) le_rfl) path).trans_eq ?_
  simp

variable [DecidableEq F] (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) (θ δ : ℝ)

local notation "Stmt" => ((Fin 0 → F) × OracleBundle.Data (OracleSlot.bundle (historySlot F 0)))
local notation "Out" => OracleVerifier.Output (FinalStatement F k)
  (OracleSlot.bundle (historySlot F k))
local notation "spec" => friProtocolSpec F n k l

/-- The extractor of the measured FRI state function on a completed plain view. The view
determines all the extraction data, including the input word and the terminal polynomial. -/
def friSRExtractor {WitOut : Stmt → Path (spec).toPlain → Type} :
    SRExtractor ([]ₒ : OracleSpec PEmpty.{1}) Stmt (spec).toPlain (CPolynomial F) WitOut :=
  (friStraightLineMeasured ω s hs d l θ δ).toKnowledgeStateFunction.plainSRExtractor
    (fun _ _ _ => some ())

/-- Run the fixed FRI program with reads answered from the input statement and the completed
view. Log access belongs to the Fiat–Shamir transform. -/
def friSRProgram {WitOut : Stmt → Path (spec).toPlain → Type} :
    SRExtractor.Program ([]ₒ : OracleSpec PEmpty.{1}) Stmt (spec).toPlain (CPolynomial F)
      WitOut Extraction.Cost :=
  fun stmt _ view =>
    ((Extraction.interface ω s hs d (l := l) (fun _ => Unit)).measured
      (Extraction.program ω s hs d (fun _ => Unit))).contramap
        fun _ => ⟨stmt, (spec).ofPlainTranscript view.val, ()⟩

/-- The same FRI program realizes the completed-view extractor on all views and logs. -/
theorem friSRExtractor_realizedBy {WitOut : Stmt → Path (spec).toPlain → Type} :
    (friSRExtractor ω s hs d l θ δ (WitOut := WitOut)).RealizedBy (friSRProgram ω s hs d l) := by
  intro stmt path view out proverLog verifierLog
  let tr := (spec).ofPlainTranscript view.val
  exact congrArg pure ((friKnowledgeStateFunction_extractAlong ω s hs d (l := l) θ δ stmt tr).trans
    (Extraction.run_program ω s hs d (l := l) (fun _ => Unit) ⟨stmt, tr, ()⟩).symm)

variable [SampleableType F]

/-- The error for state restoration and Fiat–Shamir at prover budget `Q`. -/
noncomputable def friSRError (Q : ℕ) : ℝ≥0∞ :=
  let query := ENNReal.ofReal (1 - min θ δ) ^ l
  let fold := fun j => (foldingError (ω := ω) s d θ j : ℝ≥0∞)
  Q * max (⨆ j, fold j) query + (∑ j, fold j + query)

omit [DecidableEq F] in
private theorem srError_le_friSRError (Q : ℕ) :
    Q * (⨆ c, friRbrError ω s d l θ δ c) +
      ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles spec path, friRbrError ω s d l θ δ c ≤
        friSRError ω s d l θ δ Q := by
  refine add_le_add (mul_le_mul_right (iSup_le ?_) _)
    (iSup_le (sum_challengeNodesOn_friRbrError_le ω s d l θ δ))
  let ε := fun j => (foldingError (ω := ω) s d θ j : ℝ≥0∞)
  exact repeatNodes_le k _ (fun i _ => (foldingError (ω := ω) s d θ i.castSucc : ℝ≥0∞))
    (finalQueryError ω s d l θ δ)
    (fun i _ => le_max_of_le_left (le_iSup ε i.castSucc))
    (combineDraw_le oracleRoles (finalProtocolSpec F) (fun _ => queryProtocolSpec n l)
      _ _ (fun _ => le_max_of_le_left (le_iSup ε (Fin.last k))) fun _ _ => le_max_right _ _)

variable [DecidableEq ((Fin 0 → F) × (historySlot F 0).bundle.Data)]
  [DecidableEq (ChallengeNode plainRoles (friProtocolSpec F n k l).toPlain)]
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ (((Fin 0 → F) × (historySlot F 0).bundle.Data) ×
    ChallengeNode plainRoles (friProtocolSpec F n k l).toPlain)) → Prop}
  [DecidablePred counts] {DecodedWit : Type}
  {outputRelation : Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle ×
    DecodedWit)}

/-- State-restoration knowledge soundness of the plain FRI verifier. Every completed path of
the extractor fits the budget of the fixed straight-line program, at every prover budget. -/
theorem fri_toPlain_srKnowledgeSoundnessWithResources
    {Payload WitOut : Stmt → Path (spec).toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) Stmt (spec).toPlain Payload Out →
      Option Out}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spec).toPlain path → Out →
      Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, Out → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (oracleVerifier (fri ω s hs d l)).toPlain.srKnowledgeSoundnessWithResources world counts
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation statement witness readWitness
      (friSRExtractor ω s hs d l θ δ) (friSRError ω s d l θ δ) (friSRProgram ω s hs d l)
      (fun _ _ => Extraction.budget n s d) := by
  refine ⟨fun Q => ?_, friSRExtractor_realizedBy ω s hs d l θ δ, ?_⟩
  · refine (oracleVerifier (fri ω s hs d l)).toPlain.srKnowledgeSoundnessWith_mono world counts
      ?_ le_rfl
      (srError_le_friSRError ω s d l θ δ Q)
    refine Choreo.toPlain_srKnowledgeSoundnessWith
      (p := spec) (W := fun _ _ => Unit) (WitOut := WitOut) (Payload := Payload)
      (inputRelation := {z | proximityRelation ω s d δ z.1 z.2})
      (outputRelation := outputRelation) (errorAt := friRbrError ω s d l θ δ)
      (statement := statement) (witness := witness) (readWitness := readWitness)
      (relOut := fun _ _ _ _ => True) (oracleVerifier (fri ω s hs d l)) world
      (friKnowledgeStateFunction ω s hs d l θ δ (fun _ (_ : Unit) => True))
      (locallyBounded_friKnowledgeStateFunction ω s hs d l θ δ (fun _ (_ : Unit) => True))
      (fun stmt tr _ => guardedExtract ω s hs d (extractionHistory s stmt tr))
      ?_ (fun _ _ _ => some ()) (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
    intro stmt tr w
    cases w
    exact friKnowledgeStateFunction_extractAlong ω s hs d (l := l) θ δ stmt tr
  · intro stmt path view
    exact ((Extraction.costAtMost_program ω s hs d (l := l) (fun _ => Unit)).measured.contramap
      (fun _ => ⟨stmt, (spec).ofPlainTranscript view.val, ()⟩)).costWithin _

/-- Fiat–Shamir knowledge soundness of FRI. View reconstruction adds at most `k + 2`
challenge reads to the fixed extraction program. -/
theorem fri_toPlain_fiatShamir_knowledgeSoundnessWithResources
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path (spec).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : Stmt → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path (spec).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) Out DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundnessWithResources
      (oracleVerifier (fri ω s hs d l)).toPlain.fiatShamir (world.prod (.cached _)) counts
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friSRExtractor ω s hs d l θ δ
        (WitOut := fun _ path => WitOut ⟨path, ()⟩)).toNARG (friSRError ω s d l θ δ)
      (FiatShamir.extractorProgram (Extraction.readCost .challenge) (friSRProgram ω s hs d l))
      (fun _ _ => (k + 2) • Extraction.readCost .challenge + Extraction.budget n s d) :=
  Verifier.fiatShamir_knowledgeSoundnessWithResources_of_sr world _ counts _ D
    (fri_toPlain_srKnowledgeSoundnessWithResources ω s hs d l θ δ world hcounts)
    (fun _ _ _ _ => le_rfl) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain spec path).trans_le
      (card_challengeNodesOn_friProtocolSpec_le _)

/-- Fiat–Shamir extraction with at most `k + 2` probes of raw verifier log cells.
The FRI state extractor ignores the decision log. -/
theorem fri_toPlain_fiatShamir_indexed_knowledgeSoundnessWithResources
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path (spec).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : Stmt → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path (spec).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) Out DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundnessWithResources
      (oracleVerifier (fri ω s hs d l)).toPlain.fiatShamir (world.prod (.cached _)) counts
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friSRExtractor ω s hs d l θ δ
        (WitOut := fun _ path => WitOut ⟨path, ()⟩)).toIndexedNARG (friSRError ω s d l θ δ)
      (FiatShamir.indexedExtractorProgram (Extraction.readCost .challenge)
        (friSRProgram ω s hs d l))
      (fun _ _ => (k + 2) • Extraction.readCost .challenge + Extraction.budget n s d) :=
  Verifier.fiatShamir_knowledgeSoundnessWithResources_of_indexed world _ counts _ D
    (fri_toPlain_srKnowledgeSoundnessWithResources ω s hs d l θ δ world hcounts)
    (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain spec path).trans_le
      (card_challengeNodesOn_friProtocolSpec_le _)

end Fri
