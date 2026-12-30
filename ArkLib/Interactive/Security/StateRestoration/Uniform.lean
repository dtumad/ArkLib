/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.ExtractorAccess
public import ArkLib.Interactive.Security.StateRestoration.Measured

/-!
# One extractor program for state restoration

The statement, path and completed view go to the handler together with the converted
witness and both logs. The same code and prices apply to every such input. Only the error
depends on the prover's query budget.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn WitIn Kind : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {WitOut : StmtIn → Path protocol → Type}

/-- All the data available to the handler of a state-restoration extractor. -/
structure SRExtractor.Input (ambient : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
    (WitOut : StmtIn → Path protocol → Type) where
  /-- Public input statement. -/
  stmt : StmtIn
  /-- Path chosen by the prover. -/
  path : Path protocol
  /-- Transcript completed at that path. -/
  view : TranscriptAt plainRoles protocol path
  /-- Converted witness, public prover log and verifier log. -/
  data : SRExtractor.ProgramInput ambient StmtIn protocol WitOut stmt path

/-- Specialize the handler at a statement, path and view, keeping the code fixed. -/
def Extractor.Access.srProgram
    (A : Extractor.Access (SRExtractor.Input ambient StmtIn protocol WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    SRExtractor.Program ambient StmtIn protocol WitIn WitOut (Kind → ℕ) :=
  fun stmt path view => (A.measured code).contramap fun x => ⟨stmt, path, view, x⟩

namespace Verifier

variable {StmtOut DecodedWit : Type} {Out : StmtIn → Path protocol → Type}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]
  (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
  (statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut)
  (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
    Out stmt path → Option DecodedWit)
  (readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path)
  (E : SRExtractor ambient StmtIn protocol WitIn WitOut) (error : ℕ → ℝ≥0∞)
  (A : Extractor.Access (SRExtractor.Input ambient StmtIn protocol WitOut) Kind)
  (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ)

/-- One extractor works at every query budget. Its fixed program realizes it on every input
and stays within the same operation budget on every path. -/
def srKnowledgeSoundnessWithUniformResources : Prop :=
  (∀ queryBound, V.srKnowledgeSoundnessWith world counts inputRelation outputRelation statement
    witness readWitness E queryBound (error queryBound)) ∧
  E.RealizedBy (A.srProgram code) ∧ A.CostAtMost code budget

variable {V world counts inputRelation outputRelation statement witness readWitness E error A code
  budget}

/-- Specializing the handler gives a measured extractor with a constant budget. -/
theorem srKnowledgeSoundnessWithUniformResources.toMeasured
    (h : V.srKnowledgeSoundnessWithUniformResources world counts inputRelation outputRelation
      statement witness readWitness E error A code budget) :
    V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error (A.srProgram code) (fun _ _ => budget) :=
  ⟨h.1, h.2.1, fun _ _ _ => (h.2.2.measured.contramap _).costWithin _⟩

end Verifier
end Interactive
