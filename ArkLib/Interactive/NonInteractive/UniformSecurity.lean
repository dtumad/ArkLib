/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.NonInteractive.MeasuredSecurity
public import ArkLib.Interactive.Security.UniformKnowledgeSoundness

/-!
# One extractor program for a non-interactive argument

The same program works for every statement, proof, output witness and pair of query logs.
The handler supplies these inputs through the declared operations. The error can depend on
the prover's query budget. The extractor's budget bounds every path of the fixed program.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn WitIn Kind : Type} {ambient : OracleSpec ι}

/-- Fix the statement and transcript in the handler. The witness and both logs are still
supplied at each run of the measured program. -/
def Extractor.Access.logProgram {protocol : ProtocolSpec} {WitOut : Transcript protocol → Type}
    (A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    Extractor.StraightLine.LogProgram ambient protocol StmtIn WitIn WitOut (Kind → ℕ) :=
  fun stmt tr => (A.measured code).contramap fun x => ⟨stmt, tr, x.1, x.2.1, x.2.2⟩

namespace NARG.Verifier

variable {ProofType StmtOut DecodedWit : Type}
  {ProverOut WitOut : Transcript (ProtocolSpec.narg ProofType) → Type}
  (V : NARG.Verifier ambient StmtIn ProofType StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
  (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
  (decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
    (WitOut := WitOut) StmtOut DecodedWit)
  (E : Extractor.StraightLine ambient (ProtocolSpec.narg ProofType) StmtIn WitIn WitOut)
  (error : ℕ → ℝ≥0∞)
  (A : Extractor.Access
    (Extractor.PlainInput ambient (ProtocolSpec.narg ProofType) StmtIn WitOut) Kind)
  (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ)

/-- One extractor satisfies knowledge soundness at every prover query budget. Its fixed
program computes the result on arbitrary inputs and pays at most `budget` for its calls. -/
def knowledgeSoundnessWithUniformResources : Prop :=
  (∀ queryBound, V.knowledgeSoundnessWith world counts inputRelation outputRelation queryBound
    decoder E (error queryBound)) ∧
  E.UniformlyRealizedBy A code ∧ A.CostAtMost code budget

variable {V world counts inputRelation outputRelation decoder E error A code budget}

/-- The measured extractor retains access to both logs and has a constant cost bound
across statements and counted prover log lengths. -/
theorem knowledgeSoundnessWithUniformResources.toMeasured
    (h : V.knowledgeSoundnessWithUniformResources world counts inputRelation outputRelation
      decoder E error A code budget) :
    V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error (A.logProgram code) (fun _ _ => budget) :=
  ⟨h.1, h.2.1, fun _ _ => (h.2.2.measured.contramap _).costWithin _⟩

end NARG.Verifier
end Interactive
