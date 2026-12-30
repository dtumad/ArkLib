/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.ExtractorAccess
public import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness

/-!
# Knowledge soundness with one extractor program

`nonAdaptiveKnowledgeSoundnessWithUniformResources` fixes the program, its operations and a
budget before the statement, transcript, output witness and query logs are given to the
extractor. Only the operation handler sees these inputs. The prover and verifier logs are
available in the plain game. Oracle extractors have no logs.

The program can depend on public parameters such as a field or an evaluation domain. Its
budget bounds the declared operations on every path at those parameters. As in
`nonAdaptiveKnowledgeSoundnessWithResources`, the budget excludes the output decoder, the
work of answering operations and computation between calls. A client must name the access
interface to say how much information a single operation returns.

The oracle form specializes to the measured contract at the same error and budget.
For a plain verifier this specialization is possible exactly when the extractor ignores
the logs. Any realization without log access forces this independence.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

namespace Extractor

/-- The inputs supplied to a straight-line extractor after a run of the plain protocol. -/
structure PlainInput {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn : Type) (WitOut : Transcript protocol → Type) where
  /-- The input statement. -/
  stmt : StmtIn
  /-- The completed transcript. -/
  tr : Transcript protocol
  /-- The prover's output witness passed to the extractor. -/
  out : WitOut tr
  /-- Queries and answers of the prover. -/
  proveLog : QueryLog ambient
  /-- Queries and answers of the verifier. -/
  verifyLog : QueryLog ambient

/-- The inputs supplied to an oracle extractor. The statement includes the input oracles. -/
structure OracleInput (protocol : OracleProtocolSpec) (StmtIn : Type)
    (WitOut : OracleTranscript protocol → Type) where
  /-- The input statement and input oracle data. -/
  stmt : StmtIn
  /-- The completed transcript, including the oracle messages. -/
  tr : OracleTranscript protocol
  /-- The prover's output witness passed to the extractor. -/
  out : WitOut tr

section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtIn WitIn Kind : Type} {WitOut : Transcript protocol → Type}

/-- The program gives the extractor's result at every input, including arbitrary logs. -/
def StraightLine.UniformlyRealizedBy (E : StraightLine ambient protocol StmtIn WitIn WitOut)
    (A : Access (PlainInput ambient protocol StmtIn WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) : Prop :=
  ∀ stmt tr out lp lv, (E stmt tr out lp lv).run = pure (A.run code ⟨stmt, tr, out, lp, lv⟩)

/-- A program indexed by the statement and transcript, with only the output witness
as its view, forces the extractor to give the same answer on all log pairs. This holds
for every cost type and requires no budget. -/
theorem StraightLine.RealizedBy.run_eq_empty_logs {ω : Type}
    {E : StraightLine ambient protocol StmtIn WitIn WitOut}
    {P : StraightLineProgram plainRoles protocol StmtIn WitIn WitOut ω} (h : E.RealizedBy P)
    (stmt : StmtIn) (tr : Transcript protocol) (out : WitOut tr) (lp lv : QueryLog ambient) :
    (E stmt tr out lp lv).run = (E stmt tr out [] []).run :=
  (h stmt tr out lp lv).trans (h stmt tr out [] []).symm

/-- Fix the statement and transcript and supply empty logs to the handler. -/
def Access.plainProgram (A : Access (PlainInput ambient protocol StmtIn WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    StraightLineProgram plainRoles protocol StmtIn WitIn WitOut (Kind → ℕ) :=
  fun stmt tr => (A.measured code).contramap fun out => ⟨stmt, tr, out, [], []⟩

end Plain

section Oracle

variable {protocol : OracleProtocolSpec} {StmtIn WitIn Kind : Type}
  {WitOut : OracleTranscript protocol → Type}

/-- The program gives the oracle extractor's result at every input. -/
def OracleStraightLine.UniformlyRealizedBy (E : OracleStraightLine protocol StmtIn WitIn WitOut)
    (A : Access (OracleInput protocol StmtIn WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) : Prop :=
  ∀ stmt tr out, (E stmt tr out).run = pure (A.run code ⟨stmt, tr, out⟩)

/-- Fix the statement and transcript in the handler of an oracle extractor. -/
def Access.oracleProgram (A : Access (OracleInput protocol StmtIn WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    StraightLineProgram oracleRoles protocol StmtIn WitIn WitOut (Kind → ℕ) :=
  fun stmt tr => (A.measured code).contramap fun out => ⟨stmt, tr, out⟩

end Oracle
end Extractor

section Plain

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : ProtocolSpec} {StmtIn WitIn StmtOut DecodedWit Kind : Type}
  {ProverOut WitOut : Transcript protocol → Type}

/-- Non-adaptive knowledge soundness with one program and one budget for all inputs. The
extractor may read both query logs through operations of `A`. -/
def Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResources
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut) (ε : ℝ≥0∞)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  V.nonAdaptiveKnowledgeSoundnessWith oracle inputRelation outputRelation D E ε embedding lawful
      injective ∧
    E.UniformlyRealizedBy A code ∧ A.CostAtMost code budget

/-- Specializing the program at the statement and transcript preserves the game and budget
exactly when the extractor ignores the query logs. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResources.measured_iff
    {V : Verifier verifierSpec protocol StmtIn StmtOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit}
    {E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut} {ε : ℝ≥0∞}
    {A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn WitOut) Kind}
    {code : FreeM A.ops (Option WitIn)} {budget : Kind → ℕ}
    {embedding : verifierSpec ⊂ₒ ambient}
    {lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding}
    {injective : Function.Injective embedding.onQuery}
    (h : V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle inputRelation outputRelation D
      E ε A code budget embedding lawful injective) :
    V.nonAdaptiveKnowledgeSoundnessWithResources oracle inputRelation outputRelation D E ε
      (A.plainProgram code) (fun _ _ => budget) embedding lawful injective ↔
    ∀ stmt tr out lp lv, (E stmt tr out lp lv).run = (E stmt tr out [] []).run := by
  refine ⟨fun hm => hm.2.1.run_eq_empty_logs, fun hlog => ?_⟩
  exact ⟨h.1, fun stmt tr out lp lv => (hlog stmt tr out lp lv).trans (h.2.1 stmt tr out [] []),
    fun _ _ => h.2.2.measured.contramap _⟩

end Plain

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn WitIn StmtOut DecodedWit Kind : Type}
  {inputOracles outputOracles : OracleBundle}
  {ProverOut WitOut : OracleTranscript protocol → Type}

/-- Non-adaptive knowledge soundness of an oracle verifier with one program and one budget
across all statements, oracle data, transcripts and output witnesses. -/
def nonAdaptiveKnowledgeSoundnessWithUniformResources
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (ε : ℝ≥0∞)
    (A : Extractor.Access
      (Extractor.OracleInput protocol (StmtIn × inputOracles.Data) WitOut) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWith oracle inputRelation outputRelation D E ε ∧
    E.UniformlyRealizedBy A code ∧ A.CostAtMost code budget

/-- The same extractor and budget also meet the statement- and transcript-indexed contract. -/
theorem nonAdaptiveKnowledgeSoundnessWithUniformResources.toMeasured
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (Output StmtOut outputOracles × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (Output StmtOut outputOracles) DecodedWit}
    {E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut}
    {ε : ℝ≥0∞}
    {A : Extractor.Access
      (Extractor.OracleInput protocol (StmtIn × inputOracles.Data) WitOut) Kind}
    {code : FreeM A.ops (Option WitIn)} {budget : Kind → ℕ}
    (h : V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle inputRelation outputRelation D
      E ε A code budget) :
    V.nonAdaptiveKnowledgeSoundnessWithResources oracle inputRelation outputRelation D E ε
      (A.oracleProgram code) (fun _ _ => budget) :=
  ⟨h.1, h.2.1, fun _ _ => h.2.2.measured.contramap _⟩

end OracleVerifier
end Interactive
