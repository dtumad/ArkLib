/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
import ArkLib.Interactive.Choreo.TranscriptSupport
import ArkLibTest.Interactive.Oracle.LoggedExecution

/-!
# A recorded send and an independent draw

The prescribed transcript sends a public bit and a scalar oracle, with a false challenge
in between. A deterministic handler draws true. The prover sends both recorded messages
and outputs the bit it actually received. Uniform draws also allow the prescribed transcript.
-/

open Interactive OracleComp
open Interactive.Choreo Interactive.LoggedExecutionTests

namespace Interactive.TranscriptSupportTests

local instance : HasUniformChallenges mixed :=
  ⟨.message Bool fun _ => .challenge Bool (.oracle Nat OracleInterface.instDefault .done)⟩

private def target : OracleTranscript mixed := ⟨true, false, (23 : ℕ), ⟨⟩⟩

private def reply (tr : OracleTranscript mixed) : Bool := tr.2.1

private def outcome :=
  runImport ((digits mixedChallenges).run (mixedVerifier.run () seven
    (OracleProverStrategy.ofTranscript mixed target (Out := fun _ => Bool) reply)))

run_cmd do
  let ⟨tr, bit, verdict⟩ := outcome.output
  unless tr.1 && tr.2.1 && (show Nat from tr.2.2.1) == 23 && bit &&
      verdict.map Prod.fst == some [23] do
    throwError "the prover must send the recorded scalar and return the drawn challenge"

example : ∃ prover : OracleProverStrategy unifSpec mixed (fun _ => Bool),
    0 < Pr{let obs ← ((StatefulOracle.ofStateless ⟨uniformDraw mixed⟩).experiment
      (mixedVerifier.run () seven prover))}[∃ y : OracleVerifier.Output (List Nat) inputs,
        y.1 = [23] ∧ obs = ⟨target, false, some y⟩] := by
  apply (mixedVerifier.validAcceptance_iff_prEvent_pos ((), seven) target
    (Out := fun _ => Bool) reply {y | y.1 = [23]}).mp
  exact ⟨([23], seven), by kernel_rfl, rfl⟩

example : ¬ ∃ prover : OracleProverStrategy unifSpec mixed (fun _ => Bool),
    0 < Pr{let obs ← ((StatefulOracle.ofStateless ⟨uniformDraw mixed⟩).experiment
      (mixedVerifier.run () seven prover))}[∃ y : OracleVerifier.Output (List Nat) inputs,
        y.1 = [24] ∧ obs = ⟨target, false, some y⟩] := by
  intro h
  obtain ⟨y, e, bad⟩ := (mixedVerifier.validAcceptance_iff_prEvent_pos ((), seven) target
    (Out := fun _ => Bool) reply {y | y.1 = [24]}).mpr h
  have accepted : mixedVerifier.decisionOn ((), seven) target = some ([23], seven) := by kernel_rfl
  have := Option.some.inj (e.symm.trans accepted)
  rw [this] at bad
  exact absurd bad (by decide)

#print axioms Interactive.OracleVerifier.mem_support_run_ofTranscript
#print axioms Interactive.OracleVerifier.validAcceptance_iff_prEvent_pos

end Interactive.TranscriptSupportTests
