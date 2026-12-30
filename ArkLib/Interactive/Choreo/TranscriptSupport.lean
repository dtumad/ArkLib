/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Security.Soundness
import VCVio.OracleComp.SimSemantics.SimulateQ.Support

/-!
# Which transcripts can occur under uniform challenges?

For every oracle protocol, a prover can send the messages of a prescribed transcript
without knowing which challenges the verifier will draw. The continuation of a challenge
node has the same protocol for every answer. If each challenge has full support, the
prescribed transcript is therefore possible. Its probability can still be small.

`OracleVerifier.mem_support_run_ofTranscript` includes the decision that the verifier
makes on the given transcript. It applies to accepting and rejecting transcripts.
`OracleVerifier.validAcceptance_iff_prEvent_pos` characterizes acceptance in an output
language by a positive-probability event under some prover. The prover can depend on
the desired transcript. It cannot select the challenges.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace OracleProverStrategy

/-- Send the recorded messages, ignore the challenges and compute the terminal output
from the transcript that actually occurred. -/
def ofTranscript : (p : OracleProtocolSpec) → (tr : OracleTranscript p) →
    {Out : OracleTranscript p → Type} → ((t : OracleTranscript p) → Out t) →
    OracleProverStrategy unifSpec p Out
  | .pure ⟨⟩, _, _, out => pure (out ⟨⟩)
  | .liftBind (.message _) next, ⟨x, tr⟩, _, out =>
    pure ⟨x, ofTranscript (next x) tr (fun t => out ⟨x, t⟩)⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩, _, out =>
    pure ⟨x, ofTranscript (next ⟨⟩) tr (fun t => out ⟨x, t⟩)⟩
  | .liftBind (.challenge _) next, ⟨_, tr⟩, _, out =>
    pure fun c => ofTranscript (next ⟨⟩) tr (fun t => out ⟨c, t⟩)

private theorem support_bind_ofTranscript {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl unifSpec (OracleComp spec)) {β : Type} :
    (p : OracleProtocolSpec) → (tr : OracleTranscript p) →
    {Out : OracleTranscript p → Type} → (out : (t : OracleTranscript p) → Out t) →
    (draw : (c : ChallengeNode oracleRoles p) → OracleComp spec (challengeSpec oracleRoles p c)) →
    (∀ c, support (draw c) = Set.univ) →
    (g : ((t : OracleTranscript p) × Out t × Unit) → OracleComp spec β) →
    support (g ⟨tr, out tr, ()⟩) ⊆ support (Interaction.TwoParty.Lens.run p
      ((ofTranscript p tr out).simulate impl) (sampler oracleRoles p draw) >>= g)
  | .pure ⟨⟩, ⟨⟩, _, out, draw, _, g => by
    simp only [ofTranscript, Generic.ProverStrategy.simulate_done, simulateQ_pure]
    erw [run_done]
    simp [sampler, samplerEnd, PureEnd.toStrategy, PureEnd.mapOutput]
  | .liftBind (.message X) next, ⟨x, tr⟩, _, out, draw, hd, g => by
    erw [run_sampler_sender (roles := oracleRoles) (a := .message X) (next := next) rfl,
      cast_eq]
    rw [ofTranscript, Generic.ProverStrategy.simulate_node]
    exact support_bind_ofTranscript impl (next x) tr (fun t => out ⟨x, t⟩)
      (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩) (fun _ => hd _)
      (fun r => g ⟨⟨x, r.1⟩, r.2.1, r.2.2⟩)
  | .liftBind (.oracle X I) next, ⟨x, tr⟩, _, out, draw, hd, g => by
    erw [run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := next) rfl,
      cast_eq]
    rw [ofTranscript, Generic.ProverStrategy.simulate_node]
    exact support_bind_ofTranscript impl (next ⟨⟩) tr (fun t => out ⟨x, t⟩)
      (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) (fun _ => hd _)
      (fun r => g ⟨⟨x, r.1⟩, r.2.1, r.2.2⟩)
  | .liftBind (.challenge C) next, ⟨x, tr⟩, _, out, draw, hd, g => by
    erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge C) (next := next) rfl,
      cast_eq]
    rw [ofTranscript, Generic.ProverStrategy.simulate_node]
    erw [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
    intro y hy
    refine (mem_support_bind_iff _ _ _).2 ⟨x, ?_, ?_⟩
    · rw [hd]
      exact Set.mem_univ _
    · exact support_bind_ofTranscript impl (next ⟨⟩) tr (fun t => out ⟨x, t⟩)
        (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) (fun _ => hd _)
        (fun r => g ⟨⟨x, r.1⟩, r.2.1, r.2.2⟩) hy

end OracleProverStrategy

/-- Uniform challenges and the prover's private coins both give every possible answer.
Simulating the sampler therefore leaves the support unchanged. -/
theorem Choreo.support_experiment_uniformDraw {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {α : Type}
    (c : OracleComp (unifSpec + challengeSpec oracleRoles p) α) :
    support ((StatefulOracle.ofStateless ⟨Choreo.uniformDraw p⟩).experiment c) = support c := by
  rw [experiment_ofStateless]
  apply support_simulateQ_of_support_eq_univ
  rintro (q | q)
  · exact support_query _
  · exact support_uniformSample (challengeSpec oracleRoles p q)

open Choreo

namespace OracleVerifier

variable {p : OracleProtocolSpec} [HasUniformChallenges p]
  {StmtIn StmtOut : Type} {I O : OracleBundle} (V : OracleVerifier p StmtIn StmtOut I O)
  (stmt : StmtIn × I.Data) (tr : OracleTranscript p) {Out : OracleTranscript p → Type}
  (out : (t : OracleTranscript p) → Out t)

/-- Sending the messages of `tr` can produce `tr`, the specified terminal output and
the verifier's exact decision on that transcript. -/
theorem mem_support_run_ofTranscript :
    ⟨tr, out tr, V.decisionOn stmt tr⟩ ∈
      support ((StatefulOracle.ofStateless ⟨uniformDraw p⟩).experiment
        (V.run stmt.1 stmt.2 (OracleProverStrategy.ofTranscript p tr out))) := by
  rw [support_experiment_uniformDraw, run_eq]
  refine OracleProverStrategy.support_bind_ofTranscript _ p tr out _ ?_ _ ?_
  · exact fun _ => support_query _
  · exact (mem_support_pure_iff _ _).2 rfl

/-- A transcript is valid and accepting exactly when some prover can produce it and
the prescribed output with positive probability of acceptance into the language.
A section `out` supplies terminal values even when different challenges occur. -/
theorem validAcceptance_iff_prEvent_pos (L : Set (Output StmtOut O)) :
    V.validAcceptance stmt tr L ↔
      ∃ prover : OracleProverStrategy unifSpec p Out,
        0 < Pr{let obs ← ((StatefulOracle.ofStateless ⟨uniformDraw p⟩).experiment
          (V.run stmt.1 stmt.2 prover))}[∃ y ∈ L, obs = ⟨tr, out tr, some y⟩] := by
  constructor
  · rintro ⟨y, hy, mem⟩
    refine ⟨OracleProverStrategy.ofTranscript p tr out, (prEvent_pos_iff _ _).mpr
      ⟨_, V.mem_support_run_ofTranscript stmt tr out, y, mem, ?_⟩⟩
    rw [hy]
  · rintro ⟨prover, pos⟩
    obtain ⟨obs, h, y, mem, hit⟩ := (prEvent_pos_iff _ _).mp pos
    rw [support_experiment_uniformDraw, run_eq] at h
    simp only [mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨⟨t, v, ⟨⟩⟩, -, rfl⟩ := h
    have same : t = tr := congrArg Sigma.fst hit
    subst t
    exact ⟨y, congrArg (fun r => r.2.2) hit, mem⟩

end OracleVerifier

end Interactive
