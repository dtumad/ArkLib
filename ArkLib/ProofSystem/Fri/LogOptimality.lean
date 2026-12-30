/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.ReadOptimality
public import ArkLib.ProofSystem.Fri.UniformFiatShamir

/-!
# The price of preserving the native extractor on compiler logs

A uniform implementation of a log extractor whose translation to state restoration
is the native FRI extractor also implements native straight-line extraction. Its
behavior on malformed logs is forced by the read interface. Every history obtained
from such a log also occurs on a source transcript. A request for a challenge returns
only the projected field element, so the code cannot inspect the key or require
the query vector.

The lower bound applies to this fixed read interface and this choice of source
extractor, on all transcripts. It makes no claim about extractors which meet the
knowledge bound with a different output function.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri.FoldLog

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp OracleSpec
open PFunctor FreeM Extraction

variable {F : Type} [Field F] [DecidableEq F] {n k l : ℕ}
  (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n)
  (d : ℕ+)

local notation "Stmt" => ((Fin 0 → F) × OracleBundle.Data (OracleSlot.bundle (historySlot F 0)))
local notation "nativeSpec" => friProtocolSpec F n k l
local notation "compiled" => ProtocolSpec.narg (Path (OracleProtocolSpec.toPlain nativeSpec))
local notation "World" =>
  (([]ₒ : OracleSpec PEmpty) + keyedChallengeSpec Stmt (OracleProtocolSpec.toPlain nativeSpec))
local notation "Native" => RunInput F n k l (fun _ => Unit)

variable {WitOut : Transcript (ProtocolSpec.narg (PFunctor.FreeM.Path
  (OracleProtocolSpec.toPlain (friProtocolSpec F n k l)))) → Type}

/-- The proof and log associated with a native transcript. The base oracle has no
queries. We pick the empty prover log, since the source extractor ignores it. -/
def compiledInput (out : ∀ t, WitOut t) (x : Native) :
    Extractor.PlainInput World compiled Stmt WitOut :=
  let tr := (nativeSpec).toPlainTranscript x.tr
  ⟨x.stmt, ⟨tr.path, ()⟩, out _, [], FiatShamir.verifierLog x.stmt ⟨tr, rfl⟩ []⟩

/-- All replies, including those of the local arithmetic, agree on the two inputs. -/
theorem answer_compiledInput (out : ∀ t, WitOut t) (x : Native) :
    (interface ω s hs d l).answer (compiledInput out x) =
      (Extraction.interface ω s hs d (l := l) (fun _ => Unit)).answer x := by
  let A := Extraction.historyInterface ω s hs d
  let tr := (nativeSpec).toPlainTranscript x.tr
  change A.answer (history x.stmt tr.path (FiatShamir.verifierLog x.stmt ⟨tr, rfl⟩ [])) =
    A.answer (extractionHistory s x.stmt x.tr)
  rw [history_verifierLog s]
  exact congrArg (fun t => A.answer (extractionHistory s x.stmt t))
    ((nativeSpec).ofPlainTranscript_toPlainTranscript x.tr)

/-- For the fixed program it suffices to check the thirteen counters on reconstructed
compiler logs. Even paths followed on malformed logs are reached on those inputs.
No sampling or acceptance restriction is imposed on the source transcript. -/
theorem costAtMost_iff_compiler_runs (out : ∀ t, WitOut t) (b : Cost) :
    (interface ω s hs d l (WitOut := WitOut)).CostAtMost (program ω s hs d) b ↔
      ∀ x : Native,
        ((interface ω s hs d l).runWithCost (program ω s hs d) (compiledInput out x)).2 ≤ b := by
  refine ((interface ω s hs d l).contramap (compiledInput out)).costAtMost_iff_forall_runWithCost
    (code := program ω s hs d) ?_ b
  intro p
  obtain ⟨x, hx⟩ := Extraction.exists_input_program ω s hs d
    (WitOut := fun _ => Unit) (l := l) (fun _ => inferInstance) p
  refine ⟨x, ?_⟩
  change Path.ofHandler ((interface ω s hs d l).answer (compiledInput out x))
    (program ω s hs d) = p
  rw [answer_compiledInput]
  exact hx

section

variable {ω s hs d} {θ δ : ℝ}
  {E : Extractor.StraightLine
    (([]ₒ : OracleSpec PEmpty) + keyedChallengeSpec ((Fin 0 → F) × (historySlot F 0).bundle.Data)
      (friProtocolSpec F n k l).toPlain)
    (ProtocolSpec.narg (PFunctor.FreeM.Path (friProtocolSpec F n k l).toPlain))
    ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) WitOut}
  {code : FreeM (interface ω s hs d l (WitOut := WitOut)).ops (Option (CPolynomial F))}

/-- A correct log implementation realizes native extraction when its input operations
are served from the source transcript. -/
theorem uniformlyRealizedBy_native (out : ∀ t, WitOut t)
    (h : E.UniformlyRealizedBy (interface ω s hs d l) code)
    (source : E.toSR = friSRExtractor ω s hs d l θ δ (WitOut := fun _ p => WitOut ⟨p, ()⟩)) :
    (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (Extraction.interface ω s hs d (fun _ => Unit)) code := by
  intro stmt tr u
  let x : Native := ⟨stmt, tr, u⟩
  let t := (nativeSpec).toPlainTranscript tr
  let view : TranscriptAt plainRoles (nativeSpec).toPlain t.path := ⟨t, rfl⟩
  let z := compiledInput out x
  have eq : (E.toSR.extract stmt t.path view z.out [] []).run =
      pure ((interface ω s hs d l).run code z) := h _ _ _ _ _
  have correct :
      ((extractor ω s hs d l).toSR.extract stmt t.path view z.out [] []).run =
        pure ((interface ω s hs d l).run (program ω s hs d) z) :=
    uniformlyRealizedBy ω s hs d l _ _ _ _ _
  rw [source, ← extractor_toSR ω s hs d l θ δ, correct, OracleComp.pure_inj] at eq
  rw [friStraightLineExtractor_uniformlyRealizedBy]
  unfold Extractor.Access.run at eq
  dsimp only [z] at eq
  rw [answer_compiledInput] at eq
  exact congrArg pure eq

/-- The logs made from source transcripts determine the extractor even on malformed
logs. Every decoded history occurs on a source transcript. A program receiving just
those replies has the same behavior on the original and the reconstructed inputs. -/
theorem eq_extractor (out : ∀ t, WitOut t)
    (h : E.UniformlyRealizedBy (interface ω s hs d l) code)
    (source : E.toSR = friSRExtractor ω s hs d l θ δ (WitOut := fun _ p => WitOut ⟨p, ()⟩)) :
    E = extractor ω s hs d l := by
  funext stmt tr u lp lv
  let y := history stmt tr.1 lv
  have eq := (Extraction.uniformlyRealizedBy_iff_run_history (fun _ => inferInstance)).mp
    (uniformlyRealizedBy_native out h source) y
  change (E stmt tr u lp lv).run = pure (some (guardedExtract ω s hs d y))
  rw [h]
  exact congrArg (fun r => (pure r : OracleComp (unifSpec + World) _)) eq

/-- On the log of one accepting source transcript, the program visits every read
address. This includes every fold challenge and excludes the query vector. -/
theorem exists_accepting_forall_mem_positions (out : ∀ t, WitOut t)
    (h : E.UniformlyRealizedBy (interface ω s hs d l) code)
    (source : E.toSR = friSRExtractor ω s hs d l θ δ (WitOut := fun _ p => WitOut ⟨p, ()⟩)) :
    ∃ x : Native,
      (oracleVerifier (fri ω s hs d l)).validAcceptance x.stmt x.tr Set.univ ∧
      (extractionHistory s x.stmt x.tr).1.2 = 1 ∧
      guardedExtract ω s hs d (extractionHistory s x.stmt x.tr) ≠ 0 ∧
      ∀ r : Request n s d, Sum.inl r ∈ Path.positions code (Path.ofHandler
        ((interface ω s hs d l).answer (compiledInput out x)) code) := by
  obtain ⟨x, acc, terminal, ne, all⟩ := Extraction.exists_accepting_forall_mem_positions ω s hs d
    (WitOut := fun _ => Unit) (fun _ => inferInstance) (uniformlyRealizedBy_native out h source)
  refine ⟨x, acc, terminal, ne, ?_⟩
  rw [answer_compiledInput]
  exact all

end

/-- At this interface a log extractor that preserves native extraction can meet a
read budget precisely when it is the field projection and the budget covers a
visit to every read address. Prices need only be nonnegative. Local operations
receive price zero here. The same program also meets the arithmetic upper bound. -/
theorem readBudget_iff (inh : ∀ t, Nonempty (WitOut t)) (θ δ : ℝ)
    (E : Extractor.StraightLine World compiled Stmt (CPolynomial F) WitOut)
    {C : Type*} [AddCommMonoid C] [Preorder C] [CanonicallyOrderedAdd C]
    (price : Request n s d → C) (B : C) :
    E.toSR = friSRExtractor ω s hs d l θ δ (WitOut := fun _ p => WitOut ⟨p, ()⟩) ∧
    (∃ code : FreeM (interface ω s hs d l (WitOut := WitOut)).ops (Option (CPolynomial F)),
      E.UniformlyRealizedBy (interface ω s hs d l) code ∧
      WorstCaseCostBound (spec := (interface ω s hs d l (WitOut := WitOut)).ops.B)
        code (Sum.elim price (fun _ => 0)) B) ↔
      E = extractor ω s hs d l ∧ ∑ r, price r ≤ B := by
  constructor
  · rintro ⟨source, code, h, hb⟩
    let out := fun t => Classical.choice (inh t)
    refine ⟨eq_extractor out h source, ?_⟩
    exact (Extraction.readBudget_iff ω s hs d (WitOut := fun _ => Unit) (l := l)
      (fun _ => inferInstance) θ δ price B).mp
        ⟨code, uniformlyRealizedBy_native out h source, hb⟩
  · rintro ⟨rfl, bound⟩
    exact ⟨extractor_toSR ω s hs d l θ δ, program ω s hs d, uniformlyRealizedBy ω s hs d l,
      fun p => (price_program_le ω s hs d price p).trans bound⟩

end Fri.FoldLog
