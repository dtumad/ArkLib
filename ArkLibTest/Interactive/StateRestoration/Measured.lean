/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.FiatShamir.IndexedLog
import VCVio.OracleComp.QueryTracking.MeasuredProgram

/-! Execution tests for the measured Fiat–Shamir extractor program.

The protocol sends a Boolean, draws one Boolean challenge and sends a second Boolean. The reading
program reads the one challenge on the path from the verifier's log at one unit per read. The
tests run it on a log with the entry, on an empty log and on a log whose only entry is at the
challenge node of the other first message. They also run the extractor program of a free SR
program that returns the output witness.

Even with the log length given in advance, any reader that implements first-match
lookup on every consistent log of this length must sometimes inspect all its cells.
Reading by index can reject this log at the first cell.

Parts of this file were produced with Codex.
-/

namespace Interactive.Tests.SRMeasured

open PFunctor FreeM OracleSpec OracleComp

private abbrev protocolSpec : ProtocolSpec :=
  .message Bool fun _ => .challenge Bool (.message Bool fun _ => .done)

private instance : DecidableEq (ChallengeNode plainRoles protocolSpec) := by
  letI : DecidableEq (Node protocolSpec) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((m : Bool) ×
      (PUnit ⊕ ((_ : Unit) × (PUnit ⊕ ((_ : Bool) × PEmpty)))))))
  infer_instance

private abbrev worldSpec : OracleSpec Unit := fun _ => Bool

private abbrev World := worldSpec + keyedChallengeSpec Unit protocolSpec

/-- The path that sends `true`, draws the challenge and sends `false`. -/
private def path : Path protocolSpec := ⟨true, (), false, ⟨⟩⟩

/-- The challenge node after the first message `first`. -/
private def node (first : Bool) : ChallengeNode plainRoles protocolSpec :=
  ⟨.inr ⟨first, .inl ⟨⟩⟩, rfl⟩

/-- A verifier log whose one entry records the challenge `true` at the node after `first`. -/
private def logAt (first : Bool) : QueryLog World :=
  [⟨.inr ((), node first), (true : Bool)⟩]

/-- Runs a measured program with its answers and records its additive cost. -/
private def recorded {A B : Type} (program : MeasuredProgram A B Nat) (input : A) : B × Nat :=
  (simulateQ ((program.queryImpl (program.view input)).withAddCost program.cost)
    (program.program (program.view input))).runAdd.run

/-- Whether the reading program finds the view, and the number of reads it charges. -/
private def readOutcome (log : QueryLog World) : Bool × Nat :=
  let r := recorded (FiatShamir.viewProgram (ambient := worldSpec) (WitOut := fun _ => Unit)
    (1 : Nat) () path) ((), [], log)
  (r.1.isSome, r.2)

/-- info: (true, 1) -/
#guard_msgs in
#eval readOutcome (logAt true)

/-- info: (false, 1) -/
#guard_msgs in
#eval readOutcome []

/-- info: (false, 1) -/
#guard_msgs in
#eval readOutcome (logAt false)

/-- The extractor program of a free SR program that returns the output witness. -/
private def extractorProgram :
    Extractor.StraightLine.LogProgram World (ProtocolSpec.narg (Path protocolSpec)) Unit Bool
      (fun _ => Bool) Nat :=
  FiatShamir.extractorProgram (1 : Nat) fun _ _ _ => MeasuredProgram.ofFun fun x => some x.1

/-- info: (some true, 1) -/
#guard_msgs in
#eval recorded (extractorProgram () ⟨path, ()⟩) (true, [], logAt true)

/-- info: (none, 1) -/
#guard_msgs in
#eval recorded (extractorProgram () ⟨path, ()⟩) (true, [], [])

/-- Charge one unit for every cell addressed, including a missing cell. -/
private def indexedOutcome (log : QueryLog World) : Bool × Nat :=
  let r := recorded (FiatShamir.indexedViewProgram (ambient := worldSpec)
    (WitOut := fun _ => Unit) (1 : Nat) () path) ((), [], log)
  (r.1.isSome, r.2)

/-- A misplaced challenge with the right key. -/
private def late : QueryLog World := ⟨.inl (), (true : Bool)⟩ :: logAt false ++ logAt true

-- Searching by key succeeds here. Reading by index rejects the first cell.
/-- info: [(true, 1), (false, 1), (false, 1)] -/
#guard_msgs in
#eval [readOutcome late, indexedOutcome late, indexedOutcome (logAt false ++ logAt true)]

/-- info: [(true, 1), (false, 1)] -/
#guard_msgs in
#eval [indexedOutcome (logAt true), indexedOutcome []]

-- Even a contrary reply to the same key after the prefix leaves both results intact.
/-- info: (some true, some true) -/
#guard_msgs in
#eval
  let log : QueryLog World := logAt true ++ [⟨.inr ((), node true), (false : Bool)⟩]
  ((FiatShamir.completeIndexed () path log).map fun v => v.val.2.1,
    (completeFromLog () path log).map fun v => v.val.2.1)

private def indexedExtractor :
    Extractor.StraightLine.LogProgram World (ProtocolSpec.narg (Path protocolSpec)) Unit Bool
      (fun _ => Bool) Nat :=
  FiatShamir.indexedExtractorProgram (1 : Nat) fun _ _ _ =>
    MeasuredProgram.ofFun fun x => some x.1

/-- info: [(some true, 1), (none, 1)] -/
#guard_msgs in
#eval [recorded (indexedExtractor () ⟨path, ()⟩) (true, [], logAt true),
  recorded (indexedExtractor () ⟨path, ()⟩) (true, [], late)]

/-! ## A keyed read can require arbitrarily many cell probes -/

private def other : Sigma World := ⟨.inl (), (true : Bool)⟩

private def missing (n : ℕ) : QueryLog World := List.replicate n other

private def hit : Sigma World := ⟨.inr ((), node true), (true : Bool)⟩

private def challengeBit (log : QueryLog World) : Option Bool :=
  (completeFromLog () path log).map fun view => view.val.2.1

private theorem skip_other (n : ℕ) (log : QueryLog World) :
    challengeBit (List.replicate n other ++ log) = challengeBit log := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

-- Every key has a unique reply, even in the presence of repeated ambient queries.
private theorem consistent {log : QueryLog World} (h : ∀ e ∈ log, e = other ∨ e = hit) :
    log.Consistent := by
  intro a ha b hb eq
  rcases h a ha with rfl | rfl <;> rcases h b hb with rfl | rfl <;> first | rfl | cases eq

private theorem only_other (n : ℕ) (e : Sigma World) (he : e ∈ missing n) : e = other :=
  (List.mem_replicate.mp he).2

private theorem overwrite (n i : ℕ) (hi : i < n) :
    challengeBit ((missing n).set i hit) = some true := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left (show i < (missing n).length by
    rw [missing, List.length_replicate]; exact hi), missing, List.take_replicate, skip_other]
  rfl

private abbrev Reader := FreeM (FiatShamir.cellInterface World) (Option Bool)

private def correctAt (n : ℕ) (reader : Reader) : Prop :=
  ∀ log : QueryLog World, log.length = n → log.Consistent →
    FreeM.output reader (Path.ofHandler (fun i : ℕ => log[i]?) reader) = challengeBit log

-- A public length suffices. Read each cell, then perform the keyed lookup.
private def collect (i : ℕ) : ℕ → (QueryLog World → Option Bool) → Reader
  | 0, finish => .pure (finish [])
  | n + 1, finish => .liftBind i fun cell =>
      collect (i + 1) n fun rest => finish (cell.toList ++ rest)

private theorem collect_spec (n i : ℕ) (finish : QueryLog World → Option Bool)
    (log : QueryLog World) :
    let code := collect i n finish
    let p := Path.ofHandler (fun j : ℕ => log[j]?) code
    FreeM.output code p = finish ((log.drop i).take n) ∧ (Path.positions code p).length = n := by
  induction n generalizing i finish with
  | zero => simp [collect]
  | succ n ih =>
    have step := ih (i + 1) (fun rest => finish (log[i]?.toList ++ rest))
    simp only [collect, Path.ofHandler, FreeM.output, Path.positions]
    refine ⟨step.1.trans (congrArg finish ?_), congrArg Nat.succ step.2⟩
    rw [← List.head?_drop, ← List.tail_drop]
    cases log.drop i with
    | nil => simp only [List.head?_nil, Option.toList_none, List.tail_nil, List.take_nil]; rfl
    | cons => rfl

-- Even an implementation specialized to one public length and consistent logs
-- must inspect every cell on the input with no matching key.
example (n : ℕ) :
    (∃ reader, correctAt n reader ∧ ∀ log : QueryLog World,
      (Path.positions reader (Path.ofHandler (fun i : ℕ => log[i]?) reader)).length = n) ∧
    ∀ reader, correctAt n reader →
      n ≤ (Path.positions reader
        (Path.ofHandler (fun i : ℕ => (missing n)[i]?) reader)).length := by
  constructor
  · refine ⟨collect 0 n challengeBit, ?_, fun log => (collect_spec _ _ _ log).2⟩
    intro log hl _
    exact (collect_spec n 0 challengeBit log).1.trans
      (congrArg challengeBit (by rw [List.drop_zero, ← hl, List.take_length]))
  intro reader correct
  have hlen : (missing n).length = n := List.length_replicate
  have same : challengeBit (missing n) = none := by
    simpa only [missing, List.append_nil] using
      (skip_other n []).trans (show challengeBit [] = none by rfl)
  refine (List.length_range (n := n)).symm.le.trans (List.nodup_range.length_le_of_subset ?_)
  intro i hi
  by_contra miss
  have change := overwrite n i (List.mem_range.mp hi)
  have ok : QueryLog.Consistent (spec := World) ((missing n).set i hit) :=
    consistent fun e he => (List.mem_or_eq_of_mem_set he).imp_left (only_other n e)
  rw [← correct _ hlen (consistent fun e he => .inl (only_other n e he))] at same
  rw [← correct _ (by rw [List.length_set, hlen]) ok] at change
  rw [Path.ofHandler_eq_of_agree_positions (fun i : ℕ => (missing n)[i]?) _ reader ?_] at change
  · rw [same] at change
    contradiction
  · intro j hj
    exact List.getElem?_set_ne (i := i) (j := j) fun eq => miss (eq ▸ hj)

/-! ## Recovery when the reader knows the messages and the decision log -/

-- The one Boolean challenge forces one read, even when the decision log is empty.
example (budget : ℕ) :
    (∃ code : FreeM (FiatShamir.cellInterface World)
        (Option (TranscriptAt plainRoles protocolSpec path)),
      (∀ v : TranscriptAt plainRoles protocolSpec path,
        code.output (Path.ofHandler
          (fun i : ℕ => (FiatShamir.verifierLog () v ([] : QueryLog worldSpec))[i]?) code) =
          some v) ∧
      ∀ p : Path code, Path.length code p ≤ budget) ↔ 1 ≤ budget := by
  let view : TranscriptAt plainRoles protocolSpec path := ⟨⟨true, true, false, ⟨⟩⟩, rfl⟩
  have varies : ∀ e ∈ view.val.challengeEntries,
      Nontrivial (challengeSpec plainRoles protocolSpec e.1) := by
    intro e he
    change e ∈ [(⟨node true, (true : Bool)⟩ : Sigma (challengeSpec plainRoles protocolSpec))] at he
    obtain rfl := List.mem_singleton.mp he
    exact inferInstanceAs (Nontrivial Bool)
  rw [FiatShamir.verifierLog_budget_iff () view _ varies]
  have count := view.val.length_challengeEntries
  rw [view.property] at count
  rw [← count]
  rfl

private abbrev unitProtocol : ProtocolSpec := .challenge Unit .done
private def unitPath : Path unitProtocol := ⟨(), ⟨⟩⟩
private def unitView : TranscriptAt plainRoles unitProtocol unitPath := ⟨⟨(), ⟨⟩⟩, rfl⟩

-- The Unit challenge still occupies one cell. A pure program works on all these logs.
example :
    let code : FreeM (FiatShamir.cellInterface
        (worldSpec + keyedChallengeSpec Unit unitProtocol))
        (Option (TranscriptAt plainRoles unitProtocol unitPath)) := pure (some unitView)
    unitView.val.challengeEntries.length = 1 ∧
      (∀ (v : TranscriptAt plainRoles unitProtocol unitPath) (log : QueryLog worldSpec),
        code.output (Path.ofHandler
          (fun i : ℕ => (FiatShamir.verifierLog () v log)[i]?) code) = some v) ∧
      ∀ p : Path code, Path.length code p = 0 := by
  refine ⟨rfl, ?_, fun _ => rfl⟩
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, _⟩ _
  rfl

end Interactive.Tests.SRMeasured
