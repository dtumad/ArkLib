/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.MeasuredFiatShamir
import Mathlib.Data.List.OfFn

/-!
# The data needed from a compiled FRI verifier log

The plain proof path contains the oracle messages and the final polynomial. The first
`k + 1` verifier queries supply the fold challenges, in order. A reader can recover
the extractor input without replaying the query round or comparing keys that contain
functions. `history_verifierLog` identifies these data on every log made by the compiler,
whether the verifier accepts or rejects.

This projection does not authenticate the log. It ignores the statement and the message
prefix in each key. A missing or non-field cell gives zero. The choice on malformed
logs determines the total function we implement, and never enters the transfer proof.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri.FoldLog

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp OracleSpec
open PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F] {n k l : ℕ}

private abbrev Projections (F : Type) (p : OracleProtocolSpec) :=
  (c : ChallengeNode oracleRoles p) → challengeSpec oracleRoles p c → F

private def foldProjection : Projections F (foldProtocolSpec F)
  | ⟨.inl _, _⟩ => id
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

private def finalProjection : Projections F (finalProtocolSpec F)
  | ⟨.inl _, _⟩ => id
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

private abbrev tailSpec (F : Type) [Field F] [DecidableEq F] (n l : ℕ) :=
  (finalProtocolSpec F).append fun _ => queryProtocolSpec n l

private def tailProjection : Projections F (tailSpec F n l) :=
  combineDraw (m := fun A => A → F) oracleRoles (finalProtocolSpec F)
    (fun _ => queryProtocolSpec n l) finalProjection (fun _ _ _ => 0)

private def project {p : OracleProtocolSpec} (read : Projections F p)
    (e : Sigma (challengeSpec plainRoles p.toPlain)) : F :=
  p.plainDraw (m := fun A => A → F) read e.1 e.2

omit [Field F] [DecidableEq F] in
private theorem map_fold {p : OracleProtocolSpec} (read : Projections F p)
    (a : F) (g : F → F) (tr : Transcript p.toPlain) :
    (Generic.Transcript.challengeEntries (roles := plainRoles) (protocol :=
      OracleProtocolSpec.toPlain ((foldProtocolSpec F).append fun _ => p)) ⟨a, ⟨g, tr⟩⟩).map
        (project (combineDraw (m := fun A => A → F) oracleRoles (foldProtocolSpec F)
          (fun _ => p) foldProjection fun _ => read)) =
      a :: tr.challengeEntries.map (project read) := by
  let message := ChallengeNode.liftEntry (roles := plainRoles) (a := .message (F → F))
    (next := fun _ => p.toPlain) g
  let coin := ChallengeNode.liftEntry (roles := plainRoles) (a := .challenge F)
    (next := fun _ => ProtocolSpec.message (F → F) fun _ => p.toPlain) ()
  let value := project (combineDraw (m := fun A => A → F) oracleRoles (foldProtocolSpec F)
    (fun _ => p) foldProjection fun _ => read)
  change a :: ((tr.challengeEntries.map message).map coin).map value = _
  erw [List.map_map, List.map_map]
  rfl

private abbrev folds (F : Type) [Field F] [DecidableEq F] (i : ℕ)
    (q : OracleProtocolSpec) := repeatProtocolSpec (fun _ => foldProtocolSpec F) i q

private def projections (i : ℕ) {q : OracleProtocolSpec} (read : Projections F q) :
    Projections F (folds F i q) :=
  repeatNodes (M := fun A => A → F) (p := fun _ => foldProtocolSpec F)
    i q (fun _ => foldProjection) read

/-- The word history and remaining path after the first `i` messages. -/
private def splitWords : (i : ℕ) → {q : OracleProtocolSpec} →
    (Fin 1 → F → F) → Path (OracleProtocolSpec.toPlain (folds F i q)) →
      (Fin (i + 1) → F → F) × Path q.toPlain
  | 0, _, w, path => (w, path)
  | i + 1, q, w, path =>
    let t := splitWords i (q := (foldProtocolSpec F).append fun _ => q) w path
    (Fin.snoc t.1 t.2.2.1, t.2.2.2)

private theorem ofFn_snoc {F : Type} {i : ℕ} (a : Fin i → F) (b : F) :
    List.ofFn (Fin.snoc (α := fun _ => F) a b) = List.ofFn a ++ [b] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

local notation "Stmt" => ((Fin 0 → F) × OracleBundle.Data (OracleSlot.bundle (historySlot F 0)))
local notation "spec" => friProtocolSpec F n k l

/-- Run the same induction as the verifier's loop, recording the challenges and
the messages in separate projections. -/
private theorem split_folds (s : Fin (k + 1) → ℕ+) (x : Stmt)
    (i : ℕ) (hi : i ≤ k) {q : OracleProtocolSpec} (read : Projections F q)
    (tr : OracleTranscript (folds F i q)) :
    let tail := repeatUpTail i (p := fun _ => foldProtocolSpec F) (q := q)
      (T := fun j => Fin j → F) (B := fun j => (historySlot F j).bundle)
      (W := fun _ => CPolynomial F)
      (fun j => foldRound s (j.castLE hi)) x tr
    let plain := OracleProtocolSpec.toPlainTranscript (folds F i q) tr
    let rest := q.toPlainTranscript tail.2
    splitWords i (q := q) x.2 plain.path = (tail.1.2, rest.path) ∧
      plain.challengeEntries.map (project (projections i read)) =
        List.ofFn tail.1.1 ++ rest.challengeEntries.map (project read) := by
  induction i generalizing q with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    let r := (foldProtocolSpec F).append fun _ => q
    have stepEq := ih (Nat.le_of_succ_le hi) (q := r) (combineDraw
      (m := fun A => A → F) oracleRoles (foldProtocolSpec F) (fun _ => q)
      foldProjection (fun _ => read)) tr
    dsimp only
    rw [repeatUpTail, splitWords, projections, repeatNodes]
    have one := stepEq.1
    have two := stepEq.2
    erw [one, two]
    dsimp only [r, Fin.castLE, Fin.castSucc]
    let t := repeatUpTail i (p := fun _ => foldProtocolSpec F) (q := r)
      (T := fun j => Fin j → F) (B := fun j => (historySlot F j).bundle)
      (W := fun _ => CPolynomial F)
      (fun j => foldRound s (j.castLE (Nat.le_of_succ_le hi))) x tr
    constructor
    · rfl
    · erw [map_fold read t.2.1 t.2.2.1 (q.toPlainTranscript t.2.2.2),
        ofFn_snoc t.1.1 t.2.1]
      rw [List.append_assoc, List.singleton_append]
      rfl

local notation "World" =>
  (([]ₒ : OracleSpec PEmpty) + keyedChallengeSpec Stmt (OracleProtocolSpec.toPlain spec))

/-- Extract a single field answer. The query positions have a different type and
the field reader returns zero there. -/
private def field : Sigma World → F
  | ⟨.inl e, _⟩ => e.elim
  | ⟨.inr (_, q), a⟩ =>
    project (projections k (q := tailSpec F n l) tailProjection) ⟨q, a⟩

/-- Read one fold challenge, with zero padding beyond the end of the log. -/
@[no_expose] def challenge (log : QueryLog World) (i : Fin (k + 1)) : F :=
  (log[i.val]?.map field).getD 0

/-- The answer at an index depends only on the corresponding raw cell. -/
theorem challenge_congr {a b : QueryLog World} {i : Fin (k + 1)}
    (h : a[i.val]? = b[i.val]?) : challenge a i = challenge b i := by
  rw [challenge, h, challenge]

/-- The input polynomial and committed words come from the statement and proof path.
The vector of challenges is a function that probes the log when called. -/
@[no_expose] def history (stmt : Stmt) (path : Path (spec).toPlain) (log : QueryLog World) :
    FinalStatement F k × (Fin (k + 1) → F → F) :=
  let w := splitWords k (q := tailSpec F n l)
    stmt.2 path
  ((challenge log, w.2.2.1), w.1)

/-- The challenge coordinate of the history is the corresponding log projection. -/
theorem history_challenge (stmt : Stmt) (path : Path (spec).toPlain) (log : QueryLog World) :
    (history stmt path log).1.1 = challenge log := by
  rw [history]

/-- Changing any data after the fold challenges leaves the history unchanged. In
particular the query vector need not be present. -/
theorem history_eq_of_take_eq (stmt : Stmt) (path : Path (spec).toPlain)
    {a b : QueryLog World} (h : a.take (k + 1) = b.take (k + 1)) :
    history stmt path a = history stmt path b := by
  have eq : challenge a = challenge b := by
    funext i
    exact challenge_congr (by
      have e := congrArg (fun v => v[i.val]?) h
      simpa only [List.getElem?_take, ite_eq_left i.isLt] using e)
  rw [history, history, eq]

private theorem split_plain (s : Fin (k + 1) → ℕ+) (stmt : Stmt) (tr : Transcript (spec).toPlain) :
    let y := extractionHistory s stmt ((spec).ofPlainTranscript tr)
    let w := splitWords k (q := tailSpec F n l)
      stmt.2 tr.path
    (w.2.2.1, w.1) = (y.1.2, y.2) ∧
    tr.challengeEntries.map (project (projections k (q := tailSpec F n l) tailProjection)) =
        List.ofFn y.1.1 ++ [0] := by
  have stepEq := split_folds s stmt k le_rfl
    (q := tailSpec F n l)
    tailProjection
    ((spec).ofPlainTranscript tr)
  dsimp only [folds, Fin.castLE, tailSpec] at stepEq
  rw [OracleProtocolSpec.toPlainTranscript_ofPlainTranscript] at stepEq
  dsimp only [extractionHistory, queryRoundData]
  rw [stepEq.1, stepEq.2]
  generalize repeatUpTail .. = t
  obtain ⟨⟨a, w⟩, b, q, z, ⟨⟩⟩ := t
  constructor
  · rfl
  · rw [ofFn_snoc, List.append_assoc]
    rfl

omit [DecidableEq F] in
/-- The compiler records one field per fold and then one vector of query positions.
The decision phase has no ambient queries. -/
theorem length_verifierLog (stmt : Stmt) {path : Path (spec).toPlain}
    (view : TranscriptAt plainRoles (spec).toPlain path)
    (decision : QueryLog ([]ₒ : OracleSpec PEmpty.{1})) :
    (FiatShamir.verifierLog stmt view decision).length = k + 2 := by
  classical
  have empty : decision = [] := by
    cases decision with
    | nil => rfl
    | cons e _ => exact e.1.elim
  have h := (split_plain (fun _ : Fin (k + 1) => 1) stmt view.val).2
  simpa only [FiatShamir.verifierLog, empty, QueryLog.inr, QueryLog.inl, List.map_nil,
    List.append_nil, List.length_map, List.length_append, List.length_ofFn,
    List.length_singleton] using congrArg List.length h

/-- On a compiler log, the data read from the proof and the first `k + 1` challenges
are precisely those of native FRI extraction. The decision log is arbitrary. -/
theorem history_verifierLog (s : Fin (k + 1) → ℕ+) (stmt : Stmt)
    {path : Path (spec).toPlain} (view : TranscriptAt plainRoles (spec).toPlain path)
    (decision : QueryLog ([]ₒ : OracleSpec PEmpty.{1})) :
    history stmt path (FiatShamir.verifierLog stmt view decision) =
      extractionHistory s stmt ((spec).ofPlainTranscript view.val) := by
  obtain ⟨tr, rfl⟩ := view
  let log : QueryLog World := FiatShamir.verifierLog stmt ⟨tr, rfl⟩ decision
  let y := extractionHistory s stmt ((spec).ofPlainTranscript tr)
  obtain ⟨hw, hc⟩ := split_plain s stmt tr
  have cells : log.map field = (List.ofFn y.1.1 ++ [0]) ++
      decision.inl.map (field (n := n) (k := k) (l := l)) := by
    simp only [log, FiatShamir.verifierLog, QueryLog.inr, List.map_append, List.map_map]
    exact congrArg (· ++ _) hc
  have values : challenge log = y.1.1 := by
    funext i
    have h := congrArg (fun a => a[i.val]?) cells
    rw [List.append_assoc, List.getElem?_append_left (by simpa using i.isLt),
      List.getElem?_ofFn, dite_eq_left i.isLt, List.getElem?_map] at h
    exact congrArg (fun a => a.getD 0) h
  dsimp only [history]
  refine Prod.ext (Prod.ext values ?_) ?_
  · exact congrArg Prod.fst hw
  · have e := congrArg Prod.snd hw
    exact e

end Fri.FoldLog
