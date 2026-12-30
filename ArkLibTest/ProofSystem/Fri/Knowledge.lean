/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Interactive.Choreo.Projection
import ArkLib.ProofSystem.Fri.ExtractionCost
import ArkLib.ProofSystem.Fri.Knowledge
import ArkLib.ProofSystem.Fri.MeasuredKnowledge
import ArkLib.ProofSystem.Fri.MeasuredKnowledgeSoundness
import ArkLib.ProofSystem.Fri.DomainBudget
import ArkLib.ProofSystem.Fri.MeasuredFiatShamir
import ArkLib.ProofSystem.Fri.RealizablePaths
import Mathlib.Algebra.Field.ZMod
import ArkLib.ProofSystem.Fri.UniformFiatShamir
import ArkLib.ProofSystem.Fri.ReadOptimality
import ArkLib.ProofSystem.Fri.LogOptimality
import ArkLib.ProofSystem.Fri.ScheduleOrder

/-!
# Tests for the FRI extractor and FRI knowledge soundness

The fixture is the one of `ArkLibTest/ProofSystem/Fri/Protocol.lean`: FRI over `ZMod 17` on the
eight-point coset `3 * ⟨2⟩`, with two binary folds, final degree bound `1`, the input polynomial
`p₀ = X ^ 3 + 2 * X + 5` and the fold challenges `5, 7`. The extractor keeps
`2 ^ 2 * 1 = 4` positions. The positions `z` and `z + 4` read the same pair of points at level `0`.

The fixed-program checks below use VCVio's cost writer to count requests for the statement
and transcript, as well as the arithmetic. With a total decoder on the eight-query fixture,
the error is below `7 / 10`. The checks were produced with Codex.

1. On the honest words the extractor keeps the positions `0, 1, 2, 3` and returns `p₀`.
2. With the input word changed at `domain 1`, the positions `1` and `5` fail. The extractor keeps
   `0, 2, 3, 4` and still returns `p₀`.
3. With the input word changed at `domain 0`, `domain 1` and `domain 3`, only the positions `2`
   and `6` pass. The extractor does not fail: it returns the interpolant of the word at these two
   points, of degree less than `2`.
4. The extractor as a measured program (`extractProgram`). On the words of items 1 to 3 it returns
   `extractPolynomial`, and its charge fits the budget `extractCostBound` at every kind of
   instruction. With the change at `domain 1`, the check of position `1` stops at its failing fold
   check at level `0`. Position `4` passes by reusing the check at `0`. The packaged program
   `extractBudgetedProgram` returns `extractPolynomial` on the input `(w, α, q)`.
5. `extractPolynomial_spec`, `fri_rbrKnowledgeSoundness` and the main statements of
   `ExtractionCost.lean` depend only on the standard axioms, and `fri_rbrKnowledgeSoundness`
   instantiates on the fixture with two queries, `θ = 1 / 4` and `δ = 1 / 2`.
6. The input relation is strict. With the input word changed at `domain 1`, the cubic `p₀` is at
   relative distance `1 / 8` from it. It is a witness at `δ = 5 / 16` and not at `δ = 1 / 8`.
7. An error below one. With `θ = 1 / 8`, `δ = 5 / 16` and `l = 8` queries, each fold lies in the
   unique-decoding range of its next code. The [BCIKS20] bound `rs_mcaError_le_of_le_relUDR` gives
   `foldingError 0 ≤ 4 / 17` and `foldingError 1 ≤ 2 / 17`. The query error is `(7 / 8) ^ 8`, and
   the errors along every path sum to less than `0.7` (`sum_challengeNodesOn_friRbrError_le`).
   A direct count of the bad seeds gives `1 / 17` at each fold and a total below `0.462`. That
   count is done by hand, outside Lean.
8. The measured state function of `fri` (`MeasuredKnowledge.lean`), on transcripts with two
   queries. On the honest words, and with the input word changed at `domain 1`, the guard passes:
   the composed extraction program returns the extraction of `friKnowledgeStateFunction`, which is
   `p₀`, it charges exactly the instructions of `extractProgram` on the words of the transcript,
   and the charge fits the budget `extractCostBound 3 schedule 1 1`. With the final polynomial `X`
   the guard fails, and the program returns `0` with no instruction. The main statements of
   `MeasuredKnowledge.lean` depend only on the standard axioms.
9. Knowledge soundness with a measured extractor (`MeasuredKnowledgeSoundness.lean`). The program
   `friStraightLineProgram` of the straight-line extractor returns `some p₀` on the transcripts of
   item 8 whose guard passes, charges exactly the instructions of `extractProgram` there, and
   fits the budget `extractCostBound 3 schedule 1 1`. When the guard fails it returns `some 0`
   with no instruction. `fri_nonAdaptiveKnowledgeSoundnessWithResources_le` instantiates on the
   fixture at the parameters of item 7, with the closed-form error. Its `mapCost` bounds the sum of
   the prices over all nine kinds, and every arithmetic instruction has total price one. The new
   statements depend only on the standard axioms.
-/

/--
info: 'Fri.extractPolynomial_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.extractPolynomial_spec

/--
info: 'Fri.fri_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_rbrKnowledgeSoundness

/--
info: 'Fri.profileArithmetic_extractProgram_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.profileArithmetic_extractProgram_fst

/--
info: 'Fri.profileArithmetic_extractProgram_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.profileArithmetic_extractProgram_le

/--
info: 'Fri.extractCostBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.extractCostBound_le

/--
info: 'Fri.extractBudgetedProgram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.extractBudgetedProgram

/--
info: 'Fri.finalRelation_guardedExtract_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.finalRelation_guardedExtract_iff

/--
info: 'Fri.locallyBounded_friKnowledgeStateFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.locallyBounded_friKnowledgeStateFunction

/--
info: 'Fri.friMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.friMeasuredStages

/--
info: 'Fri.run_friMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.run_friMeasuredStages

/--
info: 'Fri.programAlong_budget_friMeasuredStages_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.programAlong_budget_friMeasuredStages_le

/--
info: 'Fri.programAlong_budget_friMeasuredStages_le_closedForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.programAlong_budget_friMeasuredStages_le_closedForm

/--
info: 'Fri.run_friStraightLineProgram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.run_friStraightLineProgram

/--
info: 'Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources

/--
info: 'Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le

/--
info: 'Fri.fri_nonAdaptiveKnowledgeSoundnessWithUniformResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_nonAdaptiveKnowledgeSoundnessWithUniformResources

namespace Fri.KnowledgeTest

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
private def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The eight-point coset `3 * {2 ^ i}` of `ZMod 17`. -/
private def domain : SmoothCosetFftDomain 3 (ZMod 17) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- Two binary folds: one fold round and the final fold. -/
private def schedule : Fin 2 → ℕ+ := fun _ ↦ 1

/-- The two folds fit in the eight-point domain. -/
private theorem scheduleFits : ∑ j, (schedule j : ℕ) ≤ 3 := by decide

/-- The honest input polynomial, of degree `3 < 2 ^ 2 * 1`. -/
private def p₀ : CPolynomial (ZMod 17) :=
  CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X + CPolynomial.C 5

/-- The input word: the evaluations of `p₀`. -/
private def word₀ : Fin 1 → ZMod 17 → ZMod 17 := fun _ x ↦ p₀.eval x

/-- The private coins of the honest prover. The FRI provers flip none. -/
private def noCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.succ_pos n⟩

/-- The challenge `β` of a fold round. -/
private def foldChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (foldProtocolSpec (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The challenge `β` of the final fold. -/
private def finalChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (finalProtocolSpec (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The honest run of fold round `0` with challenge `5`. -/
private def foldRun :=
  Id.run (simulateQ (noCoins + foldChallenge 5)
    ((Choreo.oracleReduction (foldRound schedule (0 : Fin 1))).runOutcome Fin.elim0 word₀ p₀))

/-- The honest run of the final fold with challenge `7`, from the output of `foldRun`. -/
private def finalRun :=
  Id.run (simulateQ (noCoins + finalChallenge 7)
    ((Choreo.oracleReduction (finalFold schedule 1)).runOutcome foldRun.2.1.1.1
      foldRun.2.1.1.2 foldRun.2.1.2))

/-- The honest statement after the final fold: the challenges `5, 7` and the final polynomial. -/
private def finalStmt : FinalStatement (ZMod 17) 1 := finalRun.2.1.1.1

/-- The honest words after the final fold. -/
private def finalWords : Fin 2 → ZMod 17 → ZMod 17 := finalRun.2.1.1.2


/-- The honest words with the input word changed by `1` at the points `domain i` for `i ∈ S`. -/
private def changedAt (S : List (Fin (2 ^ 3))) : Fin 2 → ZMod 17 → ZMod 17 := fun j x ↦
  if j = 0 ∧ S.any (fun i ↦ x == domain i) then finalWords j x + 1 else finalWords j x

/-- The selected positions of the fixture, from the words `w`. -/
private def selected (w : Fin 2 → ZMod 17 → ZMod 17) : List (Fin (2 ^ 3)) :=
  selectedPositions domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2

/-- The extractor of the fixture, from the words `w`. -/
private def extract (w : Fin 2 → ZMod 17 → ZMod 17) : CPolynomial (ZMod 17) :=
  extractPolynomial domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2

/-! ### The honest words and one change -/

-- The extractor keeps the first four passing positions. A change at `domain 1` makes the
-- positions `1` and `5` fail, and the extractor returns `p₀` in both cases.
/-- info: ([0, 1, 2, 3], [0, 2, 3, 4], true, true) -/
#guard_msgs in
#eval (selected finalWords, selected (changedAt [1]), extract finalWords == p₀,
  extract (changedAt [1]) == p₀)

/-! ### Few passing positions -/

-- Changes at `domain 0`, `domain 1` and `domain 3` leave two passing positions. The extractor
-- interpolates at both: the result has degree `1` and agrees with the changed word there.
/-- info: (2, [2, 6], 1, true, false) -/
#guard_msgs in
#eval
  let w := changedAt [0, 1, 3]
  ((acceptingSet domain schedule scheduleFits w finalStmt.1 finalStmt.2).card, selected w,
    (extract w).natDegree,
    [2, 6].all fun i : Fin (2 ^ 3) ↦ (extract w).eval (domain i) == w 0 (domain i),
    extract w == p₀)

-- The two input words are zero. The transmitted polynomial is one, so even the
-- final fold fails everywhere. The interpolant at the empty selection is zero.
example : selectedPositions domain schedule scheduleFits 1 0 0 1 = [] ∧
    extractPolynomial domain schedule scheduleFits 1 0 0 1 = 0 := by
  have no : acceptingSet domain schedule scheduleFits 0 0 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have bad := (Finset.mem_filter.mp hz).2 1
    simp [foldConsistent, RoundConsistency.roundConsistencyCheck_eq_true_iff,
      CPolynomial.eval_toPoly] at bad
  have len := length_selectedPositions domain schedule scheduleFits 1 0 0 1
  rw [no, Finset.card_empty, min_zero] at len
  have empty := List.length_eq_zero_iff.mp len
  refine ⟨empty, CPolynomial.toPoly_injective ?_⟩
  rw [CPolynomial.toPoly_zero]
  exact extractPolynomial_eq_of_eval_eq domain schedule scheduleFits 1 0 0 1
    (by simp) (by simp [empty])

/-! ### The extractor as a measured program -/

/-- The kinds of arithmetic instruction, in the order of `ArithmeticCostKind`. -/
private def costKinds : List ArithmeticCostKind :=
  [.add, .sub, .mul, .inv, .eq, .coefficientRead, .nodeRead, .valueRead, .metadata]

/-- The extractor program of the fixture on the words `w`: its result and its charge. -/
private def extractRun (w : Fin 2 → ZMod 17 → ZMod 17) :
    CPolynomial (ZMod 17) × ArithmeticCost :=
  let r := profileArithmetic
    (extractProgram domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2)
  (r.1.val, r.2)

/-- The budget of the fixture: `extractCostBound` for a final polynomial of at most one
coefficient. -/
private def budget : ArithmeticCost := extractCostBound 3 schedule 1 1

/-- The charge of the fold check at the position `z` and the level `i`, on the words `w`. -/
private def foldCheckCharge (w : Fin 2 → ZMod 17 → ZMod 17) (z : Fin (2 ^ 3)) (i : Fin 2) :
    ArithmeticCost :=
  (profileArithmetic
    (foldCheckProgram domain schedule scheduleFits w finalStmt.1 finalStmt.2 z i)).2

/-- The charge of the check of the position `z`, on the words `w`. -/
private def positionCharge (w : Fin 2 → ZMod 17 → ZMod 17) (z : Fin (2 ^ 3)) : ArithmeticCost :=
  (profileArithmetic
    (positionCheckProgram domain schedule scheduleFits w finalStmt.1 finalStmt.2 z)).2

-- The final polynomial of the fixture has one coefficient, and the budget `extractCostBound`
-- with `e = 1` applies.
/-- info: 1 -/
#guard_msgs in
#eval finalStmt.2.val.size

-- On the honest words, with one change and with three changes, the program returns
-- `extractPolynomial`, and its charge fits the budget at every kind of instruction.
/-- info: [(true, true), (true, true), (true, true)] -/
#guard_msgs in
#eval [finalWords, changedAt [1], changedAt [0, 1, 3]].map fun w ↦
  ((extractRun w).1 == extract w, costKinds.all (fun kind ↦ (extractRun w).2 kind ≤ budget kind))

-- With the change at `domain 1`, position `1` fails its fold check at level `0`. Its check stops
-- there and costs that one fold check, while the check of position `0` costs both fold checks.
-- The scan keeps `0, 2, 3, 4`. It checks only `0, …, 3` because `4` has the same checks as `0`.
/-- info: (false, true, true, true) -/
#guard_msgs in
#eval
  let w := changedAt [1]
  (foldConsistent domain schedule scheduleFits w finalStmt.1 finalStmt.2 1 0,
    costKinds.map (positionCharge w 1) == costKinds.map (foldCheckCharge w 1 0),
    costKinds.map (positionCharge w 0) ==
      costKinds.map (foldCheckCharge w 0 0 + foldCheckCharge w 0 1),
    costKinds.map (profileArithmetic
        (scanProgram domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2)).2 ==
      costKinds.map (((List.finRange (2 ^ 3)).take 4).map (positionCharge w)).sum)

-- The packaged program, run on the input `(w, α, q)`, returns `extractPolynomial`.
/-- info: true -/
#guard_msgs in
#eval (extractBudgetedProgram domain schedule scheduleFits 1 finalStmt.2.val.size).program.run
  ⟨(changedAt [1], finalStmt.1, finalStmt.2), le_rfl⟩ == extract (changedAt [1])

/-! ### The measured state function of `fri` -/

/-- The charge of a measured program on the input `i`: the charge of the path its answers pick. -/
private def runCharge {I R : Type} (M : PFunctor.FreeM.MeasuredProgram I R ArithmeticCost)
    (i : I) : ArithmeticCost :=
  PFunctor.FreeM.Path.charge M.cost (M.program (M.view i))
    (PFunctor.FreeM.Path.ofHandler (M.answer (M.view i)) _)

/-- A transcript of `fri` on the fixture with two queries: the challenges `5, 7`, the folded word
`g`, the final polynomial `q` and the query positions `zs`. -/
private def friTranscript (g : ZMod 17 → ZMod 17) (q : CPolynomial (ZMod 17))
    (zs : Fin 2 → Fin (2 ^ 3)) : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 2) :=
  ⟨(5 : ZMod 17), ⟨g, ⟨(7 : ZMod 17), ⟨q, ⟨zs, ⟨⟩⟩⟩⟩⟩⟩

/-- The input of `fri` with the input word `v`. -/
private def friInput (v : ZMod 17 → ZMod 17) :
    (Fin 0 → ZMod 17) × (historySlot (ZMod 17) 0).bundle.Data :=
  (Fin.elim0, fun _ => v)

/-- On the input word `v` and the transcript `tr`: whether the composed extraction program
returns the extraction of `friKnowledgeStateFunction`, its result, and whether its charge fits its
budget and the budget fits `extractCostBound 3 schedule 1 1`, at every kind of instruction. -/
private def measuredRun (θ δ : ℝ) (v : ZMod 17 → ZMod 17)
    (tr : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 2)) :
    Bool × Option (CPolynomial (ZMod 17)) × Bool :=
  let M := (friMeasuredStages domain schedule scheduleFits 1 2 θ δ
    (fun _ (_ : Unit) => True)).programAlong (friInput v) tr
  let r := M.program.run ()
  (r == (friKnowledgeStateFunction domain schedule scheduleFits 1 2 θ δ
      (fun _ (_ : Unit) => True)).extractAlong (friInput v) tr (),
    r,
    costKinds.all fun kind =>
      runCharge M.program () kind ≤ M.budget kind ∧ M.budget kind ≤ budget kind)

/-- The input word changed by `1` at `domain 1`. -/
private def inputChangedAtOne : ZMod 17 → ZMod 17 := changedAt [1] 0

-- On the honest words, and with the input word changed at `domain 1`, the guard passes. The
-- composed program returns the extraction of the state function, which is `p₀`, and its charge
-- fits the budget `extractCostBound 3 schedule 1 1`. The radii `θ` and `δ` enter only the
-- relations, and the runs take them as arguments.
/-- info: [(true, true, true), (true, true, true)] -/
#guard_msgs in
#eval [word₀ 0, inputChangedAtOne].map fun v =>
  let r := measuredRun 0 0 v (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  (r.1, r.2.1 == some p₀, r.2.2)

-- When the guard passes, the composed program charges exactly the instructions of the extractor
-- program `extractProgram` on the words of the transcript: every other stage is free.
/-- info: [true, true] -/
#guard_msgs in
#eval [(word₀ 0, finalWords), (inputChangedAtOne, changedAt [1])].map fun (v, w) =>
  let M := (friMeasuredStages domain schedule scheduleFits 1 2 0 0
    (fun _ (_ : Unit) => True)).programAlong (friInput v)
      (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  costKinds.map (runCharge M.program ()) == costKinds.map (extractRun w).2

-- With the final polynomial `X`, which has two coefficients, the guard fails. The composed
-- program returns `0` without any instruction, and that is the extraction of the state function.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let tr := friTranscript (finalWords 1) CPolynomial.X ![0, 5]
  let r := measuredRun 0 0 (word₀ 0) tr
  let M := (friMeasuredStages domain schedule scheduleFits 1 2 0 0
    (fun _ (_ : Unit) => True)).programAlong (friInput (word₀ 0)) tr
  ((CPolynomial.X : CPolynomial (ZMod 17)).val.size == 2, r.1, r.2.1 == some 0,
    costKinds.all fun kind => runCharge M.program () kind = 0)

/-! ### The straight-line extractor of `fri` -/

/-- The program of the straight-line extractor of `fri` on the fixture with two queries, at the
input word `v` and the transcript `tr`, with the output witness `Unit`. -/
private def straightLine (v : ZMod 17 → ZMod 17)
    (tr : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 2)) :=
  friStraightLineProgram domain schedule scheduleFits 1 2 0 0 (WitOut := fun _ => Unit)
    (friInput v) tr

-- On the honest words, and with the input word changed at `domain 1`, the program of the
-- straight-line extractor returns `some p₀`, and its charge fits the budget
-- `extractCostBound 3 schedule 1 1` of `fri_nonAdaptiveKnowledgeSoundnessWithResources`.
/-- info: [(true, true), (true, true)] -/
#guard_msgs in
#eval [word₀ 0, inputChangedAtOne].map fun v =>
  let P := straightLine v (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  (P.run () == some p₀, costKinds.all fun kind => runCharge P () kind ≤ budget kind)

-- When the guard passes, the program of the straight-line extractor charges exactly the
-- instructions of `extractProgram` on the words of the transcript: decoding and every other stage
-- are free.
/-- info: [true, true] -/
#guard_msgs in
#eval [(word₀ 0, finalWords), (inputChangedAtOne, changedAt [1])].map fun (v, w) =>
  let P := straightLine v (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  costKinds.map (runCharge P ()) == costKinds.map (extractRun w).2

-- With the final polynomial `X` the guard fails: the program returns `some 0` with no instruction.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let P := straightLine (word₀ 0) (friTranscript (finalWords 1) CPolynomial.X ![0, 5])
  (P.run () == some 0, costKinds.all fun kind => runCharge P () kind = 0)

/-! ### One program across the statement and transcript -/

/-- The result and path charges of the fixed program with two queries. -/
private def fixedRun (v : ZMod 17 → ZMod 17) (q : CPolynomial (ZMod 17)) :
    Option (CPolynomial (ZMod 17)) × Extraction.Cost :=
  let A := Extraction.interface domain schedule scheduleFits 1 (l := 2) (fun _ => Unit)
  let code := Extraction.program domain schedule scheduleFits 1
  let x := Extractor.OracleInput.mk (protocol := friProtocolSpec (ZMod 17) 3 1 2)
    (WitOut := fun _ => Unit) (friInput v) (friTranscript (finalWords 1) q ![0, 5]) ()
  A.runWithCost code x

private def readCounts (cost : Extraction.Cost) : List ℕ :=
  [.guard, .coefficient, .challenge, .word].map fun kind => cost (.inl kind)

-- Copy 8 initial cells and 4 folded cells, even on the noisy word. The arithmetic charges
-- must still coincide with those of the original extractor on the uncopied inputs.
/-- info: [(true, [1, 1, 2, 12], true), (true, [1, 1, 2, 12], true)] -/
#guard_msgs in
#eval [finalWords, changedAt [1]].map fun w =>
  let (p, cost) := fixedRun (w 0) finalStmt.2
  (p == some p₀, readCounts cost, costKinds.all fun j => cost (.inr j) = (extractRun w).2 j)

-- Reject an oversized final polynomial after a single guard read. Charging zero here would
-- let a free choice of program inspect the transcript.
/-- info: (true, [1, 0, 0, 0], true) -/
#guard_msgs in
#eval
  let (p, cost) := fixedRun (word₀ 0) CPolynomial.X
  (p == some 0, readCounts cost, costKinds.all fun j => cost (.inr j) = 0)

/-! ### The fixed extractor on the compiled verifier log -/

open PFunctor FreeM OracleSpec in
private def logReport (q : CPolynomial (ZMod 17)) (cells : ℕ) :
    List (ZMod 17) × Bool × List ℕ × Bool :=
  let p := friProtocolSpec (ZMod 17) 3 1 2
  let t := p.toPlainTranscript (friTranscript (finalWords 1) q ![0, 5])
  let view : TranscriptAt plainRoles p.toPlain t.path := ⟨t, rfl⟩
  let stmt := friInput (word₀ 0)
  let log := (FiatShamir.verifierLog stmt view ([] : QueryLog ([]ₒ : OracleSpec PEmpty.{1}))).take
    cells
  let A := FoldLog.interface domain schedule scheduleFits 1 2 (WitOut := fun _ => Unit)
  let code := Extraction.program domain schedule scheduleFits 1
  let (result, cost) := A.runWithCost code ⟨stmt, ⟨t.path, ()⟩, (), [], log⟩
  let (native, charges) := fixedRun (word₀ 0) q
  ([FoldLog.challenge log 0, FoldLog.challenge log 1], result == native,
    readCounts cost, costKinds.all fun j => cost (.inr j) = charges (.inr j))

-- The first two log cells suffice. The query vector in the third cell is unused.
/-- info: [([5, 7], true, [1, 1, 2, 12], true), ([5, 7], true, [1, 1, 2, 12], true)] -/
#guard_msgs in
#eval [3, 2].map (logReport finalStmt.2)

-- The guard alone determines the result even when there are no cells to probe.
/-- info: ([0, 0], true, [1, 0, 0, 0], true) -/
#guard_msgs in
#eval logReport CPolynomial.X 0

-- A missing second challenge changes extraction of the cubic.
/-- info: ([5, 0], false) -/
#guard_msgs in
#eval
  let r := logReport finalStmt.2 1
  (r.1, r.2.1)

/-! ### Counting all input reads and arithmetic operations -/

section

open PFunctor FreeM

-- The schedule has two binary folds, four coefficients in the interpolant and sixteen
-- input reads. The schedule-specific estimate is sharper than the general arity bound.
example : CountCost.total (Extraction.budget 3 schedule 1) ≤ 3294 := by
  rw [Extraction.total_budget]
  exact (Nat.add_le_add_left (Extraction.sum_extractCostBound_le 3 schedule 1 1) _).trans_eq
    (by decide)

example : CountCost.total (Extraction.budget 3 schedule 1) ≤ 11826 := by
  exact (Extraction.total_budget_le_of_arity_le schedule 1 (n := 3) (M := 2)
    (by decide) (by decide)).trans_eq (by decide)

-- Folding by four first halves the number of representatives and saves two word reads.
-- The cap on the final interpolation is unchanged.
example : CountCost.total (Extraction.budget 3 ![1, 2] 1) ≤ 6066 := by
  rw [Extraction.total_budget]
  exact (Nat.add_le_add_left (Extraction.sum_extractCostBound_le 3 ![1, 2] 1 1) _).trans_eq
    (by decide)

example : CountCost.total (Extraction.budget 3 ![2, 1] 1) ≤ 4488 := by
  rw [Extraction.total_budget]
  exact (Nat.add_le_add_left (Extraction.sum_extractCostBound_le 3 ![2, 1] 1 1) _).trans_eq
    (by decide)

end

/-! ### Knowledge soundness on the fixture -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- Round-by-round knowledge soundness of the verifier of `fri` on the fixture, with two queries,
`θ = 1 / 4` and `δ = 1 / 2`, and the output relation `True`. -/
example :
    (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 2)).rbrKnowledgeSoundness
      (proximityRelation domain schedule 1 (1 / 2)) (fun _ _ _ (_ : Unit) => True)
      (friRbrError domain schedule 1 2 (1 / 4) (1 / 2)) :=
  fri_rbrKnowledgeSoundness domain schedule scheduleFits 1 2 (1 / 4) (1 / 2) _

/-! ### The boundary of the input relation -/

-- The relation `proximityRelation` asks for relative distance strictly less than `δ`. A word at
-- distance `1 / 8` from `p₀` has `p₀` as a witness at a larger radius, and not at `δ = 1 / 8`.

/-- The input word with its value at `domain 1` changed by `1`. -/
private def oneChange : Fin 1 → ZMod 17 → ZMod 17 := fun _ x ↦
  if x = domain 1 then p₀.eval x + 1 else p₀.eval x

/-- One changed position out of eight: the distance from the cubic `p₀` is `1 / 8`. -/
private theorem relHammingDist_oneChange :
    Code.relHammingDist (fun z ↦ oneChange 0 (domain z)) (fun z ↦ p₀.eval (domain z)) =
      1 / 8 := by
  have h : hammingDist (fun z ↦ oneChange 0 (domain z)) (fun z ↦ p₀.eval (domain z)) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨1, Finset.ext fun z ↦ ?_⟩
    simp only [oneChange, Finset.mem_singleton]
    by_cases hz : z = 1
    · subst hz
      simp
    · have hne : domain z ≠ domain 1 := fun h ↦ hz (CosetFftDomainClass.injective domain h)
      simp [hne, hz]
  rw [Code.relHammingDist, h, Fintype.card_fin]
  norm_num

/-- The degree of `p₀` is `3 < 2 ^ 2 * 1`. -/
private theorem natDegree_p₀ : p₀.natDegree < 2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ) := by
  have h : p₀.toPoly = Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 := by
    simp [p₀, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly]
  rw [CPolynomial.natDegree_toPoly, h]
  have : (Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 :
      Polynomial (ZMod 17)).natDegree ≤ 3 := by compute_degree
  exact this.trans_lt (by simp [schedule])

/-- At radius `5 / 16`, the cubic `p₀` is a witness for the changed word. -/
example : proximityRelation domain schedule 1 (5 / 16) (Fin.elim0, oneChange) p₀ := by
  refine ⟨natDegree_p₀, ?_⟩
  change ((Code.relHammingDist (fun z ↦ oneChange 0 (domain z))
    (fun z ↦ p₀.eval (domain z)) : ℚ≥0) : ℝ) < 5 / 16
  rw [relHammingDist_oneChange]
  norm_num

/-- At radius exactly `1 / 8` the relation is strict, and `p₀` is not a witness. -/
example : ¬ proximityRelation domain schedule 1 (1 / 8) (Fin.elim0, oneChange) p₀ := by
  rintro ⟨-, h⟩
  change ((Code.relHammingDist (fun z ↦ oneChange 0 (domain z))
    (fun z ↦ p₀.eval (domain z)) : ℚ≥0) : ℝ) < 1 / 8 at h
  rw [relHammingDist_oneChange] at h
  norm_num at h

/-! ### An error below one -/

-- The parameters are `θ = 1 / 8`, `δ = 5 / 16` and `l = 8`. At `θ = 1 / 8` the next code of each
-- fold has relative unique-decoding radius `1 / 4 ≥ θ`, and the unique-decoding bound for the
-- affine-line generator applies. The radius `δ = 5 / 16` is half the relative minimum distance
-- `5 / 8` of the initial code, and each word has at most one witness. Far words exist: the word
-- `x ↦ x ^ 4` is at distance exactly `1 / 2` from the code (`ArkLibTest/ProofSystem/Fri`).

open scoped ENNReal NNReal

/-- **A fold error in the unique-decoding range.** If the next domain of fold `i` has `N` points,
the next code has degree bound `D ≤ N`, and `θ = 1 / 8` is at most its relative unique-decoding
radius `(1 - D / N) / 2`, then `foldingError i ≤ N / 17`. The proof uses the [BCIKS20] bound
`rs_mcaError_le_of_le_relUDR` for the affine-line generator, which is the powers generator of
one binary fold. -/
private theorem foldingError_le_of_udr (i : Fin 2) (N D : ℕ)
    (hN : 2 ^ (3 - Fri.foldingPrefix schedule i.castSucc - (schedule i : ℕ)) = N)
    (hD : Fri.foldingDegree schedule 1 i.succ = D) (hDpos : 0 < D) (hDN : D ≤ N)
    (hudr : (1 / 8 : ℝ≥0) ≤ ((1 : ℝ≥0) - D / N) / 2) :
    (foldingError (ω := domain) schedule 1 (1 / 8) i : ℝ≥0∞) ≤ ((N / 17 : ℝ≥0) : ℝ≥0∞) := by
  rw [foldingError, ENNReal.coe_toNNReal (CoreDefinitions.mcaError_ne_top _ _ _)]
  have hgen : CoreDefinitions.univariatePowersGenerator (ZMod 17) (2 ^ (schedule i : ℕ) - 1) =
      CoreDefinitions.AffineLineGenerator (ZMod 17) :=
    CoreDefinitions.univariatePowersGenerator_one_eq_affineLineGenerator
  have hθ : ((1 / 8 : ℝ≥0) : ℝ) = 1 / 8 := by norm_num
  have : NeZero (Fri.foldingDegree schedule 1 i.succ) := ⟨hD ▸ hDpos.ne'⟩
  rw [hgen, ← hθ]
  refine (ProximityGap.rs_mcaError_le_of_le_relUDR (by norm_num) ?_).trans ?_
  · rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq
      (by rw [Fintype.card_fin, hN, hD]; exact hDN), Fintype.card_fin, hN, hD]
    exact hudr
  · rw [Fintype.card_fin, hN, ZMod.card]
    exact le_rfl

/-- At the two folds of the fixture `D / N = 1 / 2`, and the radius bound is `1 / 4`. -/
private theorem one_eighth_le_udr : (1 / 8 : ℝ≥0) ≤ ((1 : ℝ≥0) - 1 / 2) / 2 := by
  rw [tsub_eq_of_eq_add (by norm_num : (1 : ℝ≥0) = 1 / 2 + 1 / 2), div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)

/-- `foldingError 0 ≤ 4 / 17`: the first fold maps onto four points, with degree bound `2`. -/
private theorem foldingError_zero_le :
    (foldingError (ω := domain) schedule 1 (1 / 8) 0 : ℝ≥0∞) ≤ ((4 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := foldingError_le_of_udr 0 4 2 (by decide) (by decide) (by norm_num) (by norm_num)
    (by convert one_eighth_le_udr using 3; norm_num)
  simpa using h

/-- `foldingError 1 ≤ 2 / 17`: the final fold maps onto two points, with degree bound `1`. -/
private theorem foldingError_one_le :
    (foldingError (ω := domain) schedule 1 (1 / 8) 1 : ℝ≥0∞) ≤ ((2 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := foldingError_le_of_udr 1 2 1 (by decide) (by decide) (by norm_num) (by norm_num)
    (by convert one_eighth_le_udr using 3; norm_num)
  simpa using h

private theorem error_lt :
    (∑ j, (foldingError (ω := domain) schedule 1 (1 / 8) j : ℝ≥0∞) +
      ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8) < 7 / 10 := by
  rw [Fin.sum_univ_two]
  refine (add_le_add (add_le_add foldingError_zero_le foldingError_one_le) le_rfl).trans_lt ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal (p := 2 / 17), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
      (ENNReal.div_lt_top (by simp) (by simp)).ne]
  norm_num

/-- The query error at `θ = 1 / 8`, `δ = 5 / 16` and `l = 8` is `(7 / 8) ^ 8 < 0.344`. -/
example : ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8 = ENNReal.ofReal ((7 / 8) ^ 8) ∧
    ((7 : ℝ) / 8) ^ 8 < 0.344 := by
  refine ⟨?_, by norm_num⟩
  rw [← ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- Round-by-round knowledge soundness of `fri` on the fixture at the parameters of this section:
`θ = 1 / 8`, `δ = 5 / 16` and `l = 8`. -/
example :
    (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8)).rbrKnowledgeSoundness
      (proximityRelation domain schedule 1 (5 / 16)) (fun _ _ _ (_ : Unit) => True)
      (friRbrError domain schedule 1 8 (1 / 8) (5 / 16)) :=
  fri_rbrKnowledgeSoundness domain schedule scheduleFits 1 8 (1 / 8) (5 / 16) _

/-- **Knowledge soundness with a measured extractor** of `fri` on the fixture at the parameters of
this section, with the closed-form error `foldingError 0 + foldingError 1 + (7 / 8) ^ 8`, for every
output decoder and the output relation `Set.univ`. Every execution path of the extractor's program
costs at most `extractCostBound 3 schedule 1 1`. -/
example {ProverOut WitOut : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 8) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement (ZMod 17) 1)
        (historySlot (ZMod 17) 1).bundle) Unit) :
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources
      (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8))
      (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
      {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ D
      (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
      (∑ j, (foldingError (ω := domain) schedule 1 (1 / 8) j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8)
      (friStraightLineProgram domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
      (fun _ _ => extractCostBound 3 schedule 1 1) :=
  fri_nonAdaptiveKnowledgeSoundnessWithResources_le domain schedule scheduleFits 1 8 (1 / 8)
    (5 / 16) Set.univ D

/-- The total of a vector of instruction counts, over all nine kinds. -/
private def totalCost : ArithmeticCost →+ ℕ where
  toFun cost := ∑ kind, cost kind
  map_zero' := by simp
  map_add' _ _ := Finset.sum_add_distrib

private theorem totalCost_monotone : Monotone totalCost := fun a b h =>
  show ∑ kind, a kind ≤ ∑ kind, b kind from Finset.sum_le_sum fun kind _ => h kind

/-- Every arithmetic instruction has total price one. The total of a charge is therefore the number
of arithmetic instructions, and a new instruction with price `0` would fail this check. -/
example {F : Type} (op : ArithmeticOp F) : totalCost (arithmeticCost op) = 1 := by
  change (∑ kind : ArithmeticCostKind, if kind = op.costKind then 1 else 0) = 1
  simp

/-- Change of cost model: the same extractor and error, with the sum of the prices over all nine
kinds bounded by the total of `extractCostBound`. -/
example {ProverOut WitOut : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 8) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement (ZMod 17) 1)
        (historySlot (ZMod 17) 1).bundle) Unit) :
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources
      (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8))
      (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
      {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ D
      (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
      (∑ j, (foldingError (ω := domain) schedule 1 (1 / 8) j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8)
      (fun stmt tr => (friStraightLineProgram domain schedule scheduleFits 1 8 (1 / 8) (5 / 16)
        stmt tr).mapCost totalCost)
      (fun _ _ => ∑ kind, extractCostBound 3 schedule 1 1 kind) :=
  (fri_nonAdaptiveKnowledgeSoundnessWithResources_le domain schedule scheduleFits 1 8 (1 / 8)
    (5 / 16) Set.univ D).mapCost totalCost totalCost_monotone

open PFunctor FreeM in
/-- **An error below one.** With `θ = 1 / 8`, `δ = 5 / 16` and `l = 8` queries, the errors
`friRbrError` along every path of `fri` sum to at most `4 / 17 + 2 / 17 + (7 / 8) ^ 8 < 0.7`. -/
example (path : Path (friProtocolSpec (ZMod 17) 3 1 8)) :
    ∑ c ∈ challengeNodesOn oracleRoles (friProtocolSpec (ZMod 17) 3 1 8) path,
      friRbrError domain schedule 1 8 (1 / 8) (5 / 16) c < 7 / 10 :=
  (sum_challengeNodesOn_friRbrError_le domain schedule 1 8 (1 / 8) (5 / 16) path).trans_lt
    error_lt

private abbrev Claim :=
  OracleVerifier.Output (FinalStatement (ZMod 17) 1) (historySlot (ZMod 17) 1).bundle

/-- Read the prover's claim and give the extractor a witness on every accepting run. -/
private def unitDecoder : Extractor.OutputDecoder (roles := oracleRoles)
    (protocol := friProtocolSpec (ZMod 17) 3 1 8) (ProverOut := fun _ => Claim)
    (WitOut := fun _ => Unit) Claim Unit where
  claim _ out := some out
  witness _ _ _ := some ()
  convert _ _ _ := ()

example (obs : Outcome oracleRoles (friProtocolSpec (ZMod 17) 3 1 8) (fun _ => Claim) Claim) :
    unitDecoder.judgement.valid Set.univ obs ↔ ∃ t, obs.2.2 = some t := by
  constructor
  · rintro ⟨t, h, _⟩
    exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t, h, (), rfl, Set.mem_univ _⟩

/-- The fixed program pays for reads and arithmetic. With this decoder every acceptance
requires extraction, and the closed-form failure bound is below `7 / 10`. -/
example : ∃ ε < (7 / 10 : ℝ≥0∞),
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithUniformResources
      (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8))
      (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
      {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ unitDecoder
      (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16)) ε
      (Extraction.interface domain schedule scheduleFits 1 (fun _ => Unit))
      (Extraction.program domain schedule scheduleFits 1)
      (Extraction.budget 3 schedule 1) :=
  ⟨_, error_lt, fri_nonAdaptiveKnowledgeSoundnessWithUniformResources domain schedule
    scheduleFits 1 8 (1 / 8) (5 / 16) Set.univ unitDecoder⟩

/-! ### Fiat–Shamir over the same eight-point domain -/

open OracleSpec PFunctor FreeM

private abbrev erased := (friProtocolSpec (ZMod 17) 3 1 16).toPlain

private abbrev Input := (Fin 0 → ZMod 17) × (historySlot (ZMod 17) 0).bundle.Data

private instance : DecidableEq Input :=
  inferInstanceAs (DecidableEq ((Fin 0 → ZMod 17) × (Fin 1 → ZMod 17 → ZMod 17)))

private def nodeEq {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (eq : DecidableEq (PlainPoly.B a)) (tail : ∀ b, DecidableEq (Node (next b))) :
    DecidableEq (Node (.liftBind a next : ProtocolSpec)) :=
  inferInstanceAs (DecidableEq (PUnit ⊕ ((b : PlainPoly.B a) × Node (next b))))

-- The proof path contains two messages, a word and the terminal polynomial.
-- The challenges have unit branches, including the vector of query positions.
private instance : DecidableEq (ChallengeNode plainRoles erased) := by
  letI : DecidableEq (Node erased) := by
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq (ZMod 17 → ZMod 17))) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq (CPolynomial (ZMod 17)))) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    exact inferInstanceAs (DecidableEq PEmpty)
  exact inferInstanceAs (DecidableEq {n : Node erased // _})

private def compiledDecoder (_ : Input) :
    Extractor.OutputDecoder (roles := plainRoles) (protocol := ProtocolSpec.narg (Path erased))
      (ProverOut := fun _ => Claim) (WitOut := fun _ => Unit) Claim Unit where
  claim _ out := some out
  witness _ _ _ := some ()
  convert _ _ _ := ()

example (stmt : Input) (obs : Outcome plainRoles (ProtocolSpec.narg (Path erased))
    (fun _ => Claim) Claim) :
    (compiledDecoder stmt).judgement.valid Set.univ obs ↔ ∃ t, obs.2.2 = some t := by
  constructor
  · rintro ⟨t, h, _⟩
    exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t, h, (), rfl, Set.mem_univ _⟩

-- Two counted prover queries and sixteen sampled positions. The query vector is a single
-- challenge. The verifier's three log lookups are charged separately from the two reads of
-- fold challenges in the FRI extractor.
private theorem compiledError_lt :
    friSRError domain schedule 1 16 (1 / 8) (5 / 16) 2 < 19 / 20 := by
  have q : ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 16 ≤
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hi : (⨆ j, (foldingError (ω := domain) schedule 1 (1 / 8) j : ℝ≥0∞)) ≤
      ((4 / 17 : ℝ≥0) : ℝ≥0∞) := by
    apply iSup_le
    intro i
    fin_cases i
    · exact foldingError_zero_le
    · exact foldingError_one_le.trans (ENNReal.coe_le_coe.mpr
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have m := max_le hi (q.trans (ENNReal.coe_le_coe.mpr
    ((div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by norm_num))))
  simp only [friSRError, Nat.cast_ofNat]
  rw [Fin.sum_univ_two]
  refine (add_le_add (mul_le_mul_right m _)
    (add_le_add (add_le_add foldingError_zero_le foldingError_one_le) q)).trans_lt ?_
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num,
    ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
      (ENNReal.div_lt_top (by simp) (by simp)).ne]
  norm_num

private def keyed : ℕ ⊕ (PEmpty.{1} ⊕ (Input × ChallengeNode plainRoles erased)) → Prop
  | .inr (.inr _) => True
  | _ => False

private instance : DecidablePred keyed := by
  rintro (_ | _ | _)
  · exact isFalse id
  · exact isFalse id
  · exact isTrue trivial

example (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    ∃ ε : ℕ → ℝ≥0∞, ε 2 < 19 / 20 ∧
      NARG.Verifier.knowledgeSoundnessWithResources
        (oracleVerifier (fri domain schedule scheduleFits 1 16)).toPlain.fiatShamir
        (world.prod (.cached _)) keyed
        {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ compiledDecoder
        (friSRExtractor domain schedule scheduleFits 1 16 (1 / 8) (5 / 16)
          (WitOut := fun _ _ => Unit)).toNARG ε
        (FiatShamir.extractorProgram (Extraction.readCost .challenge)
          (friSRProgram domain schedule scheduleFits 1 16))
        (fun _ _ => 3 • Extraction.readCost .challenge + Extraction.budget 3 schedule 1) :=
  ⟨_, compiledError_lt, fri_toPlain_fiatShamir_knowledgeSoundnessWithResources domain schedule
    scheduleFits 1 16 (1 / 8) (5 / 16) (counts := keyed) world compiledDecoder (fun _ => trivial)⟩

-- No extra view-recovery budget is needed for the fixed program.
example (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State] :
    ∃ ε : ℕ → ℝ≥0∞, ε 2 < 19 / 20 ∧
      NARG.Verifier.knowledgeSoundnessWithUniformResources
        (oracleVerifier (fri domain schedule scheduleFits 1 16)).toPlain.fiatShamir
        (world.prod (.cached _)) keyed
        {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ compiledDecoder
        (FoldLog.extractor domain schedule scheduleFits 1 16) ε
        (FoldLog.interface domain schedule scheduleFits 1 16)
        (Extraction.program domain schedule scheduleFits 1)
        (Extraction.budget 3 schedule 1) :=
  ⟨_, compiledError_lt, fri_toPlain_fiatShamir_knowledgeSoundnessWithUniformResources domain
    schedule scheduleFits 1 16 (1 / 8) (5 / 16) (counts := keyed) world compiledDecoder
    (fun _ => trivial)⟩

/-! ### A proof that works for every challenge vector -/

private abbrev oneSpec := friProtocolSpec (ZMod 17) 3 1 16

private def oneInput : Input := friInput (fun _ => 1)

private def oneWords : Fin 2 → ZMod 17 → ZMod 17 := fun _ _ => 1

private def oneTr (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3))
    (q : CPolynomial (ZMod 17) := 1) : OracleTranscript oneSpec :=
  ⟨a, ⟨fun _ => 1, ⟨b, ⟨q, ⟨zs, ⟨⟩⟩⟩⟩⟩⟩

private def onePath : Path erased :=
  (oneSpec.toPlainTranscript (oneTr 0 0 (fun _ => 0))).path

private def oneView (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3)) :
    TranscriptAt plainRoles erased onePath :=
  ⟨oneSpec.toPlainTranscript (oneTr a b zs), rfl⟩

private theorem oneFold_iff (α : Fin 2 → ZMod 17) (z : Fin (2 ^ 3)) (i : Fin 2)
    (q : CPolynomial (ZMod 17)) :
    foldConsistent domain schedule scheduleFits oneWords α q z i = true ↔
      1 = if i.val < 1 then 1 else q.eval (foldPoint domain schedule z i) := by
  rw [foldConsistent, RoundConsistency.roundConsistencyCheck_eq_true_iff]
  change (Lagrange.interpolate Finset.univ (fiberPoint domain schedule scheduleFits z i) 1).eval
    (α i) = _ ↔ _
  rw [Lagrange.interpolate_one (fiberPoint_injective domain schedule scheduleFits z i).injOn
    Finset.univ_nonempty, Polynomial.eval_one]
  split <;> rfl

private theorem oneFold (α : Fin 2 → ZMod 17) (z : Fin (2 ^ 3)) (i : Fin 2) :
    foldConsistent domain schedule scheduleFits oneWords α 1 z i = true := by
  simp [oneFold_iff]

private theorem guardedOne (α : Fin 2 → ZMod 17) :
    guardedExtract domain schedule scheduleFits 1 ((α, 1), oneWords) = 1 := by
  have fit : (1 : CPolynomial (ZMod 17)).val.size ≤ 1 :=
    CPolynomial.size_le_of_natDegree_lt _ (by rw [CPolynomial.natDegree_one]; decide)
  unfold guardedExtract
  dsimp only
  erw [ite_eq_left fit]
  let xs := selectedPositions domain schedule scheduleFits 1 oneWords α 1
  have nd : xs.Nodup := by
    unfold xs selectedPositions
    rw [takeFilterFin_eq]
    exact ((List.nodup_finRange _).filter _).sublist (List.take_sublist _ _)
  have len : 0 < xs.length := by
    unfold xs selectedPositions
    rw [takeFilterFin_eq, List.length_take]
    refine lt_min (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) ?_
    exact List.length_pos_iff_exists_mem.mpr ⟨0, List.mem_filter.mpr
      ⟨by simp, List.all_eq_true.mpr fun i _ => oneFold α 0 i⟩⟩
  apply CPolynomial.toPoly_injective
  rw [extractPolynomial_eq_interpolate, CPolynomial.CLagrange.cinterpolate_eq_interpolate,
    CPolynomial.toPoly_one]
  exact Lagrange.interpolate_one (s := Finset.univ) (v := fun i : Fin xs.length => domain xs[i])
    (fun i _ j _ h => Fin.ext (nd.getElem_inj_iff.mp (CosetFftDomainClass.injective domain h)))
    ⟨⟨0, len⟩, Finset.mem_univ _⟩

private theorem oneHistory (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3)) (q : CPolynomial (ZMod 17)) :
    extractionHistory (n := 3) (l := 16) schedule oneInput (oneTr a b zs q) =
      ((![a, b], q), oneWords) := by
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

private theorem oneAccepts (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3)) :
    (oracleVerifier (fri domain schedule scheduleFits 1 16)).validAcceptance
      oneInput (oneTr a b zs) Set.univ := by
  refine ⟨((![a, b], 1), oneWords), ?_, Set.mem_univ _⟩
  refine (decisionOn_eq_some_iff domain schedule scheduleFits 1 oneInput (oneTr a b zs) _).mpr
    ⟨oneHistory a b zs 1, ?_, fun m i => oneFold _ _ _⟩
  change (1 : CPolynomial (ZMod 17)).natDegree < 1
  rw [CPolynomial.natDegree_one]
  decide

-- The zero polynomial also passes the degree guard. It fails at the final fold,
-- even if all sixteen queries pick the same position.
example (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3)) :
    ¬ (oracleVerifier (fri domain schedule scheduleFits 1 16)).validAcceptance
      oneInput (oneTr a b zs 0) Set.univ := by
  rintro ⟨out, h, _⟩
  obtain ⟨same, _, pass⟩ := (decisionOn_eq_some_iff domain schedule scheduleFits 1 oneInput
    (oneTr a b zs 0) out).mp h
  rw [oneHistory] at same
  subst out
  have last := (oneFold_iff _ _ (Fin.last 1) 0).mp (pass 0 (Fin.last 1))
  simp at last

-- At a fixed path, the handler still sees both challenges in the completed view.
-- Vary all the query positions as well. Only two field challenges are read.
example (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3)) :
    let A := friSRInterface domain schedule scheduleFits 1 16 (WitOut := fun _ _ => Unit)
    let x := (⟨oneInput, onePath, oneView a b zs, (), [], []⟩ :
      SRExtractor.Input ([]ₒ : OracleSpec PEmpty.{1}) Input erased (fun _ _ => Unit))
    let result := A.runWithCost (Extraction.program domain schedule scheduleFits 1) x
    A.answer x (.inl (.challenge 0)) = a ∧ A.answer x (.inl (.challenge 1)) = b ∧
      result.1 = some 1 ∧ result.2 (.inl .challenge) = 2 := by
  intro A x result
  refine ⟨rfl, rfl, ?_⟩
  let h := extractionHistory schedule oneInput (oneTr a b zs)
  have fit : (1 : CPolynomial (ZMod 17)).val.size ≤ 1 :=
    CPolynomial.size_le_of_natDegree_lt _ (by rw [CPolynomial.natDegree_one]; decide)
  have run : result = _ := Extraction.runWithCost_history domain schedule scheduleFits 1 h
  rw [run]
  simp only [h, oneHistory, guardedOne]
  erw [ite_eq_left fit]
  simp [Extraction.readBudget, Extraction.readCost, Extraction.arithmeticCounts]

-- One fixed proof works for every choice of challenges and query positions. The erased
-- verifier accepts the completed view, and the extractor recovers 1 from its verifier log.
example (a b : ZMod 17) (zs : Fin 16 → Fin (2 ^ 3)) :
    (∃ out : Claim, ((oracleVerifier (fri domain schedule scheduleFits 1 16)).toPlain.verify
      oneInput (oneView a b zs).val).run = pure (some out)) ∧
    ((friSRExtractor domain schedule scheduleFits 1 16 (1 / 8) (5 / 16)
      (WitOut := fun _ _ => Unit)).toNARG (WitOut := fun _ => Unit)
        oneInput ⟨onePath, ()⟩ () [] (FiatShamir.verifierLog oneInput (oneView a b zs) [])).run =
      pure (some (1 : CPolynomial (ZMod 17))) := by
  constructor
  · obtain ⟨out, h, _⟩ := oneAccepts a b zs
    refine ⟨out, ?_⟩
    rw [OracleVerifier.toPlain_verify]
    exact congrArg pure h
  · simp only [SRExtractor.toNARG, FiatShamir.completeFromLog_verifierLog]
    have value := friKnowledgeStateFunction_extractAlong domain schedule scheduleFits 1 (l := 16)
      (1 / 8) (5 / 16) oneInput (oneTr a b zs)
    rw [oneHistory, guardedOne] at value
    exact congrArg pure value

/-! ## Realizing completed paths -/

section

open Extraction

-- A bound on the observed vector suffices, even for the arithmetic after the reads.
example (b : Cost) :
    let A := interface domain schedule scheduleFits 1 (l := 16) (fun _ => Unit)
    let code := program domain schedule scheduleFits 1
    A.CostAtMost code b ↔ ∀ x, (A.runWithCost code x).2 ≤ b :=
  costAtMost_program_iff domain schedule scheduleFits 1 (fun _ => inferInstance) b

-- An empty witness family makes every bound on observed runs vacuous. The program
-- still has a path with a guard read, since the requests do not depend on this family.
example :
    let A := interface domain schedule scheduleFits 1 (l := 16) (fun _ => Empty)
    let code := program domain schedule scheduleFits 1
    (∀ x, (A.runWithCost code x).2 ≤ 0) ∧ ¬ A.CostAtMost code 0 := by
  refine ⟨fun x => Empty.elim x.out, fun h => ?_⟩
  have bound : (interface domain schedule scheduleFits 1 (l := 16) (fun _ => Unit)).CostAtMost
      (program domain schedule scheduleFits 1) 0 := h
  let x : RunInput (ZMod 17) 3 1 16 (fun _ => Unit) :=
    ⟨oneInput, oneTr 0 0 (fun _ => 0), ()⟩
  have guard := bound.runWithCost_le x (.inl .guard)
  rw [runWithCost_reads] at guard
  simp [readBudget, readCost] at guard

-- The positive-cap hypothesis is necessary even for the zero polynomial.
example : (0 : CPolynomial (ZMod 17)).val.size ≤ 0 ∧
    ¬ (0 : CPolynomial (ZMod 17)).natDegree < 0 := ⟨le_rfl, Nat.not_lt_zero _⟩

end

/-! ## The exact price of input access on the eight-point example -/

section

open Extraction PFunctor FreeM

/-- One bit for the guard and five per field element, with no arithmetic or address
charges. This is the price of these reads in a fixed-width coding. -/
private def bits : Request 3 schedule 1 → ℕ
  | .guard => 1
  | _ => 5

-- Eight plus four word cells, two challenges, one coefficient and one guard cost 76 bits.
-- The implementation must agree on all inputs, including those with an oversized q.
example (B : ℕ) :
    (∃ code : FreeM (interface domain schedule scheduleFits 1
        (l := 8) (fun _ => Unit)).ops (Option (CPolynomial (ZMod 17))),
      (friStraightLineExtractor domain schedule scheduleFits 1 8
        (1 / 8) (5 / 16)).UniformlyRealizedBy
        (interface domain schedule scheduleFits 1 (fun _ => Unit)) code ∧
      WorstCaseCostBound code (Sum.elim bits (fun _ => 0)) B) ↔ 76 ≤ B := by
  erw [readBudget_iff domain schedule scheduleFits 1 (l := 8) (WitOut := fun _ => Unit)
    (fun _ => inferInstance) (1 / 8) (5 / 16) bits B,
    Request.sum_eq]
  simp only [bits, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

-- Even restricting the measured charges to accepting inputs, one actual execution
-- meets all four read coordinates simultaneously.
example {code : FreeM (interface domain schedule scheduleFits 1
      (l := 8) (fun _ => Unit)).ops (Option (CPolynomial (ZMod 17)))}
    (h : (friStraightLineExtractor domain schedule scheduleFits 1 8
      (1 / 8) (5 / 16)).UniformlyRealizedBy
      (interface domain schedule scheduleFits 1 (fun _ => Unit)) code) :
    ∃ x : RunInput (ZMod 17) 3 1 8 (fun _ => Unit),
      (oracleVerifier (fri domain schedule scheduleFits 1 8)).validAcceptance x.stmt x.tr Set.univ ∧
      readBudget 3 schedule 1 ≤
        ((interface domain schedule scheduleFits 1 (fun _ => Unit)).runWithCost code x).2 :=
  exists_accepting_readBudget_le domain schedule scheduleFits 1 (fun _ => inferInstance) h

-- Correctness only on accepted transcripts lets a reader skip the guard. This
-- differs from requiring correctness everywhere and measuring a passing run.
example {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
    (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) :
    let A := interface ω s hs d (l := l) (fun _ => Unit)
    let probe := fun r : Request n s d => if r.kind = .guard then 1 else 0
    ∃ code : FreeM A.ops (Option (CPolynomial F)),
      (∀ x : RunInput F n k l (fun _ => Unit),
        (oracleVerifier (fri ω s hs d l)).validAcceptance x.stmt x.tr Set.univ →
        A.run code x = A.run (program ω s hs d) x) ∧
      WorstCaseCostBound (spec := A.ops.B) code (Sum.elim probe (fun _ => 0)) 0 := by
  intro A probe
  let point := PointAt.direct ω
  let R := historyAccess ω s d point
  let tail := some <$> readTables ω s d point
  let M := compute ω s hs d
  refine ⟨R.postprocess M tail, ?_, ?_⟩
  · rintro x ⟨out, ok, _⟩
    obtain ⟨same, deg, _⟩ := (decisionOn_eq_some_iff ω s hs d x.stmt x.tr out).mp ok
    let y := extractionHistory s x.stmt x.tr
    have guard : R.answer y .guard = true := by
      change decide (y.1.2.val.size ≤ d.val) = true
      unfold y
      rw [same]
      exact decide_eq_true ((CPolynomial.size_le_iff_natDegree_lt _ d.pos).mpr deg)
    change (R.withLocal M).run (R.postprocess M tail) y =
      (R.withLocal M).run (R.postprocess M (readInput ω s d point)) y
    erw [Extractor.Access.run_postprocess, Extractor.Access.run_postprocess, readInput]
    erw [Extractor.Access.run_bind, Extractor.Access.run_lift, guard]
    rfl
  · intro path
    obtain ⟨p, h⟩ := R.exists_charge_postprocess_reads M tail probe path
    have step := charge_readInput_eq ω s d probe point ⟨true, p⟩
    change 1 + FreeM.Path.charge probe tail p = ∑ r, probe r at step
    rw [Request.sum_eq] at step
    simp [probe, Request.kind] at step
    exact h.trans_le step.le


end

/-! ### The price of reading the compiled proof -/

section

open Extraction

/-- Count the field elements read from the verifier log. -/
private def logPrice (r : Request 3 schedule 1) : ℕ := if r.kind = .challenge then 1 else 0

-- Two log reads are necessary even when all local computation and message reads are free.
example (B : ℕ) :
    let A := FoldLog.interface domain schedule scheduleFits 1 16 (WitOut := fun _ => Unit)
    let E := FoldLog.extractor domain schedule scheduleFits 1 16 (WitOut := fun _ => Unit)
    (∃ code : FreeM A.ops (Option (CPolynomial (ZMod 17))),
      E.UniformlyRealizedBy A code ∧
      WorstCaseCostBound (spec := A.ops.B) code (Sum.elim logPrice (fun _ => 0)) B) ↔
      2 ≤ B := by
  intro A E
  have src := FoldLog.extractor_toSR domain schedule scheduleFits 1 16 (1 / 8) (5 / 16)
    (WitOut := fun _ => Unit)
  have h := FoldLog.readBudget_iff domain schedule scheduleFits 1 (fun _ => inferInstance)
    (1 / 8) (5 / 16) E logPrice B
  rw [and_iff_right src, and_iff_right rfl, Request.sum_eq] at h
  exact h

-- Translation to state restoration forgets how an extractor handles a missing entry.
-- The complete-view extractor rejects an empty log. A field-only program cannot
-- implement that behavior and return the native answer on every compiler log.
example :
    let A := FoldLog.interface domain schedule scheduleFits 1 16 (WitOut := fun _ => Unit)
    let E := (friSRExtractor domain schedule scheduleFits 1 16 (1 / 8) (5 / 16)
      (WitOut := fun _ _ => Unit)).toNARG (WitOut := fun _ => Unit)
    ¬ ∃ code : FreeM A.ops (Option (CPolynomial (ZMod 17))), E.UniformlyRealizedBy A code := by
  rintro A E ⟨code, h⟩
  have eq := FoldLog.eq_extractor (fun _ => ()) h (SRExtractor.toSR_toNARG
    (WitOut := fun _ => Unit)
    (friSRExtractor domain schedule scheduleFits 1 16 (1 / 8) (5 / 16)))
  have bad := congrArg (fun e => (e oneInput ⟨onePath, ()⟩ () [] []).run) eq
  have missing : completeFromLog (ambient := ([]ₒ : OracleSpec PEmpty.{1}))
      oneInput onePath [] = none := rfl
  simp only [E, SRExtractor.toNARG, missing, FoldLog.extractor] at bad
  erw [OracleComp.pure_inj] at bad
  cases bad

end

/-! ## Ordering the same folds -/

section

open Extraction PFunctor FreeM

-- Descending order saves two word reads. The scan also checks two representatives
-- instead of four. Neither comparison requires selecting a transcript.
example (e : Equiv.Perm (Fin 2)) :
    Extraction.budget 3 (![1, 2] ∘ Tuple.sortDesc (![1, 2] : Fin 2 → ℕ+)) 1 ≤
      Extraction.budget 3 (![1, 2] ∘ e) 1 :=
  budget_sortDesc_le 3 _ 1 e

-- The missing fit condition would make the equality criterion false. Both later
-- exponents saturate at zero in this one-bit domain.
example :
    wordReads 1 ![2, 1] = wordReads 1 ![1, 2] ∧
    wordReads 3 ![2, 1] < wordReads 3 ![1, 2] := by
  decide +kernel

-- Reordering program budgets does not compare paths through different protocols.
-- The sorted schedule can be computed from its entries alone.
/-- info: ([2, 1], 10, 12) -/
#guard_msgs in
#eval
  let s : Fin 2 → ℕ+ := ![1, 2]
  let t := s ∘ Tuple.sortDesc s
  ((List.finRange 2).map (fun i => (t i).val), wordReads 3 t, wordReads 3 s)

end

/-! ### Changing the cost model of the fixed program

In a field of order 17 a fixed-width field reply takes five bits. The guard costs
one bit and local arithmetic costs zero. The measured family in the statement is
obtained from one program. Allowing the code to vary with the transcript would
invalidate the lower bound.
-/

section

open Extraction PFunctor FreeM

private def width : Cost →+ ℕ where
  toFun c := c (.inl .guard) +
    5 * (c (.inl .word) + c (.inl .challenge) + c (.inl .coefficient))
  map_zero' := rfl
  map_add' _ _ := by simp only [Pi.add_apply]; omega

private theorem width_mono : Monotone width := by
  intro c d le
  exact Nat.add_le_add (le _) (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (le _) (le _)) (le _)))

private theorem width_reads : width (readBudget 3 schedule 1) = 76 := rfl

private abbrev cells := interface domain schedule scheduleFits 1 (l := 8) (fun _ => Unit)

/-- The fixed extractor and decoder attain some error below 0.7 exactly when the budget
covers the guard and fifteen field replies. -/
theorem fixed_read_bits_iff (B : ℕ) :
    (∃ ε < (7 / 10 : ℝ≥0∞), ∃ code : FreeM cells.ops (Option (CPolynomial (ZMod 17))),
      OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources
        (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8))
        (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
        {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ unitDecoder
        (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16)) ε
        (fun x tr => (cells.oracleProgram code x tr).mapCost width) (fun _ _ => B)) ↔
      76 ≤ B := by
  have characterization (ε : ℝ≥0∞) := knowledgeSoundnessWithReadBudget_iff
    domain schedule scheduleFits 1 (1 / 8) (5 / 16) (WitOut := fun _ => Unit)
    (fun _ => inferInstance) (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
    Set.univ unitDecoder ε width width_mono (fun _ => rfl) B
  rw [← width_reads]
  constructor
  · rintro ⟨ε, _, code, h⟩
    exact ((characterization ε).mp ⟨code, h⟩).2
  · intro enough
    have h := fri_nonAdaptiveKnowledgeSoundnessWithUniformResources domain schedule
      scheduleFits 1 8 (1 / 8) (5 / 16) Set.univ unitDecoder
    exact ⟨_, error_lt, (characterization _).mpr ⟨h.1, enough⟩⟩

#print axioms fixed_read_bits_iff

/-- With positive probability the verifier accepts the prover's claim, the game and the
implementation return the same nonzero polynomial, and the program reads every address.
At these prices those requests cost at least 76 bits. -/
theorem fixed_read_bits_reachable
    {code : FreeM cells.ops (Option (CPolynomial (ZMod 17)))}
    (h : (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16)
      (WitOut := fun _ => Unit)).UniformlyRealizedBy cells code) :
    ∃ stmt, ∃ prover : OracleProverStrategy unifSpec (friProtocolSpec (ZMod 17) 3 1 8)
        (fun _ => Claim),
      0 < Pr{let z ← ((StatefulOracle.ofStateless
        ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩).experiment
        ((oracleVerifier (fri domain schedule scheduleFits 1 8)).extractionGame unitDecoder.reader
          (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
          stmt prover))}[
        let result := cells.runWithCost code ⟨stmt, z.1.1, ()⟩
        z.1.2.2 = some z.1.2.1 ∧ result.1 = z.2 ∧ (∃ p, p ≠ 0 ∧ z.2 = some p) ∧
        (∀ r : Request 3 schedule 1, Sum.inl r ∈ Path.positions code
          (Path.ofHandler (cells.answer ⟨stmt, z.1.1, ()⟩) code)) ∧
        76 ≤ width result.2] := by
  obtain ⟨x, y, p, _, nz, same, visits, paid, pos⟩ :=
    exists_prEvent_readBudget_le domain schedule scheduleFits 1 (fun _ => inferInstance)
      (fun y _ => y) unitDecoder.reader (fun _ _ _ _ => rfl) h
  refine ⟨x.stmt, OracleProverStrategy.ofTranscript _ x.tr (fun _ => y), ?_⟩
  obtain ⟨z, hz, rfl⟩ := (prEvent_pos_iff _ _).mp pos
  exact (prEvent_pos_iff _ _).mpr
    ⟨_, hz, rfl, same, ⟨p, nz, rfl⟩, visits, width_reads ▸ width_mono paid⟩

#print axioms fixed_read_bits_reachable

end

end Fri.KnowledgeTest
