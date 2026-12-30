/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.MeasuredKnowledgeSoundness
public import VCVio.OracleComp.QueryTracking.IndexedLog

/-!
# One verifier log probe per Fiat–Shamir challenge

The compiled verifier records challenge answers in execution order, then the queries
of the decision phase. Each challenge node determines a position in that prefix.
The extractor checks the statement and the node at this position. A misplaced answer
can fail this check even when a search by key would find it later.

For a state-restoration extractor that ignores the verifier's decision log,
`SRExtractor.toIndexedNARG` recovers the same view on verifier logs and supplies
the prover's log unchanged. It has the same knowledge error at every query budget.
The cost includes one indexed probe per visited challenge, including a failing probe.
`prefix_subset_positions` proves that every successful full view needs each of these
cells if the reader is correct on arbitrary logs of the given length and the cell
type has two distinct elements.

If the input is known to be a reconstructed log, correctness on those logs
alone forces a read of each challenge with two possible answers. With this
hypothesis on every challenge, `verifierLog_budget_iff` gives the exact minimum
worst-case probe count.

A cell contains the entire query and reply. This can include a function-valued
statement, earlier messages or a vector of positions. Index calculation, list traversal,
key comparison and the size of a cell are outside the cost model.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {WitIn : Type} {WitOut : Transcript (ProtocolSpec.narg (Path protocol)) → Type}

local notation "World" => ambient + keyedChallengeSpec StmtIn protocol
local notation "compiled" => ProtocolSpec.narg (Path protocol)

universe u

open Interaction Interaction.TwoParty.Lens in
/-- Every path of the protocol records exactly one entry per challenge node. -/
theorem Generic.Transcript.length_challengeEntries {P : PFunctor.{u, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
    (tr : Generic.Transcript roles protocol) :
    tr.challengeEntries.length = (challengeNodesOn roles protocol tr.path).card := by
  induction protocol using FreeM.rec with
  | pure _ => rw [challengeNodesOn_pure, Finset.card_empty]; rfl
  | liftBind a next ih =>
    obtain ⟨x, tail⟩ := tr
    change _ = (challengeNodesOn roles (.liftBind a next)
      ⟨roles.toFunB a x, Generic.Transcript.path (roles := roles) tail⟩).card
    simp only [challengeEntries]
    split <;> rename_i h
    · rw [List.length_cons, List.length_map, card_challengeNodesOn_receiver h, ih]
    · rw [List.length_map, card_challengeNodesOn_sender h, ih]

/-- A plain challenge does not select the next branch. Its answer can change at
one index while the prover messages and the other challenge answers stay fixed. -/
theorem Generic.Transcript.exists_set_challenge (tr : Interactive.Transcript protocol)
    {e : Sigma (challengeSpec plainRoles protocol)} (he : e ∈ tr.challengeEntries)
    (value : challengeSpec plainRoles protocol e.1) :
    ∃ other : Interactive.Transcript protocol, other.path = tr.path ∧
      other.challengeEntries =
        tr.challengeEntries.set (ChallengeNode.entryIndex e.1) ⟨e.1, value⟩ := by
  induction protocol using FreeM.rec with
  | pure _ => exact False.elim (List.not_mem_nil he)
  | liftBind a rest ih =>
    obtain ⟨x, tail⟩ := tr
    cases a with
    | message X =>
      change Interactive.Transcript (rest x) at tail
      let lift := ChallengeNode.liftEntry (roles := plainRoles) (next := rest) x
      change e ∈ tail.challengeEntries.map lift at he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      obtain ⟨other, hp, update⟩ := ih x tail hf value
      refine ⟨⟨x, other⟩, congrArg (Sigma.mk x) hp, ?_⟩
      change other.challengeEntries.map lift = _
      rw [update, List.map_set]
      rfl
    | challenge C =>
      change Interactive.Transcript (rest ()) at tail
      let lift := ChallengeNode.liftEntry (roles := plainRoles) (next := rest) ()
      let first : Sigma (challengeSpec plainRoles (.liftBind (.challenge C) rest)) :=
        ⟨⟨.inl ⟨⟩, rfl⟩, x⟩
      change e ∈ first :: tail.challengeEntries.map lift at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨⟨value, tail⟩, rfl, rfl⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      obtain ⟨other, hp, update⟩ := ih () tail hf value
      refine ⟨⟨x, other⟩, congrArg (Sigma.mk ()) hp, ?_⟩
      change first :: other.challengeEntries.map lift =
        (first :: tail.challengeEntries.map lift).set (ChallengeNode.entryIndex f.1 + 1)
          ⟨(lift f).1, value⟩
      rw [update, List.map_set, List.set_cons_succ]
      rfl

namespace FiatShamir

/-- A single request for a raw cell of the verifier log. -/
abbrev cellInterface (spec : OracleSpec ι) : PFunctor.{0, 0} :=
  ⟨ℕ, fun _ => Option (Sigma spec)⟩

/-- The decision phase logs ambient queries. A cell from this phase cannot answer
a challenge request. -/
def challengeCell (ambient' : OracleSpec ι) (S : Type) (p : ProtocolSpec) :
    Lens (cellInterface (keyedChallengeSpec S p))
      (cellInterface (ambient' + keyedChallengeSpec S p)) where
  toFunA := id
  toFunB _ cell := cell.bind fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr key, value⟩ => some ⟨key, value⟩

/-- Even a reader promised a reconstructed verifier log must visit each challenge
with two possible replies. Correctness is only required over the views at one fixed
statement, prover path and decision suffix. -/
theorem mem_positions_verifierLog (stmt : StmtIn) {path : Path protocol}
    (view : TranscriptAt plainRoles protocol path) (decision : QueryLog ambient)
    (code : FreeM (cellInterface World) (Option (TranscriptAt plainRoles protocol path)))
    (correct : ∀ v : TranscriptAt plainRoles protocol path,
      code.output (Path.ofHandler (fun i : ℕ => (verifierLog stmt v decision)[i]?) code) =
        some v)
    {e : Sigma (challengeSpec plainRoles protocol)} (he : e ∈ view.val.challengeEntries)
    [two : Nontrivial (challengeSpec plainRoles protocol e.1)] :
    ChallengeNode.entryIndex e.1 ∈ Path.positions code
      (Path.ofHandler (fun i : ℕ => (verifierLog stmt view decision)[i]?) code) := by
  obtain ⟨value, ne⟩ := exists_ne e.2
  obtain ⟨tr, hp, changed⟩ := view.val.exists_set_challenge he value
  let other : TranscriptAt plainRoles protocol path := ⟨tr, hp.trans view.property⟩
  have hi := (List.getElem?_eq_some_iff.mp (view.val.getElem?_challengeEntries he)).choose
  have set : verifierLog stmt other decision =
      (verifierLog stmt view decision).set (ChallengeNode.entryIndex e.1)
        ⟨.inr (stmt, e.1), value⟩ := by
    simp only [verifierLog, QueryLog.inr, other, changed, List.map_set]
    rw [List.set_append_left _ _ (by simpa only [List.length_map] using hi)]
  by_contra miss
  have same : other = view := by
    apply Option.some.inj
    rw [← correct other, ← correct view, set]
    congr 1
    apply Path.ofHandler_eq_of_agree_positions
    intro j hj
    exact List.getElem?_set_ne (i := ChallengeNode.entryIndex e.1) (j := j)
      fun eq => miss (eq ▸ hj)
  change other.val.challengeEntries = _ at changed
  rw [same] at changed
  have atIndex := congrArg (fun xs => xs[ChallengeNode.entryIndex e.1]?) changed
  rw [view.val.getElem?_challengeEntries he, List.getElem?_set_self hi] at atIndex
  exact ne (eq_of_heq (Sigma.mk.inj (Option.some.inj atIndex.symm)).2)

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]

variable (ambient) in
/-- Replace each challenge read with a probe at the node's index. Check the statement
and the node before using the answer. -/
def indexedReader (stmt : StmtIn) : Lens (readInterface protocol) (cellInterface World) :=
  challengeCell ambient StmtIn protocol ∘ₗ
    QueryLog.indexedLens (keyedChallengeSpec StmtIn protocol) (Prod.mk stmt)
      ChallengeNode.entryIndex

/-- Recover the view using the positions prescribed by the protocol. -/
def completeIndexed (stmt : StmtIn) (path : Path protocol) (log : QueryLog World) :
    Option (TranscriptAt plainRoles protocol path) :=
  completeWith protocol path fun q =>
    (indexedReader ambient stmt).toFunB q log[ChallengeNode.entryIndex q]?

/-- Recovery requires exactly the challenge entries of the candidate view at their
prescribed addresses. It puts no condition on later cells. -/
theorem completeIndexed_eq_some_iff (stmt : StmtIn) {path : Path protocol} (log : QueryLog World)
    (view : TranscriptAt plainRoles protocol path) :
    completeIndexed stmt path log = some view ↔
      ∀ e ∈ view.val.challengeEntries,
        log[ChallengeNode.entryIndex e.1]? = some ⟨.inr (stmt, e.1), e.2⟩ := by
  rw [completeIndexed, completeWith_eq_some_iff]
  refine forall₂_congr fun e _ => ?_
  unfold indexedReader Lens.comp
  simp only [Function.comp_apply]
  rw [QueryLog.indexedLens_eq_some_iff (spec := keyedChallengeSpec StmtIn protocol)
    (Prod.mk stmt) ChallengeNode.entryIndex e.1 _ e.2]
  rcases log[ChallengeNode.entryIndex e.1]? with _ | ⟨_ | key, y⟩ <;>
    simp [challengeCell]

/-- A log recovers a view exactly when it starts with all that view's challenge entries.
The suffix can contain arbitrary entries. -/
theorem completeIndexed_iff_prefix (stmt : StmtIn) {path : Path protocol} (log : QueryLog World)
    (view : TranscriptAt plainRoles protocol path) :
    completeIndexed stmt path log = some view ↔
      (verifierLog stmt view ([] : QueryLog ambient)).IsPrefix log := by
  let tag (e : Sigma (challengeSpec plainRoles protocol)) : Sigma World :=
    ⟨.inr (stmt, e.1), e.2⟩
  have eq : verifierLog stmt view ([] : QueryLog ambient) =
      view.val.challengeEntries.map tag := by
    simp only [verifierLog, QueryLog.inl, QueryLog.inr, List.map_nil]
    rw [List.append_nil, List.map_map]
    rfl
  rw [completeIndexed_eq_some_iff, eq, List.prefix_iff_getElem?]
  constructor
  · intro read i hi
    rw [List.getElem_map]
    rw [List.length_map] at hi
    have idx := congrArg (fun xs => xs[i]?) view.val.map_entryIndex_challengeEntries
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_range hi] at idx
    have hit := read _ (List.getElem_mem hi)
    rw [Option.some.inj idx] at hit
    exact hit
  · intro pre e he
    obtain ⟨hlt, eq⟩ := List.getElem?_eq_some_iff.mp (view.val.getElem?_challengeEntries he)
    have hit := pre _ (by rw [List.length_map]; exact hlt)
    rw [List.getElem_map, eq] at hit
    exact hit

/-- The compiled verifier puts the challenge entries before the decision log. -/
theorem completeIndexed_verifierLog (stmt : StmtIn) {path : Path protocol}
    (view : TranscriptAt plainRoles protocol path) (decision : QueryLog ambient) :
    completeIndexed stmt path (verifierLog stmt view decision) = some view := by
  rw [completeIndexed_iff_prefix]
  simp only [verifierLog, QueryLog.inl, List.map_nil]
  rw [List.append_nil]
  exact List.prefix_append _ _

/-- Every successful indexed read agrees with the keyed reader, even if the suffix
contains conflicting answers. -/
theorem completeFromLog_of_completeIndexed {stmt : StmtIn} {path : Path protocol}
    {log : QueryLog World} {view : TranscriptAt plainRoles protocol path}
    (h : completeIndexed stmt path log = some view) :
    completeFromLog stmt path log = some view := by
  obtain ⟨suffix, rfl⟩ := (completeIndexed_iff_prefix stmt log view).mp h
  have first := completeFromLog_verifierLog stmt view ([] : QueryLog ambient)
  rw [completeFromLog, complete, simulateQ_completeWith, completeWith_eq_some_iff] at first ⊢
  intro e he
  specialize first e he
  simp only [keyByStatement, simulateQ_spec_query, QueryCache.toPartialImpl_apply] at first ⊢
  simp only [QueryCache.toFn_ofFn] at first ⊢
  rw [QueryLog.snd_append, QueryLog.lookup?_append, first]

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A compiler log contains one entry per challenge followed by the decision queries. -/
theorem length_verifierLog (stmt : StmtIn) {path : Path protocol}
    (view : TranscriptAt plainRoles protocol path) (decision : QueryLog ambient) :
    (verifierLog stmt view decision).length =
      (challengeNodesOn plainRoles protocol path).card + decision.length := by
  simp only [verifierLog, QueryLog.inr, QueryLog.inl, List.length_append, List.length_map,
    Generic.Transcript.length_challengeEntries, view.property]

/-- A successful read has at least one cell available per challenge. -/
theorem card_challengeNodesOn_le_length {stmt : StmtIn} {path : Path protocol}
    {log : QueryLog World} {view : TranscriptAt plainRoles protocol path}
    (ok : completeIndexed stmt path log = some view) :
    (challengeNodesOn plainRoles protocol path).card ≤ log.length := by
  have len := ((completeIndexed_iff_prefix stmt log view).mp ok).length_le
  rwa [length_verifierLog, List.length_nil, Nat.add_zero] at len

/-- Every correct reader of the complete view must probe each prefix cell on every
success, even with the length of the log given in advance. Changing just that cell
rules out the same view. This assumes correctness on all logs of this length, including
those outside the image of the compiler. -/
theorem prefix_subset_positions [Nontrivial (Sigma World)] {stmt : StmtIn} {path : Path protocol}
    {log : QueryLog World} {view : TranscriptAt plainRoles protocol path}
    (ok : completeIndexed stmt path log = some view)
    (code : FreeM (cellInterface World) (Option (TranscriptAt plainRoles protocol path)))
    (correct : ∀ other : QueryLog World, other.length = log.length →
      code.output (Path.ofHandler (fun i : ℕ => other[i]?) code) =
        completeIndexed stmt path other) :
    List.range (challengeNodesOn plainRoles protocol path).card ⊆
      Path.positions code (Path.ofHandler (fun i : ℕ => log[i]?) code) := by
  intro i hi
  by_contra miss
  let expected := verifierLog stmt view ([] : QueryLog ambient)
  have he : i < expected.length := by
    unfold expected
    rw [length_verifierLog, List.length_nil, Nat.add_zero]
    exact List.mem_range.mp hi
  obtain ⟨cell, ne⟩ := exists_ne expected[i]
  have hl := (List.mem_range.mp hi).trans_le (card_challengeNodesOn_le_length ok)
  have changed : completeIndexed stmt path (log.set i cell) = some view := by
    rw [← correct _ List.length_set]
    rw [Path.ofHandler_eq_of_agree_positions (fun j : ℕ => log[j]?) _ code ?_, correct _ rfl, ok]
    intro j hj
    exact List.getElem?_set_ne (i := i) (j := j) fun eq => miss (eq ▸ hj)
  have atIndex := (List.prefix_iff_getElem?.mp
    ((completeIndexed_iff_prefix stmt _ view).mp changed)) i he
  rw [List.getElem?_set_self hl] at atIndex
  exact ne (Option.some.inj atIndex)

end FiatShamir

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Recover the view by position and pass the output witness and original prover log
to the SR extractor. The decision log is empty. -/
def SRExtractor.toIndexedNARG
    (E : SRExtractor ambient StmtIn protocol WitIn (fun _ path => WitOut ⟨path, ()⟩)) :
    Extractor.StraightLine World compiled StmtIn WitIn WitOut :=
  fun stmt ⟨path, ()⟩ out proverLog verifyLog =>
    match FiatShamir.completeIndexed stmt path verifyLog with
    | none => failure
    | some view => E.extract stmt path view out proverLog []

/-- The indexed extractor converts back to the given SR extractor if it ignores the
decision log. This uses only logs produced by the verifier. -/
theorem SRExtractor.toSR_toIndexedNARG
    (E : SRExtractor ambient StmtIn protocol WitIn (fun _ path => WitOut ⟨path, ()⟩))
    (hlog : ∀ x p t w l d, E.extract x p t w l [] = E.extract x p t w l d) :
    E.toIndexedNARG.toSR = E := by
  cases E with
  | mk extract =>
    unfold Extractor.StraightLine.toSR
    congr 1
    funext stmt path view out log decision
    simp only [toIndexedNARG, FiatShamir.completeIndexed_verifierLog]
    exact hlog stmt path view out log decision

namespace FiatShamir

/-- The reading program depends only on the public statement and path. The verifier log
is available solely through indexed probes, including the probe that detects a bad key. -/
def indexedView (ambient' : OracleSpec ι) (stmt : StmtIn) (path : Path protocol) :
    FreeM (cellInterface (ambient' + keyedChallengeSpec StmtIn protocol))
      (Option (TranscriptAt plainRoles protocol path)) :=
  (readView protocol path).mapLens (indexedReader ambient' stmt)

/-- The reading program computes indexed completion on every log. -/
theorem liftM_indexedView (stmt : StmtIn) (path : Path protocol) (log : QueryLog World) :
    ((indexedView ambient stmt path).liftM (P := cellInterface World) (m := Id)
      (fun i : ℕ => log[i]?)).run =
      completeIndexed stmt path log := by
  rw [indexedView, FreeM.liftM_mapLens]
  exact liftM_readView path (fun q =>
    (indexedReader ambient stmt).toFunB q log[ChallengeNode.entryIndex q]?)

/-- The reading phase of the compiled extractor. No decision log is forwarded. -/
def indexedViewProgram {ω : Type} (price : ω) (stmt : StmtIn) (path : Path protocol) :
    MeasuredProgram (WitOut ⟨path, ()⟩ × QueryLog World × QueryLog World)
      (Option (srInput (ambient := ambient) (WitOut := WitOut) stmt path)) ω where
  View := WitOut ⟨path, ()⟩ × QueryLog World × QueryLog World
  view := id
  Op := ℕ
  spec _ _ := Option (Sigma World)
  program x := Option.map (fun view => ⟨view, (x.1, x.2.1, [])⟩) <$> indexedView ambient stmt path
  answer x i := x.2.2[i]?
  cost _ := price

theorem run_indexedViewProgram {ω : Type} (price : ω) (stmt : StmtIn) (path : Path protocol)
    (x : WitOut ⟨path, ()⟩ × QueryLog World × QueryLog World) :
    (indexedViewProgram price stmt path).run x =
      (completeIndexed stmt path x.2.2).map
        fun view => ⟨view, (x.1, x.2.1, [])⟩ := by
  simp only [MeasuredProgram.run, indexedViewProgram, FreeM.liftM_map]
  exact congrArg (Option.map fun view => (⟨view, (x.1, x.2.1, [])⟩ : srInput stmt path))
    (liftM_indexedView stmt path x.2.2)

/-- Charge raw log probes, then run the measured SR extractor on the recovered view. -/
def indexedExtractorProgram {ω : Type} (price : ω)
    (program : SRExtractor.Program ambient StmtIn protocol WitIn
      (fun _ path => WitOut ⟨path, ()⟩) ω) :
    Extractor.StraightLine.LogProgram World compiled StmtIn WitIn WitOut ω
  | stmt, ⟨path, ()⟩ =>
    (MeasuredProgram.sigma fun view => program stmt path view).optionBind.comp
      (indexedViewProgram price stmt path)

section

variable {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]

/-- Reading by position costs at most one probe per challenge, including the probe that
detects a bad cell. -/
theorem charge_indexedView_le {price : ω} (hp : 0 ≤ price) (stmt : StmtIn)
    (path : Path protocol) (p : Path (indexedView ambient stmt path)) :
    Path.charge (fun _ => price) (indexedView ambient stmt path) p ≤
      (challengeNodesOn plainRoles protocol path).card • price := by
  refine (Path.charge_pullMapLens (indexedReader ambient stmt) (d := fun _ => price)
    (readView protocol path) p).trans_le ?_
  exact charge_readView_le hp path _

/-- A path-independent bound for the reading phase. -/
theorem indexedViewProgram_costAtMost {price : ω} (hp : 0 ≤ price) {k : ℕ}
    (hc : ∀ p, (challengeNodesOn plainRoles protocol p).card ≤ k)
    (stmt : StmtIn) (path : Path protocol) :
    (indexedViewProgram (ambient := ambient) (WitOut := WitOut) price stmt path).CostAtMost
      (k • price) := by
  intro x p
  refine (Path.charge_pullMap _ _ p).trans_le ?_
  exact (charge_indexedView_le hp stmt path _).trans (nsmul_le_nsmul_left hp (hc path))

end

/-- Every successful path of the indexed reader costs exactly one probe per challenge.
The equality holds even for replies that do not come from a log. -/
theorem charge_indexedView_of_success {ω : Type} [AddMonoid ω] (price : ω)
    (stmt : StmtIn) (path : Path protocol) (p : Path (indexedView ambient stmt path))
    (h : PFunctor.FreeM.output (indexedView ambient stmt path) p ≠ none) :
    Path.charge (fun _ => price) (indexedView ambient stmt path) p =
      (challengeNodesOn plainRoles protocol path).card • price := by
  refine (Path.charge_pullMapLens (indexedReader ambient stmt) (d := fun _ => price)
    (readView protocol path) p).trans (charge_readView_of_success price path _ ?_)
  exact ne_of_eq_of_ne (Path.output_pullMapLens (indexedReader ambient stmt)
    (readView protocol path) p) h

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Given one view at which every challenge has two possible replies, the
minimum worst-case number of cell probes is the number of challenges. The
reader only has to reconstruct views with these messages and this decision log.
Use `indexedView` with decidable key equality to execute the upper bound. -/
theorem verifierLog_budget_iff
    (stmt : StmtIn) {path : Path protocol}
    (view : TranscriptAt plainRoles protocol path) (decision : QueryLog ambient)
    (varies : ∀ e ∈ view.val.challengeEntries, Nontrivial (challengeSpec plainRoles protocol e.1))
    (budget : ℕ) :
    (∃ code : FreeM (cellInterface World) (Option (TranscriptAt plainRoles protocol path)),
      (∀ v : TranscriptAt plainRoles protocol path,
        code.output (Path.ofHandler (fun i : ℕ => (verifierLog stmt v decision)[i]?) code) =
          some v) ∧
      ∀ p : Path code, Path.length code p ≤ budget) ↔
      (challengeNodesOn plainRoles protocol path).card ≤ budget := by
  constructor
  · rintro ⟨code, correct, bound⟩
    let p := Path.ofHandler (fun i : ℕ => (verifierLog stmt view decision)[i]?) code
    refine le_trans ?_ (bound p)
    have len := view.val.length_challengeEntries
    rw [view.property] at len
    rw [Path.length_eq_length_trace, ← TraceList.length_positions, ← len]
    refine (List.length_range (n := view.val.challengeEntries.length)).symm.le.trans
      (List.nodup_range.length_le_of_subset ?_)
    rw [← view.val.map_entryIndex_challengeEntries]
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    exact mem_positions_verifierLog stmt view decision code correct he (two := varies e he)
  · intro enough
    classical
    refine ⟨indexedView ambient stmt path, fun v => ?_, fun p => ?_⟩
    · rw [PFunctor.FreeM.output_ofHandler]
      exact (liftM_indexedView stmt path _).trans (completeIndexed_verifierLog stmt v decision)
    · rw [Path.length_eq_charge_one]
      exact (charge_indexedView_le (Nat.zero_le 1) stmt path p).trans (by simpa using enough)

private theorem indexedViewProgram_outputWithin {ω : Type}
    (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts] (price : ω) (stmt : StmtIn) (path : Path protocol) :
    (indexedViewProgram (ambient := ambient) (WitOut := WitOut) price stmt path).OutputWithin
      (fun x => NARG.countedQueries counts x.2.1) (srInputSize counts) id := fun x p =>
  srInputSize_output_le counts (x.1, x.2.1, []) (indexedView ambient stmt path) p

end FiatShamir

/-- The measured implementation agrees on every input, including a missing answer. -/
theorem SRExtractor.toIndexedNARG_realizedByLogProgram {ω : Type}
    {E : SRExtractor ambient StmtIn protocol WitIn (fun _ path => WitOut ⟨path, ()⟩)}
    {program : SRExtractor.Program ambient StmtIn protocol WitIn
      (fun _ path => WitOut ⟨path, ()⟩) ω}
    (h : E.RealizedBy program) (price : ω) :
    E.toIndexedNARG.RealizedByLogProgram (FiatShamir.indexedExtractorProgram price program) := by
  rintro stmt ⟨path, ⟨⟩⟩ out proveLog verifyLog
  change _ = pure (((MeasuredProgram.sigma fun view => program stmt path view).optionBind.comp
    (FiatShamir.indexedViewProgram price stmt path)).run (out, proveLog, verifyLog))
  rw [MeasuredProgram.run_comp, FiatShamir.run_indexedViewProgram, MeasuredProgram.run_optionBind]
  simp only [SRExtractor.toIndexedNARG]
  cases FiatShamir.completeIndexed stmt path verifyLog with
  | none => rfl
  | some view =>
    rw [Option.map_some, Option.bind_some, MeasuredProgram.run_sigma]
    exact h stmt path view out proveLog []

variable [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  (world : StatefulOracle unifSpec ambient) (V : Verifier ambient protocol StmtIn StmtOut)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]
  {ProverOut : Transcript (ProtocolSpec.narg (Path protocol)) → Type} {DecodedWit : Type}
  {outputRelation : Set (StmtOut × DecodedWit)}

local notation "Decoder" => StmtIn → Extractor.OutputDecoder (protocol := compiled)
    (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit

/-- Fiat–Shamir extraction for a source extractor that ignores the decision log. Each raw
cell probe costs `price`. The error is unchanged at every prover budget. -/
theorem Verifier.fiatShamir_knowledgeSoundnessWithResources_of_indexed
    {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    (inputRelation : Set (StmtIn × WitIn)) (D : Decoder)
    {E : SRExtractor ambient StmtIn protocol WitIn (fun _ path => WitOut ⟨path, ()⟩)}
    {error : ℕ → ℝ≥0∞}
    {program : SRExtractor.Program ambient StmtIn protocol WitIn
      (fun _ path => WitOut ⟨path, ()⟩) ω}
    {budget : ℕ → StmtIn → ω}
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation
      (FiatShamir.srClaim D) (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E error program
      budget)
    (hlog : ∀ x p t w l d, E.extract x p t w l [] = E.extract x p t w l d)
    (hmono : ∀ stmt, Monotone fun n => budget n stmt) (hzero : ∀ stmt, 0 ≤ budget 0 stmt)
    {price : ω} (hp : 0 ≤ price) {k : ℕ}
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    NARG.Verifier.knowledgeSoundnessWithResources V.fiatShamir (world.prod (.cached _)) counts
      inputRelation outputRelation D E.toIndexedNARG error
      (FiatShamir.indexedExtractorProgram price program)
      (fun n stmt => k • price + budget n stmt) := by
  refine ⟨fun q => ?_, SRExtractor.toIndexedNARG_realizedByLogProgram h.2.1 price, ?_⟩
  · apply (V.fiatShamir_knowledgeSoundness_iff_sr world counts q inputRelation D E.toIndexedNARG
      (error q)).mpr
    rw [SRExtractor.toSR_toIndexedNARG E hlog]
    exact h.1 q
  · rintro stmt ⟨path, ⟨⟩⟩
    have houter := FiatShamir.costWithin_of_view (program := program) (counts := counts)
      (h.2.2 stmt path) (hzero stmt)
    exact houter.comp (hmono stmt)
      ((FiatShamir.indexedViewProgram_costAtMost hp hcount stmt path).costWithin _)
      (FiatShamir.indexedViewProgram_outputWithin counts price stmt path)

end Interactive
