/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.ExtractorAccess
public import VCVio.OracleComp.QueryTracking.ConsistentRun
import PolyFun.PFunctor.Free.Path.Observation

/-!
# When every completed extraction path is realized by a concrete input

A path may answer a repeated request differently each time. For a fixed read program
that repeats only queries with a unique reply, every path comes from one answer
function. If every such function describes a possible input, a bound on the instrumented
runs covers every path. Deterministic local arithmetic preserves this correspondence.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.Extractor.Access

open OracleComp PFunctor FreeM

variable {Input Kind α β : Type} (A : Access Input Kind)
  (M : MeasuredProgram α β (Kind → ℕ))

/-- Charging only the input requests gives the charge on one initial path, in order. -/
theorem exists_charge_postprocess_reads {C : Type*} [AddMonoid C] (code : FreeM A.ops α)
    (price : A.ops.A → C) (path : Path (A.postprocess M code)) :
    ∃ p : Path code,
      Path.charge (Sum.elim price (fun _ => 0)) (A.postprocess M code) path =
        Path.charge price code p := by
  obtain ⟨p, q, h, _⟩ := Path.exists_charge_bind_mapLens _ _ _ _ (c := price)
    (d := fun _ _ => (0 : C)) (e := Sum.elim price (fun _ => 0))
    (fun _ => rfl) (fun _ _ => rfl) path
  exact ⟨p, h.trans (by rw [Path.charge_const_zero, add_zero])⟩

/-- Any path that visits every input address pays the sum of the read prices at least once.
This holds even if the program interleaves reads and local computation. -/
theorem sum_le_charge_of_visits [Fintype A.ops.A] {C : Type*} [AddCommMonoid C] [Preorder C]
    [CanonicallyOrderedAdd C] (price : (A.withLocal M).ops.A → C)
    {γ : Type} {code : FreeM (A.withLocal M).ops γ} {p : Path code}
    (visits : ∀ r : A.ops.A, Sum.inl r ∈ Path.positions code p) :
    ∑ r : A.ops.A, price (.inl r) ≤ Path.charge price code p := by
  let e : A.ops.A ↪ (A.withLocal M).ops.A := ⟨Sum.inl, Sum.inl_injective⟩
  refine (Finset.sum_map Finset.univ e price).symm.trans_le ?_
  refine Path.sum_le_charge_of_subset_positions price _ ?_
  intro a ha
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp ha
  exact visits r

/-- Every path comes from some input if all answer functions are available and only
requests with a unique reply can repeat. Local operations have a unique reply. -/
theorem exists_input_postprocess [Nonempty Input] [DecidableEq A.ops.A]
    (code : FreeM A.ops α) (all : Function.Surjective A.answer)
    (once : ∀ op, ¬ Subsingleton (A.ops.B op) →
      ∀ p : Path code, Path.charge (fun i => if i = op then 1 else 0) code p ≤ 1)
    (unique : ∀ v op, Subsingleton (M.spec v op))
    (path : Path (A.postprocess M code)) :
    ∃ x, Path.ofHandler ((A.withLocal M).answer x) (A.postprocess M code) = path := by
  classical
  let B := A.withLocal M
  let t := A.postprocess M code
  let : ∀ op, Nonempty (B.ops.B op) := fun op => ⟨B.answer (Classical.arbitrary Input) op⟩
  have h : ∃ ans : QueryImpl B.ops.B Id,
      Path.ofHandler (fun i => (ans i).run) t = path := by
    apply (exists_ofHandler_eq_iff_consistent (spec := B.ops.B) t path).mpr
    apply consistent_trace_of_charge_le_one
    rintro (op | ⟨v, op⟩) notUnique
    · let c : A.ops.A → ℕ := fun i => if i = op then 1 else 0
      have eq : (fun i : B.ops.A => if i = Sum.inl op then 1 else 0) =
          Sum.elim c (fun _ => 0) := by
        funext i
        rcases i with i | i
        · exact if_congr Sum.inl_injective.eq_iff rfl rfl
        · simp
      rw [eq]
      obtain ⟨p, hp⟩ := A.exists_charge_postprocess_reads M code c path
      exact hp.trans_le (once op notUnique p)
    · exact (notUnique (unique v op)).elim
  obtain ⟨ans, eq⟩ := h
  obtain ⟨x, hx⟩ := all (fun i => (ans (.inl i)).run)
  have same : B.answer x = fun i => (ans i).run := by
    funext i
    rcases i with op | ⟨v, op⟩
    · exact congrFun hx op
    · exact (unique v op).elim _ _
  exact ⟨x, (congrArg (fun f => Path.ofHandler f t) same).trans eq⟩

/-- On a program with no unreachable completed paths, a bound on writer results is
equivalent to a bound on all paths. -/
theorem costAtMost_iff_forall_runWithCost {code : FreeM A.ops α}
    (realize : ∀ p : Path code, ∃ x, Path.ofHandler (A.answer x) code = p)
    (b : Kind → ℕ) :
    A.CostAtMost code b ↔ ∀ x, (A.runWithCost code x).2 ≤ b := by
  refine ⟨fun h => h.runWithCost_le, fun h p => ?_⟩
  obtain ⟨x, rfl⟩ := realize p
  simpa only [runWithCost_eq] using h x

end Interactive.Extractor.Access
