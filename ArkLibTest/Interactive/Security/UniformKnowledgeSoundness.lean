/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import ArkLib.Interactive.Security.UniformKnowledgeSoundness

/-!
# A plain extractor with log access

The output witness selects a log. A single program reads that bit and then asks if the
selected log is empty. The original measured contract cannot realize this extractor because
it supplies the program with no logs.

Parts of this file were produced with Codex.
-/

namespace Interactive.UniformTest

open Interaction OracleComp OracleSpec PFunctor FreeM

variable {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)

private def extractor : Extractor.StraightLine ambient protocol Unit Bool (fun _ => Bool) :=
  fun _ _ out lp lv => pure (if out then lv.isEmpty else lp.isEmpty)

private inductive Read
  | witness
  | empty (verifier : Bool)

private def access :
    Extractor.Access (Extractor.PlainInput ambient protocol Unit (fun _ => Bool)) Unit where
  ops := ⟨Read, fun _ => Bool⟩
  answer x
    | .witness => x.out
    | .empty true => x.verifyLog.isEmpty
    | .empty false => x.proveLog.isEmpty
  cost _ _ := 1
  zero_eq _ h := by
    have := congrFun h ()
    contradiction

private def program : FreeM (access ambient protocol).ops (Option Bool) := do
  let verifier ← FreeM.lift (P := (access ambient protocol).ops) .witness
  some <$> FreeM.lift (P := (access ambient protocol).ops) (.empty verifier)

example : (extractor ambient protocol).UniformlyRealizedBy (access ambient protocol)
    (program ambient protocol) := by
  intro stmt tr out lp lv
  cases out <;> rfl

example : (access ambient protocol).CostAtMost (program ambient protocol) (fun _ => 2) :=
  ((access ambient protocol).costAtMost_lift .witness).bind (B := fun _ => 1)
    fun v => ((access ambient protocol).costAtMost_lift (.empty v)).map some

-- Whichever log the witness selects, the writer records two requests.
example (tr : Transcript protocol) (out : Bool) (lp lv : QueryLog ambient) :
    (access ambient protocol).runWithCost (program ambient protocol) ⟨(), tr, out, lp, lv⟩ =
      (some (if out then lv.isEmpty else lp.isEmpty), fun _ => 2) := by
  cases out <;> rfl

-- Only the verifier logged a call. Switching the selected log changes the result.
/-- info: [(some true, 2), (some false, 2)] -/
#guard_msgs in
#eval [false, true].map fun out =>
  let A := access unifSpec (.pure ⟨⟩)
  let code := program unifSpec (.pure ⟨⟩)
  let (result, cost) := A.runWithCost code ⟨(), ⟨⟩, out, [], [⟨0, (0 : Fin 1)⟩]⟩
  (result, cost ())

-- Log independence in the plain bridge is necessary. Keep every other input fixed.
example {ω : Type} (tr : Transcript protocol) (entry : (t : ambient.Domain) × ambient.Range t)
    (P : Extractor.StraightLineProgram plainRoles protocol Unit Bool (fun _ => Bool) ω) :
    ¬ (extractor ambient protocol).RealizedBy P := by
  intro h
  have he := (h () tr true [] []).trans (h () tr true [] [entry]).symm
  change (pure (some true) : OracleComp (unifSpec + ambient) _) = pure (some false) at he
  rw [OracleComp.pure_inj] at he
  contradiction

end Interactive.UniformTest
