/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cost.Measured
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Fixed programs with charged access to their inputs

A program over `Extractor.Access` receives the input only through answers to operations.
The program, the types of the answers and the price list are fixed before any input is supplied.
An operation that costs zero must give the same answer on every input.

`Access.run_eq_of_agree` shows what a budget lets a program distinguish. Two inputs give
the same result if they agree on the answers to all operations affordable within the budget.
In particular, a program with budget zero returns a constant.

The choice of operations still matters. A field lookup and a request for the entire witness
can each cost one in different interfaces. The budget counts declared operations only. It
excludes the work of implementing the answers and all computation between operations.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.Extractor

open PFunctor FreeM

/-- The information supplied by an operation and the price of asking for it. A free operation
can inspect its arguments, but the answer is independent of the input. -/
structure Access (Input Kind : Type) where
  /-- Operation names and their response types. -/
  ops : PFunctor.{0, 0}
  /-- The handler alone receives the runtime input. -/
  answer : Input → (op : ops.A) → ops.B op
  /-- Each operation has a fixed price in every coordinate. -/
  cost : ops.A → Kind → ℕ
  /-- No input information comes for free. -/
  zero_eq : ∀ op, cost op = 0 → ∀ x y, answer x op = answer y op

namespace Access

variable {Input Kind α β : Type} (A : Access Input Kind)

/-- Supply the input to the handler and execute the fixed program. -/
def run (code : FreeM A.ops α) (x : Input) : α :=
  (code.liftM fun op => (pure (A.answer x op) : Id _)).run

/-- Every path through the fixed program fits `budget`, even if no input gives that sequence
of answers. -/
def CostAtMost (code : FreeM A.ops α) (budget : Kind → ℕ) : Prop :=
  ∀ path : Path code, Path.charge A.cost code path ≤ budget

/-- Package the program and handler using PolyFun's unrestricted interface. Its input view
determines only the answers. -/
def measured (code : FreeM A.ops α) : MeasuredProgram Input α (Kind → ℕ) where
  View := Input
  view := id
  Op := A.ops.A
  spec _ := A.ops.B
  program _ := code
  answer := A.answer
  cost := A.cost

theorem measured_run (code : FreeM A.ops α) (x : Input) : (A.measured code).run x = A.run code x :=
  rfl

variable {A} {code : FreeM A.ops α} {budget : Kind → ℕ}

theorem CostAtMost.measured (h : A.CostAtMost code budget) :
    (A.measured code).CostAtMost budget :=
  fun _ => h

theorem CostAtMost.mono (h : A.CostAtMost code budget)
    {larger : Kind → ℕ} (hle : budget ≤ larger) : A.CostAtMost code larger :=
  fun p => (h p).trans hle

theorem CostAtMost.bind {f : α → FreeM A.ops β} {B : Kind → ℕ}
    (h : A.CostAtMost code budget) (hf : ∀ a, A.CostAtMost (f a) B) :
    A.CostAtMost (code >>= f) (budget + B) := by
  intro p
  exact (Path.charge_splitBind (c := A.cost) code f p).trans_le
    (add_le_add (h _) (hf _ _))

theorem CostAtMost.map (h : A.CostAtMost code budget) (f : α → β) :
    A.CostAtMost (f <$> code) budget :=
  fun p => (Path.charge_pullMap (c := A.cost) f code p).trans_le (h _)

variable (A)

@[simp]
theorem run_pure (a : α) (x : Input) : A.run (pure a) x = a := rfl

@[simp]
theorem run_bind (code : FreeM A.ops α) (f : α → FreeM A.ops β) (x : Input) :
    A.run (code >>= f) x = A.run (f (A.run code x)) x := by
  simp only [run, FreeM.liftM_bind]
  rfl

@[simp]
theorem run_lift (op : A.ops.A) (x : Input) : A.run (FreeM.lift op) x = A.answer x op :=
  rfl

/-- A bound for the program that requests no operation. -/
theorem costAtMost_pure (a : α) : A.CostAtMost (pure a) 0 :=
  fun _ => le_rfl

/-- A single request costs its declared price. -/
theorem costAtMost_lift (op : A.ops.A) : A.CostAtMost (FreeM.lift op) (A.cost op) := by
  rintro ⟨_, _⟩
  exact le_of_eq (add_zero _)

@[simp]
theorem run_map (f : α → β) (code : FreeM A.ops α) (x : Input) :
    A.run (f <$> code) x = f (A.run code x) := by
  rw [← LawfulMonad.bind_pure_comp, run_bind, run_pure]

@[simp]
theorem run_ofFnM {n : ℕ} (f : Fin n → FreeM A.ops α) (x : Input) :
    A.run (Vector.ofFnM f) x = Vector.ofFn fun i => A.run (f i) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFn_succ, run_bind, ih, run_bind, run_pure]
    rfl

/-- A vector of computations costs at most the sum of the individual budgets. -/
theorem costAtMost_ofFnM {n : ℕ} (f : Fin n → FreeM A.ops α) (B : Fin n → Kind → ℕ)
    (hf : ∀ i, A.CostAtMost (f i) (B i)) :
    A.CostAtMost (Vector.ofFnM f) (∑ i, B i) := by
  induction n with
  | zero => simpa using A.costAtMost_pure (#v[] : Vector α 0)
  | succ n ih =>
    rw [Vector.ofFnM_succ, Fin.sum_univ_castSucc]
    refine (ih _ _ fun i => hf i.castSucc).bind ?_
    intro v
    rw [LawfulMonad.bind_pure_comp]
    exact (hf _).map _

/-- If two inputs agree on all individually affordable operations, the program cannot
distinguish them. This holds even when later operations depend on earlier answers. -/
theorem run_eq_of_agree (h : A.CostAtMost code budget) (x y : Input)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    A.run code x = A.run code y := by
  induction code using FreeM.rec with
  | pure a => rfl
  | liftBind op next ih =>
    have price : A.cost op ≤ budget := by
      let path := Path.ofHandler (A.answer x) (next (A.answer x op))
      exact le_self_add.trans (h ⟨A.answer x op, path⟩)
    change A.run (next (A.answer x op)) x = A.run (next (A.answer y op)) y
    rw [agree op price]
    exact ih _ fun path => le_add_self.trans (h ⟨_, path⟩)

/-- Every program that fits the zero budget gives the same result on every input. -/
theorem run_eq_of_zero (h : A.CostAtMost code 0) (x y : Input) :
    A.run code x = A.run code y :=
  A.run_eq_of_agree h x y fun op hop => A.zero_eq op (le_zero_iff.mp hop) x y

/-! ## Local computation on the results of charged reads -/

variable (M : MeasuredProgram α β (Kind → ℕ))

/-- Combine the access operations with those of a local measured program. A local operation
carries the view on which it runs. Its answer has no further access to the input. -/
def withLocal : Access Input Kind where
  ops := ⟨A.ops.A ⊕ (Σ _ : M.View, M.Op), fun
    | .inl op => A.ops.B op
    | .inr ⟨v, op⟩ => M.spec v op⟩
  answer x
    | .inl op => A.answer x op
    | .inr ⟨v, op⟩ => M.answer v op
  cost
    | .inl op => A.cost op
    | .inr ⟨_, op⟩ => M.cost op
  zero_eq
    | .inl op => A.zero_eq op
    | .inr _ => fun _ _ _ => rfl

/-- Run a fixed access program and give its result to a measured local computation. The
local program's uncharged view is a function only of what the first program returned. -/
def postprocess (code : FreeM A.ops α) : FreeM (A.withLocal M).ops β := do
  let a ← code.mapLens (Q := (A.withLocal M).ops) ⟨Sum.inl, fun _ b => b⟩
  (M.program (M.view a)).mapLens ⟨fun op => Sum.inr ⟨M.view a, op⟩, fun _ b => b⟩

theorem run_postprocess (code : FreeM A.ops α) (x : Input) :
    (A.withLocal M).run (A.postprocess M code) x = M.run (A.run code x) := by
  simp only [run, postprocess, FreeM.liftM_bind, FreeM.liftM_mapLens]
  rfl

/-- The two path budgets add, including for views selected by any sequence of answers. -/
theorem costAtMost_postprocess {code : FreeM A.ops α} {B : Kind → ℕ}
    (h : A.CostAtMost code budget) (hM : M.CostAtMost B) :
    (A.withLocal M).CostAtMost (A.postprocess M code) (budget + B) :=
  Path.charge_bind_mapLens_le _ _ _ _ (fun _ => rfl) (fun _ _ => rfl) h
    fun a => hM (M.view a)

end Access
end Interactive.Extractor
