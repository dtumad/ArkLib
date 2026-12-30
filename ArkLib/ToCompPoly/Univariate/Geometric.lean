/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ToCompPoly.Univariate.ArithmeticCost

/-!
# Generating a geometric progression with a measured field program

Each successive entry uses the preceding one and a single multiplication.
The metadata count is one tick per emitted entry.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace CompPoly.Arithmetic

open OracleComp

variable {F : Type} [Field F] [DecidableEq F]

-- Carry the reversed prefix so that the recursive call has no pending bind.
private def emit (r : F) {values : List F} :
    (x : F) → (n : ℕ) → (acc : List F) →
    acc.reverse ++ List.ofFn (fun i : Fin n => x * r ^ i.val) = values →
    OracleComp (ArithmeticSpec F) {xs : List F // xs = values}
  | _, 0, acc, h => pure ⟨acc.reverse, by simpa using h⟩
  | x, 1, acc, h => do
    tick
    pure ⟨(x :: acc).reverse, by simpa [List.ofFn_succ] using h⟩
  | x, n + 2, acc, h => do
    tick
    let y ← mul x r
    emit r y.val (n + 1) (x :: acc) (by
      rw [← h, List.ofFn_succ (n := n + 1), List.reverse_cons, List.append_assoc]
      simp only [List.singleton_append, y.property, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ', mul_assoc])

/-- Emit `n` consecutive terms of a geometric progression starting at `x`. -/
@[no_expose] def geometric (r x : F) (n : ℕ) :
    OracleComp (ArithmeticSpec F) {xs : List F // xs = List.ofFn fun i : Fin n => x * r ^ i.val} :=
  emit r x n [] rfl

private theorem profile_emit (r x : F) (m : ℕ) (acc : List F) {values : List F}
    (h : acc.reverse ++ List.ofFn (fun i : Fin m => x * r ^ i.val) = values)
    (kind : ArithmeticCostKind) :
    (profileArithmetic (emit r x m acc h)).2 kind =
      if kind = .mul then m - 1 else if kind = .metadata then m else 0 := by
  induction m generalizing x acc with
  | zero => simp [emit]
  | succ m ih =>
    cases m with
    | zero => cases kind <;> simp [emit, arithmeticCost, ArithmeticOp.costKind]
    | succ m =>
      simp only [emit, profileArithmetic_bind, profileArithmetic_tick, profileArithmetic_mul,
        Pi.add_apply, ih, arithmeticCost, ArithmeticOp.costKind]
      cases kind <;> simp <;> omega

/-- A nonempty progression uses one fewer multiplication than its length. -/
theorem profile_geometric (x r : F) (m : ℕ) (kind : ArithmeticCostKind) :
    (profileArithmetic (geometric r x m)).2 kind =
      if kind = .mul then m - 1 else if kind = .metadata then m else 0 :=
  profile_emit r x m [] rfl kind

end CompPoly.Arithmetic
