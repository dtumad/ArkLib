/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ToCompPoly.Univariate.ArithmeticNodalInterpolation
public import PolyFun.PFunctor.Dynamical.DynComputation.Iterate
public import PolyFun.PFunctor.Free.Cost.Count
import all ArkLib.ToCompPoly.Univariate.ArithmeticNodalInterpolation
import PolyFun.PFunctor.Free.Path.Charge
import VCVio.OracleComp.Coinductive.Machine

/-!
# Running counted arithmetic on a machine

For any machine implementing a certified arithmetic program, the sum of the profile
is exactly the fuel needed to reproduce the entire request tree. Each request takes
one round, including metadata ticks. Returning a value takes no fuel.

`Arithmetic.Horner.machine` reads a raw coefficient array from high indices to low ones.
Its state holds the input, a counter, the phase and at most two temporary field elements.
It implements the measured `evalRawHorner` used in interpolation and FRI. This equality
includes the position of every metadata request. A run on `n` coefficients needs exactly
`4 * n + 1` rounds, including when coefficients vanish. With less fuel the run returns
`none` and spends every available round (`Arithmetic.Horner.execute_fuel`).

A round is a step in PolyFun's interaction model. It treats an indexed read and a field
operation as primitives. The bound excludes input loading, the implementation of each
request, internal work in the transition function and the cost of representing values.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace CompPoly

open PFunctor FreeM DynSystem OracleSpec OracleComp

section Profile

variable {F I R : Type} [Zero F] [Add F] [Sub F] [Mul F] [Inv F] [DecidableEq F]

/-- Certified arithmetic has just one path. Each request adds one to the sum. -/
theorem isTotalRollBound_iff_profileArithmetic (p : OracleComp (ArithmeticSpec F) R) (k : ℕ) :
    p.IsTotalRollBound k ↔ ∑ i, (profileArithmetic p).2 i ≤ k := by
  let ans (a : ArithmeticOp F) := (arithmeticAnswer a).run
  let _ : ∀ a, Unique ((ArithmeticSpec F).Range a) := fun a =>
    ⟨⟨ans a⟩, eq_arithmeticAnswer a⟩
  have one : CountCost.total ∘ (arithmeticCost (F := F)) = (fun _ => 1) := by
    funext op
    simp [arithmeticCost]
  rw [← isChargeBound_one_iff_isTotalRollBound, profileArithmetic_eq_charge,
    ← CountCost.total_pi]
  dsimp only
  rw [← Path.charge_map_addMonoidHom, one]
  constructor
  · intro h
    have h' := Path.charge_le_of_isChargeBound h (Path.ofHandler ans p)
    rw [zero_add] at h'
    exact h'
  · intro h
    refine Path.isChargeBound_of_forall_charge_le (programProgress_of_nonempty p) fun path => ?_
    rw [zero_add, Subsingleton.elim path (Path.ofHandler ans p)]
    exact h

/-- Fuel is necessary and sufficient for the whole request tree, with the result retained. -/
theorem run_eq_map_some_iff_profileArithmetic
    {M : DynComputation (ArithmeticSpec F).toPFunctor I R}
    {p : I → OracleComp (ArithmeticSpec F) R} (implements : M.Implements p) (k : ℕ) (i : I) :
    M.run k i = FreeM.map some (p i) ↔ ∑ j, (profileArithmetic (p i)).2 j ≤ k := by
  rw [DynComputation.run, DynComputation.unroll_eq_map_some_iff]
  exact (and_iff_right (implements i)).trans (isTotalRollBound_iff_profileArithmetic _ _)

private theorem sum_cost_log (l : QueryLog (ArithmeticSpec F)) :
    ∑ j, (l.map fun e => arithmeticCost e.1).sum j = l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih]
    simp [arithmeticCost, add_comm]

/-- For any implementation of a counted arithmetic program, the result and the total number of
charged requests at arbitrary fuel. A cutoff consumes every available round. -/
theorem profileArithmetic_run
    {M : DynComputation (ArithmeticSpec F).toPFunctor I R}
    {p : I → OracleComp (ArithmeticSpec F) R} (h : M.Implements p) (k : ℕ) (i : I) :
    let run := profileArithmetic (M.run k i)
    let cost := ∑ j, (profileArithmetic (p i)).2 j
    (run.1, ∑ j, run.2 j) =
      (if cost ≤ k then some (profileArithmetic (p i)).1 else none, min k cost) := by
  dsimp only [profileArithmetic, arithmeticMeasured]
  rw [h.runAdd_eq_take_runLog, runAdd_withAddCost_eq_runLog]
  simp only [sum_cost_log, List.length_take]
end Profile

namespace Arithmetic.Horner

open CPolynomial (Raw)

/-- During the initial ticks the counter counts down the extra metadata requests.
During the arithmetic pass it identifies the next cell or the number of cells left. -/
inductive Control (F : Type)
  | ticks (n : ℕ)
  | read (n : ℕ) (acc : F)
  | product (i : ℕ) (acc coeff : F)
  | sum (i : ℕ) (term coeff : F)

variable {F : Type} [Field F] [DecidableEq F]

/-- One transition. All field computations occur in the handler, including on a zero
coefficient. The input array and the evaluation point remain unchanged. -/
def step : Raw F × F × Control F → F ⊕ (ArithmeticSpec F).toPFunctor.Obj (Raw F × F × Control F)
  | (p, x, .ticks (n + 1)) => .inr ⟨.metadata, fun _ => (p, x, .ticks n)⟩
  | (p, x, .ticks 0) => .inr ⟨.metadata, fun _ => (p, x, .read p.size 0)⟩
  | (_, _, .read 0 a) => .inl a
  | (p, x, .read (i + 1) a) =>
      .inr ⟨.coefficientRead p i, fun c => (p, x, .product i a c.val)⟩
  | (p, x, .product i a c) => .inr ⟨.mul a x, fun b => (p, x, .sum i b.val c)⟩
  | (p, x, .sum i b c) => .inr ⟨.add b c, fun a => (p, x, .read i a.val)⟩

/-- The same controller works for all raw arrays and evaluation points. -/
abbrev machine : DynComputation (ArithmeticSpec F).toPFunctor (Raw F × F) F :=
  DynComputation.ofStep step fun (p, x) => (p, x, .ticks p.size)

variable (p : Raw F) (x : F)

/-- The number of remaining ticks or unprocessed cells. When the current coefficient
has been read, the index counts only the cells to its left. -/
def Control.index : Control F → ℕ
  | .ticks n | .read n _ | .product n _ _ | .sum n _ _ => n

private def Valid (s : Raw F × F × Control F) : Prop :=
  s.1 = p ∧ s.2.1 = x ∧ s.2.2.index ≤ p.size

private theorem valid_next {s : Raw F × F × Control F} (hs : Valid p x s)
    {op : ArithmeticOp F} {next : (ArithmeticSpec F).Range op → Raw F × F × Control F}
    (view : machine.view s = Sum.inr ⟨op, next⟩) (r : (ArithmeticSpec F).Range op) :
    Valid p x (next r) := by
  rcases s with ⟨q, y, c⟩
  obtain ⟨rfl, rfl, bound⟩ := hs
  simp only [machine, DynComputation.view_ofStep] at view
  cases c with
  | ticks n | read n a =>
    cases n <;> simp only [step] at view <;> cases view <;>
      simp [Valid, Control.index] at bound ⊢
    omega
  | product i a b | sum i a b =>
    simp only [step] at view
    cases view
    exact ⟨rfl, rfl, bound⟩

/-- The input is immutable. The counter never exceeds the size of the original array.
In particular a read at counter `i + 1` uses the in-bounds index `i`. -/
theorem reachable {q : Raw F} {y : F} {c : Control F}
    (h : machine.ReachableUnder (fun _ _ => True) (machine.init (p, x)) (q, y, c)) :
    q = p ∧ y = x ∧ c.index ≤ p.size := by
  suffices ∀ {s t : (machine (F := F)).State},
      machine.ReachableUnder (fun _ _ => True) s t → Valid p x s → Valid p x t from
    this h ⟨rfl, rfl, le_rfl⟩
  intro s t path
  induction path with
  | refl => exact id
  | step view r _ _ ih => exact fun hs => ih (valid_next p x hs view r)

private theorem cell (i : Fin p.size) (a : F) :
    machine.unroll (3 * (i.val + 1)) (p, x, .read (i.val + 1) a) =
      (hornerCell p x i a >>= fun b => machine.unroll (3 * i.val) (p, x, .read i.val b.val)) := by
  rw [Nat.mul_succ]
  rfl

/-- Unrolling the remaining metadata ticks leaves every earlier cell as pending work.
The continuation uses only the first unprocessed index and the accumulator. -/
private theorem suffix (xs : List (Fin p.size)) (i : ℕ)
    (consecutive : xs.map Fin.val = List.range' i xs.length)
    (size : xs.length + i = p.size) :
    machine.unroll (3 * p.size + 1 + xs.length) (p, x, .ticks xs.length) =
      (certifiedFoldr (hornerStep p x) (hornerCell p x) xs 0 >>= fun a =>
        machine.unroll (3 * i) (p, x, .read i a.val)) := by
  induction xs generalizing i with
  | nil =>
    simp only [List.length_nil, zero_add] at size
    subst i
    rfl
  | cons j xs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at consecutive
    obtain ⟨rfl, htail⟩ := consecutive
    have recStep := ih (j.val + 1) htail (by simp only [List.length_cons] at size; omega)
    rw [List.length_cons, Nat.add_succ, certifiedFoldr, bind_assoc]
    change FreeM.liftBind (P := (ArithmeticSpec F).toPFunctor) .metadata
      (fun _ => machine.unroll _ (p, x, .ticks xs.length)) =
      FreeM.liftBind (P := (ArithmeticSpec F).toPFunctor) .metadata _
    apply congrArg (FreeM.liftBind (P := (ArithmeticSpec F).toPFunctor) .metadata)
    funext _
    rw [recStep, bind_assoc]
    apply congrArg (fun k => certifiedFoldr (hornerStep p x) (hornerCell p x) xs 0 >>= k)
    funext a
    rw [cell, bind_assoc]
    rfl

/-- The machine implements the existing measured evaluator, including all of its requests. -/
theorem implements_evalRawHorner :
    (machine (F := F)).Implements (fun (p, x) => Subtype.val <$> evalRawHorner p x) := by
  rintro ⟨p, x⟩
  have indices : (List.finRange p.size).map Fin.val =
      List.range' 0 (List.finRange p.size).length := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have h := suffix p x (List.finRange p.size) 0 indices (by simp)
  rw [List.length_finRange] at h
  refine ((machine (F := F)).unroll_eq_map_some_iff (3 * p.size + 1 + p.size)
    (p, x, .ticks p.size) (Subtype.val <$> evalRawHorner p x) |>.mp ?_).1
  rw [h]
  change _ = (some <$> (Subtype.val <$> evalRawHorner p x))
  rw [evalRawHorner, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [bind_assoc, Function.comp_apply]
  rfl

/-- For a raw array with `n` entries, exactly `4*n + 1` rounds suffice. -/
theorem run_eq_evalRawHorner_iff (k : ℕ) :
    machine.run k (p, x) = FreeM.map some (Subtype.val <$> evalRawHorner p x) ↔
      4 * p.size + 1 ≤ k := by
  rw [run_eq_map_some_iff_profileArithmetic implements_evalRawHorner]
  simp only [profileArithmetic_map, profileArithmetic_evalRawHorner, sum_linearPassProfile]

/-- Execute the controller with VCVio's writer as the step handler. Extra rounds after
a return leave the state unchanged and charge no instructions. -/
def execute (k : ℕ) : Option F × ArithmeticCost :=
  let M := machine (F := F)
  (M.result? <$> Nat.iterateM k (M.stutterStep arithmeticMeasured.toHandler)
    (M.init (p, x))).runAdd

theorem execute_eq_profile (k : ℕ) :
    execute p x k = profileArithmetic (machine.run k (p, x)) := by
  unfold execute
  dsimp only
  rw [DynComputation.map_result?_iterateM_stutterStep]
  rfl

/-- A sufficient budget gives both polynomial evaluation and the exact charge of that run. -/
theorem execute_of_le {k : ℕ} (h : 4 * p.size + 1 ≤ k) :
    execute p x k = (some (Raw.eval x p), linearPassProfile p.size) := by
  rw [execute_eq_profile, (run_eq_evalRawHorner_iff p x k).mpr h]
  change profileArithmetic (some <$> (Subtype.val <$> evalRawHorner p x)) = _
  rw [profileArithmetic_map, profileArithmetic_map]
  exact Prod.ext (congrArg some (profileArithmetic (evalRawHorner p x)).1.property)
    (funext (profileArithmetic_evalRawHorner p x))

/-- The actual controller at every fuel, including the case of a partial run. -/
theorem execute_fuel (k : ℕ) :
    let run := execute p x k
    (run.1, ∑ j, run.2 j) = (if 4 * p.size + 1 ≤ k then some (Raw.eval x p) else none,
      min k (4 * p.size + 1)) := by
  rw [execute_eq_profile]
  have run := profileArithmetic_run implements_evalRawHorner k (p, x)
  simp only [profileArithmetic_map, profileArithmetic_evalRawHorner, sum_linearPassProfile,
    (profileArithmetic (evalRawHorner p x)).1.property] at run
  exact run

end Arithmetic.Horner
end CompPoly
