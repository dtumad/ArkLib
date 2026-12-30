/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain
public import ArkLib.ToCompPoly.Univariate.Geometric

/-!
# Preparing the points of a dyadic domain

Given a coset shift and a subgroup generator, generate the points in order. Each subsequent
level squares the first half of the preceding level.
A lookup at any level from zero through `n` reads a previously generated vector.

For `N = 2 ^ n`, preparing the table costs `2N - 2` multiplications,
`N - 1` node reads and `2N - 1 + n` metadata ticks. This includes constructing the base
vector. The public field elements `ω.cosetGenerator` and `ω.subgroupUnit 1` are inputs.
The profile excludes computing those values, allocation and subsequent indexing.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Domain CompPoly OracleComp PFunctor.FreeM
open Domain.CosetFftDomainClass (pow_eq_subdomain_sqFoldMapGen sqFoldMapGen)

variable {F : Type} [Field F] {n : ℕ}

/-- A lookup returns the point at the given level and index of the subdomain tower. -/
abbrev PointAt (ω : SmoothCosetFftDomain n F) :=
  (r : ℕ) → (j : Fin (2 ^ (n - r))) → {x : F // x = ω.subdomain r j}

namespace PointAt

variable (ω : SmoothCosetFftDomain n F)

/-- Evaluate the requested point directly from the domain. -/
def direct : PointAt ω := fun r j => ⟨ω.subdomain r j, rfl⟩

/-- All certified lookups agree with direct evaluation. -/
theorem eq_direct (p : PointAt ω) : p = direct ω := by
  funext r j
  exact Subtype.ext (p r j).property

/-- The values stored at one level of the tower. -/
abbrev Row (r : ℕ) :=
  {xs : Vector F (2 ^ (n - r)) // xs = Vector.ofFn (fun j => ω.subdomain r j)}

/-- Look up a point in a prepared row. -/
def readRow {r : ℕ} (row : Row ω r) (j : Fin (2 ^ (n - r))) :
    {x : F // x = ω.subdomain r j} :=
  ⟨row.val[j.val], by simp [row.property]⟩

-- The first half of the previous row supplies a representative of every squaring fiber.
private theorem square_entry (r : ℕ) (row : Row ω r) (j : Fin (2 ^ (n - (r + 1)))) :
    row.val.toArray[j.val]?.getD 0 * row.val.toArray[j.val]?.getD 0 =
      ω.subdomain (r + 1) j := by
  have hj : j.val < 2 ^ (n - r) :=
    j.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  let u : Fin (2 ^ (n - r)) := ⟨j.val, hj⟩
  have hx : row.val.toArray[j.val]?.getD 0 = ω.subdomain r u := by
    rw [row.property, Vector.toArray_ofFn, Array.getElem?_ofFn, dite_eq_left hj]
    rfl
  have hu : sqFoldMapGen (i := 1) u = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have h := pow_eq_subdomain_sqFoldMapGen (ω := ω.subdomain r) (i := 1) u
  rw [hu, pow_one, pow_two] at h
  rw [hx, ← h]
  exact congrArg (fun D : SmoothCosetFftDomain (n - (r + 1)) F => D j)
    (CosetFftDomain.subdomain_subdomain_one (ω := ω) (k := r))

variable [DecidableEq F]

/-- Read and square the entries needed at the next level. -/
def nextRow (r : ℕ) (row : Row ω r) : OracleComp (ArithmeticSpec F) (Row ω (r + 1)) := do
  let xs ← Arithmetic.certifiedOfFn (fun j => ω.subdomain (r + 1) j) fun j => do
    let x ← Arithmetic.nodeRead row.val.toArray j.val
    let y ← Arithmetic.mul x.val x.val
    pure ⟨y.val, by rw [y.property, x.property, square_entry ω r row j]⟩
  pure ⟨⟨xs.val, by rw [xs.property, Array.size_ofFn]⟩, Vector.toArray_inj.mp xs.property⟩

/-- Prepare through level `r`, retaining the last vector for building the next level.
Each update closes over a complete vector. Higher levels still use direct evaluation. -/
def prepareThrough (base : Row ω 0) :
    (r : ℕ) → OracleComp (ArithmeticSpec F) (PointAt ω × Row ω r)
  | 0 => pure (Function.update (direct ω) 0 (readRow ω base), base)
  | r + 1 => do
    let prev ← prepareThrough base r
    let xs ← nextRow ω r prev.2
    pure (Function.update prev.1 (r + 1) (readRow ω xs), xs)

/-- Start with the public coset shift and step by the supplied subgroup generator. -/
def baseRow : OracleComp (ArithmeticSpec F) (Row ω 0) := do
  let xs ← Arithmetic.geometric (ω.subgroupUnit 1).val ω.cosetGenerator.val (2 ^ n)
  pure ⟨⟨xs.val.toArray, by simp [xs.property]⟩, by
    apply Vector.toArray_inj.mp
    change xs.val.toArray = (Vector.ofFn _).toArray
    rw [xs.property, List.toArray_ofFn, Vector.toArray_ofFn]
    congr 1
    funext z
    rw [CosetFftDomainClass.subdomain_0_apply]
    let D : SmoothFftDomain n F := { ω with cosetGenerator := 1, cosetGenerator_one := rfl }
    exact congrArg (ω.cosetGenerator.val * ·)
      (FftDomainClass.apply_eq_pow_of_generator (ω := D) z).symm⟩

/-- Compute every row of the domain from the public shift and generator. -/
def prepare : OracleComp (ArithmeticSpec F) (PointAt ω) := do
  let xs ← baseRow ω
  Prod.fst <$> prepareThrough ω xs n

private theorem profile_nextRow (r : ℕ) (row : Row ω r) (kind : ArithmeticCostKind) :
    (profileArithmetic (nextRow ω r row)).2 kind =
      if kind = .mul ∨ kind = .nodeRead then 2 ^ (n - (r + 1))
      else if kind = .metadata then 2 ^ (n - (r + 1)) + 1 else 0 := by
  cases kind <;>
    simp [nextRow, Arithmetic.profileArithmetic_certifiedOfFn, arithmeticCost,
      ArithmeticOp.costKind]

private theorem profile_prepareThrough (base : Row ω 0) (r : ℕ) (hr : r ≤ n)
    (kind : ArithmeticCostKind) :
    (profileArithmetic (prepareThrough ω base r)).2 kind =
      if kind = .mul ∨ kind = .nodeRead then 2 ^ n - 2 ^ (n - r)
      else if kind = .metadata then 2 ^ n - 2 ^ (n - r) + r else 0 := by
  induction r with
  | zero => cases kind <;> simp [prepareThrough]
  | succ r ih =>
    have step : 2 ^ (n - r) = 2 ^ (n - (r + 1)) * 2 := by
      rw [show n - r = n - (r + 1) + 1 by omega, Nat.pow_succ]
    have bound : 2 ^ (n - r) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (Nat.sub_le n r)
    simp only [prepareThrough, profileArithmetic_bind, profileArithmetic_pure, add_zero,
      Pi.add_apply, ih (by omega), profile_nextRow]
    split_ifs <;> omega

/-- Exact charge of the initial geometric progression and the subsequent squarings. -/
def preparationCost (n : ℕ) : ArithmeticCost
  | .mul => 2 * 2 ^ n - 2
  | .nodeRead => 2 ^ n - 1
  | .metadata => 2 * 2 ^ n - 1 + n
  | _ => 0

theorem profile_prepare : (profileArithmetic (prepare ω)).2 = preparationCost n := by
  funext kind
  simp only [prepare, profileArithmetic_bind,
    profileArithmetic_map, Pi.add_apply, profile_prepareThrough ω _ n le_rfl,
    baseRow, profileArithmetic_pure, Arithmetic.profile_geometric]
  have pos := Nat.two_pow_pos n
  cases kind <;> simp [preparationCost] <;> omega

/-- Every path pays the same cost for preparing the public points. -/
theorem charge_prepare (p : Path (prepare ω)) :
    Path.charge arithmeticCost (prepare ω) p = preparationCost n :=
  (charge_eq_profileArithmetic _ p).trans (profile_prepare ω)

end PointAt

end Fri
