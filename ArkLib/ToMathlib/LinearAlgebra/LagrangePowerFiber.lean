/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.GeomSum

/-!
# Interpolating at zero on a fiber of the power map

At distinct nonzero nodes with the same `m`th power, the geometric series in
`X / v i` represents the `i`th Lagrange basis polynomial scaled by `m`.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Lagrange

open Polynomial Finset

variable {ι F : Type*} [DecidableEq ι] [Field F] {s : Finset ι} {v : ι → F}

/-- At `m` distinct nodes with a common `m`th power, every basis polynomial takes
the same value at zero. This includes a singleton consisting of zero. -/
theorem eval_basis_zero_mul_card (inj : Set.InjOn v s)
    (same : ∀ i ∈ s, ∀ j ∈ s, v i ^ s.card = v j ^ s.card) {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).eval 0 * (s.card : F) = 1 := by
  have hs := card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
  by_cases nz : v i = 0
  · have single : s = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => inj hj hi ?_⟩
      rw [nz]
      exact eq_zero_of_pow_eq_zero ((same j hj i hi).trans (by rw [nz, zero_pow hs.ne']))
    rw [single, basis_singleton]
    simp
  let p := ∑ k : Fin s.card, C ((v i)⁻¹ ^ k.val) * (Polynomial.X : F[X]) ^ k.val
  have deg : p.degree < s.card :=
    degree_sum_fin_lt fun k : Fin s.card => (v i)⁻¹ ^ k.val
  have ev (x : F) : p.eval x = ∑ k ∈ range s.card, (x / v i) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, div_eq_inv_mul, mul_pow]
  have scaled : p = C (s.card : F) * Lagrange.basis s v i := by
    rw [Lagrange.eq_interpolate inj deg, Lagrange.interpolate_apply, sum_eq_single_of_mem i hi]
    · simp [ev, div_self nz]
    intro j hj hji
    have ne : v j / v i ≠ 1 := fun h => hji (inj hj hi ((div_eq_one_iff_eq nz).mp h))
    rw [ev, geom_sum_eq ne, div_pow, same j hj i hi, div_self (pow_ne_zero _ nz),
      sub_self, zero_div, map_zero, zero_mul]
  have atZero : p.eval 0 = 1 := by
    rw [ev, zero_div, geom_sum_eq zero_ne_one, zero_pow hs.ne']
    simp
  rw [scaled, eval_mul, eval_C, mul_comm] at atZero
  exact atZero

/-- The interpolant at zero times the number of nodes equals the sum of the samples
when all the nodes lie in one fiber of the corresponding power map. -/
theorem eval_interpolate_zero_mul_card (inj : Set.InjOn v s)
    (same : ∀ i ∈ s, ∀ j ∈ s, v i ^ s.card = v j ^ s.card) (f : ι → F) :
    (Lagrange.interpolate s v f).eval 0 * (s.card : F) = ∑ i ∈ s, f i := by
  rw [Lagrange.interpolate_apply, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_C, mul_assoc, eval_basis_zero_mul_card inj same hi, mul_one]

end Lagrange
