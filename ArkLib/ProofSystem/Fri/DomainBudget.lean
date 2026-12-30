/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.UniformKnowledgeSoundness
public import PolyFun.PFunctor.Free.Cost.Sized
import ArkLib.ToMathlib.BigOperators.SumProduct

/-!
# Closed costs of the fixed FRI extractor

Each first fold fiber pays for at most one fold at each level and one final evaluation.
The interpolation cost depends on the sum of the squared fiber sizes. Only binary folds use
the small interpolation routine. The final interpolation can have any size up to its cap,
including three nodes, where several counts exceed their values at four nodes.

`extractCostBound_le_closedBudget` bounds all nine arithmetic coordinates.
`sum_extractCostBound_le` adds them, retaining the folding schedule.
`total_budget_le` includes all four kinds of input read and uses only the initial domain size.
The counts cover declared operations and exclude computation inside handlers and between calls.

`total_budget_le_of_relative_arity` gives a quadratic bound when the largest arity
is at most a fixed multiple of the first. The number of representatives scanned cancels
the first arity in the estimate. A largest fold first suffices, in any number of rounds.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri.Extraction

open CompPoly PFunctor FreeM

variable {k n : ℕ} (s : Fin (k + 1) → ℕ+) (d : ℕ+)

/-- Sum of the fiber sizes, counting each level once. -/
def fiberSum : ℕ := ∑ i, 2 ^ (s i).val

/-- Sum of the squares of the fiber sizes, counting each level once. -/
def fiberSquares : ℕ := ∑ i, (2 ^ (s i).val : ℕ) ^ 2

/-- Number of levels where interpolation falls back to the two-node routine. -/
def binaryFolds : ℕ := ∑ i, if (s i).val = 1 then 1 else 0

/-- Cost of the fiber interpolations, Horner passes and comparisons at one scan position.
`q` and `l` sum the squares and sizes over `r` levels, of which `b` have two nodes.
Evaluation of the final polynomial is charged separately. -/
def foldEnvelope (q l r b : ℕ) : ArithmeticCost
  | .add => 5 * q + 2 * l
  | .sub => l + 2 * b
  | .mul => 4 * q + 3 * l
  | .inv | .valueRead => l
  | .eq => 2 * l + 2 * r + 13 * b
  | .coefficientRead => 8 * q + 5 * l + r + 43 * b
  | .nodeRead => 2 * l
  | .metadata => 7 * q + 12 * l + 6 * r + 53 * b

/-- Quadratic bounds for a final interpolation on at most `m` nodes. The linear terms
also cover the fallback on zero through three nodes. -/
def finalEnvelope (m : ℕ) : ArithmeticCost
  | .add => 5 * m ^ 2 + 7 * m
  | .sub | .nodeRead => 4 * m
  | .mul => 4 * m ^ 2 + 2 * m
  | .inv => 2 * m
  | .eq => 16 * m
  | .coefficientRead => 8 * m ^ 2 + 58 * m
  | .valueRead => m
  | .metadata => 7 * m ^ 2 + 76 * m + 2

private theorem fiber_le (j : ℕ+) :
    Arithmetic.nodalInterpolationProfileBound (2 ^ j.val) +
        Arithmetic.linearPassProfile (2 ^ j.val) + Pi.single ArithmeticCostKind.eq 1 ≤
      foldEnvelope ((2 ^ j.val) ^ 2) (2 ^ j.val) 1 (if j.val = 1 then 1 else 0) := by
  intro i
  by_cases h : j.val = 1
  · rw [h]
    cases i <;> decide
  have h4 : 4 ≤ 2 ^ j.val := Nat.pow_le_pow_right two_pos (show 2 ≤ j.val by
    have := j.pos
    omega)
  simp only [Pi.add_apply, Arithmetic.nodalInterpolationProfileBound, ite_eq_right h4.not_gt,
    ite_eq_right h]
  cases i <;> simp [Arithmetic.linearPassProfile, foldEnvelope] <;> omega

private theorem final_le (m : ℕ) :
    Arithmetic.nodalInterpolationProfileBoundUpTo m ≤ finalEnvelope m := by
  intro i
  refine Finset.sup_le fun j hj => le_trans (b := finalEnvelope j i) ?_ ?_
  · unfold Arithmetic.nodalInterpolationProfileBound
    split
    · interval_cases j <;> cases i <;> decide
    · cases i <;> simp only [finalEnvelope] <;> omega
  · have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases i <;> simp only [finalEnvelope] <;> gcongr

private theorem position_le (e : ℕ) (kind : ArithmeticCostKind) :
    (∑ i, foldCheckBound s e i) kind ≤
      foldEnvelope (fiberSquares s) (fiberSum s) (k + 1) (binaryFolds s) kind +
        Arithmetic.linearPassProfile e kind := by
  have last (a : ℕ) : (∑ i : Fin (k + 1), if i.val < k then 0 else a) = a := by
    rw [Fin.sum_univ_castSucc]
    simp
  have step (i : Fin (k + 1)) :
      foldCheckBound s e i kind ≤
        foldEnvelope ((2 ^ (s i).val) ^ 2) (2 ^ (s i).val) 1
          (if (s i).val = 1 then 1 else 0) kind +
          if i.val < k then 0 else Arithmetic.linearPassProfile e kind := by
    simp only [foldCheckBound, Pi.add_apply]
    rw [add_right_comm]
    refine Nat.add_le_add (fiber_le (s i) kind) ?_
    split <;> exact le_rfl
  rw [Finset.sum_apply]
  refine (Finset.sum_le_sum fun i _ => step i).trans_eq ?_
  rw [Finset.sum_add_distrib, last]
  congr 1
  cases kind <;>
    simp [foldEnvelope, fiberSquares, fiberSum, binaryFolds, Finset.sum_add_distrib,
      ← Finset.mul_sum] <;> omega

variable (n) in
/-- The scan and the final interpolation, for a polynomial of at most `e` coefficients. -/
def closedBudget (e : ℕ) : ArithmeticCost := fun kind =>
  2 ^ (n - (s 0).val) * (foldEnvelope (fiberSquares s) (fiberSum s) (k + 1) (binaryFolds s) kind +
    Arithmetic.linearPassProfile e kind) +
    finalEnvelope (2 ^ (∑ i, (s i).val) * d.val) kind

variable (n) in
/-- The same schedule bounds all nine arithmetic coordinates, including local array reads
and metadata operations. -/
theorem extractCostBound_le_closedBudget (e : ℕ) :
    extractCostBound n s d e ≤ closedBudget n s d e := by
  intro i
  simp only [extractCostBound, scanBound, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (position_le s e i)) (final_le _ i)

private theorem total_foldEnvelope (q l r b : ℕ) :
    ∑ i, foldEnvelope q l r b i = 24 * q + 29 * l + 9 * r + 111 * b := by
  rw [ArithmeticCost.sum_eq]
  simp only [foldEnvelope]
  omega

private theorem total_finalEnvelope (m : ℕ) :
    ∑ i, finalEnvelope m i = 24 * m ^ 2 + 170 * m + 2 := by
  rw [ArithmeticCost.sum_eq]
  simp only [finalEnvelope]
  omega

variable (n) in
/-- The total arithmetic count retains the actual fold schedule and the interpolation cap.
There is at most one final Horner pass per first fold fiber. -/
theorem sum_extractCostBound_le (e : ℕ) :
    let D := 2 ^ (∑ i, (s i).val) * d.val
    ∑ i, extractCostBound n s d e i ≤
      2 ^ (n - (s 0).val) * (24 * fiberSquares s + 29 * fiberSum s + 9 * (k + 1) +
        111 * binaryFolds s + (4 * e + 1)) + (24 * D ^ 2 + 170 * D + 2) := by
  intro D
  refine (Finset.sum_le_sum fun i _ => extractCostBound_le_closedBudget n s d e i).trans_eq ?_
  simp only [closedBudget, Finset.sum_add_distrib, ← Finset.mul_sum, total_foldEnvelope,
    total_finalEnvelope, Arithmetic.sum_linearPassProfile, D]

/-! ## A polynomial in the initial domain size -/

private theorem two_le_fiber (j : ℕ+) : 2 ≤ (2 : ℕ) ^ j.val :=
  Nat.pow_le_pow_right two_pos (show 1 ≤ j.val from j.pos)

private theorem twice_rounds_le_fiberSum : 2 * (k + 1) ≤ fiberSum s := by
  calc
    _ = ∑ _ : Fin (k + 1), 2 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => two_le_fiber (s i)

/-- Every fiber has at least two points. Multiplying two such sizes dominates adding them. -/
theorem fiberSum_le : fiberSum s ≤ 2 ^ (∑ i, (s i).val) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_le_prod_of_two_le _ _ fun i _ => two_le_fiber (s i)

/-- Count of all declared operations allowed by a cubic bound in the initial domain size. -/
def domainBudget (N : ℕ) : ℕ := 24 * N ^ 3 + 115 * N ^ 2 + 174 * N + 2

/-- It suffices to bound every arity by a multiple of the first. Even if all
arities grow, a fixed ratio `r` gives a quadratic bound in the initial domain size.
The first arity cancels against the number of representatives scanned. -/
theorem total_budget_le_of_relative_arity {r : ℕ}
    (hdom : 2 ^ (∑ i, (s i).val) * d.val ≤ 2 ^ n)
    (hratio : ∀ i, 2 ^ (s i).val ≤ r * 2 ^ (s 0).val) :
    CountCost.total (budget n s d) ≤ (24 * r + 115) * (2 ^ n) ^ 2 + 174 * 2 ^ n + 2 := by
  let M := r * 2 ^ (s 0).val
  let W := 2 ^ (n - (s 0).val)
  let N := 2 ^ n
  let D := 2 ^ (∑ i, (s i).val) * d.val
  have hprod : 2 ^ (∑ i, (s i).val) ≤ 2 ^ n :=
    (Nat.le_mul_of_pos_right _ d.pos).trans hdom
  have hL : fiberSum s ≤ N := (fiberSum_le s).trans hprod
  have hr := twice_rounds_le_fiberSum s
  have hd : 2 * d.val ≤ N := by
    have htwo : 2 ≤ 2 ^ (∑ i, (s i).val) := by
      have := fiberSum_le s
      omega
    exact (Nat.mul_le_mul_right _ htwo).trans hdom
  have hQ : fiberSquares s ≤ M * N := by
    refine le_trans (b := M * fiberSum s) ?_ (Nat.mul_le_mul_left M hL)
    unfold fiberSquares fiberSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (hratio i)
  have hb : binaryFolds s ≤ k + 1 := by
    calc
      _ ≤ ∑ _ : Fin (k + 1), 1 := Finset.sum_le_sum fun _ _ => by split <;> decide
      _ = _ := by simp
  have reads : 1 + d.val + (k + 1) + wordReads n s ≤ 3 * N := by
    have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hprod
    have := wordReads_lt s hs
    omega
  have per : 24 * fiberSquares s + 29 * fiberSum s + 9 * (k + 1) +
      111 * binaryFolds s + (4 * d.val + 1) ≤ 24 * (M * N) + 91 * N + 1 := by omega
  have final : 24 * D ^ 2 + 170 * D + 2 ≤ 24 * N ^ 2 + 170 * N + 2 := by
    have : D ≤ N := hdom
    gcongr
  rw [total_budget]
  refine (Nat.add_le_add reads (sum_extractCostBound_le n s d d)).trans ?_
  have width : W ≤ N := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have relation : W * M = r * N := by
    have pow : (s 0).val ≤ n :=
      (Finset.single_le_sum (f := fun i => (s i).val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ 0)).trans
        ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hprod)
    unfold W N M
    rw [Nat.mul_left_comm, pow_sub_mul_pow _ pow]
  refine (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left W per) final)).trans ?_
  change 3 * N + (W * (24 * (M * N) + 91 * N + 1) + (24 * N ^ 2 + 170 * N + 2)) ≤
    (24 * r + 115) * N ^ 2 + 174 * N + 2
  have bound : W * (24 * (M * N) + 91 * N + 1) ≤ 24 * (r * N) * N + N * (91 * N + 1) := by
    rw [← relation, add_assoc, Nat.mul_add W]
    exact Nat.add_le_add (le_of_eq (by ring)) (Nat.mul_le_mul_right _ width)
  refine (Nat.add_le_add_left (Nat.add_le_add_right bound _) _).trans_eq ?_
  ring

/-- With fold arities bounded by `M`, the total charge for a run grows at most quadratically
in the initial domain size. The read budget contributes at most `3 * 2 ^ n` requests. -/
theorem total_budget_le_of_arity_le {M : ℕ}
    (hdom : 2 ^ (∑ i, (s i).val) * d.val ≤ 2 ^ n) (hM : ∀ i, 2 ^ (s i).val ≤ M) :
    CountCost.total (budget n s d) ≤ (24 * M + 115) * (2 ^ n) ^ 2 + 174 * 2 ^ n + 2 := by
  apply total_budget_le_of_relative_arity s d hdom
  exact fun i => (hM i).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- A largest fold first gives one quadratic bound for all arities and all round counts.
The remaining folds may occur in any order. -/
theorem total_budget_le_of_first_max (hdom : 2 ^ (∑ i, (s i).val) * d.val ≤ 2 ^ n)
    (hfirst : ∀ i, s i ≤ s 0) :
    CountCost.total (budget n s d) ≤ 139 * (2 ^ n) ^ 2 + 174 * 2 ^ n + 2 := by
  apply total_budget_le_of_relative_arity s d (r := 1) hdom
  intro i
  rw [one_mul]
  exact Nat.pow_le_pow_right two_pos (hfirst i)

/-- A cubic in the initial domain size covers all fold arities. -/
theorem total_budget_le (hdom : 2 ^ (∑ i, (s i).val) * d.val ≤ 2 ^ n) :
    CountCost.total (budget n s d) ≤ domainBudget (2 ^ n) := by
  have hL := (fiberSum_le s).trans ((Nat.le_mul_of_pos_right _ d.pos).trans hdom)
  have hM (i : Fin (k + 1)) : 2 ^ (s i).val ≤ 2 ^ n :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (2 ^ (s j).val)) (Finset.mem_univ i)).trans hL
  refine (total_budget_le_of_arity_le s d hdom hM).trans_eq ?_
  unfold domainBudget
  ring

open Interactive Domain

/-- One cubic bounds all declared input reads and arithmetic instructions on every completed
path, even as the field, domain, schedule, query count and witness type vary. The size measure
is the initial domain cardinality `2 ^ n`. The program is fixed within each family member.
The bound excludes the cost of preparing the handler, field bit complexity and work between
calls. It gives no polynomial time bound in the logarithm of the domain size. -/
theorem familyPolyCost_program {ι : Type*} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] {n k l : ι → ℕ}
    (ω : ∀ i, SmoothCosetFftDomain (n i) (F i))
    (s : ∀ i, Fin (k i + 1) → ℕ+) (d : ι → ℕ+)
    (hdom : ∀ i, 2 ^ (∑ j, (s i j).val) * (d i).val ≤ 2 ^ n i)
    (WitOut : ∀ i, OracleTranscript (friProtocolSpec (F i) (n i) (k i) (l i)) → Type) :
    let hs : ∀ i, ∑ j, (s i j).val ≤ n i := fun i =>
      (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        ((Nat.le_mul_of_pos_right _ (d i).pos).trans (hdom i))
    MeasuredProgram.FamilyPolyCost
      (fun i : ι =>
        ((interface (ω i) (s i) (hs i) (d i) (WitOut i)).measured
          (program (ω i) (s i) (hs i) (d i))).mapCost CountCost.total)
      (fun i _ => 2 ^ n i) := by
  intro hs
  let z : Polynomial ℕ := Polynomial.X
  refine ⟨24 * z ^ 3 + 115 * z ^ 2 + 174 * z + 2, fun i input p => ?_⟩
  have bound : (interface (ω i) (s i) (hs i) (d i) (WitOut i)).CostAtMost
      (program (ω i) (s i) (hs i) (d i)) (budget (n i) (s i) (d i)) :=
    costAtMost_program (ω i) (s i) (hs i) (d i)
  have h := bound.measured
  have ht := (h.costWithin (fun _ => 2 ^ n i)).mapCost CountCost.total
    (fun _ _ hab => CountCost.total_le_total hab)
  refine (ht input p).trans ((total_budget_le (s i) (d i) (hdom i)).trans_eq ?_)
  simp [domainBudget, z]

section

variable {F : Type} [Field F] [DecidableEq F] {l : ℕ} (ω : SmoothCosetFftDomain n F)
  (hs : ∑ j, (s j).val ≤ n)
  (WitOut : OracleTranscript (friProtocolSpec F n k l) → Type)

/-- Preparing the public table once costs a linear number of instructions. -/
theorem length_prepareProgram (p : Path (prepareProgram ω s hs d WitOut)) :
    Path.length (prepareProgram ω s hs d WitOut) p = 5 * 2 ^ n + n - 4 := by
  have priced : CountCost.total ∘ @arithmeticCost F = (fun _ => 1) := by
    funext op
    simp [arithmeticCost]
  have h := Path.charge_map_addMonoidHom (c := arithmeticCost) CountCost.total
    (prepareProgram ω s hs d WitOut) p
  rw [priced, charge_prepareProgram, CountCost.total_pi, ArithmeticCost.sum_eq] at h
  rw [Path.length_eq_charge_one, h]
  have := Nat.two_pow_pos n
  simp only [PointAt.preparationCost]
  omega

/-- One setup path and one extraction path together fit a quadratic in the initial
domain size when every fold arity is at most a fixed multiple of the first.
Each additional run can reuse the same program. -/
theorem length_prepareProgram_add_length_program_le {r : ℕ}
    (hdom : 2 ^ (∑ i, (s i).val) * d.val ≤ 2 ^ n)
    (hratio : ∀ i, 2 ^ (s i).val ≤ r * 2 ^ (s 0).val)
    (points : PointAt ω) (p : Path (prepareProgram ω s hs d WitOut))
    (q : Path (withPoints ω s hs d points)) :
    Path.length (prepareProgram ω s hs d WitOut) p +
        Path.length (withPoints ω s hs d points) q ≤
      (24 * r + 115) * (2 ^ n) ^ 2 + 180 * 2 ^ n := by
  obtain rfl := PointAt.eq_direct ω points
  have h := length_program_le ω s hs d q
  rw [← total_budget] at h
  unfold program at h
  have := h.trans (total_budget_le_of_relative_arity s d hdom hratio)
  rw [length_prepareProgram]
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  omega

end

end Fri.Extraction
