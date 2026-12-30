/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.DomainBudget
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.List.FinRange

/-!
# Minimizing word reads by ordering FRI folds

Among permutations of the same folds, putting larger folds first minimizes the size
of every committed word. When the schedule fits the domain, the total number of
word reads determines whether the permutation preserves this order.
A largest fold first minimizes the arithmetic envelope, and a decreasing order
minimizes the input reads and arithmetic bounds simultaneously. The comparison
keeps the multiset of fold arities fixed. It concerns bounds and leaves the
security parameters and actual runs of the different protocols separate.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri.Extraction

variable {k : ℕ} {s : Fin (k + 1) → ℕ+}

/-- The rearrangement inequality applied to a prefix indicator maximizes the
folding exponent at each stage of a nonincreasing schedule. -/
theorem foldingPrefix_perm_le (hs : Antitone s) (e : Equiv.Perm (Fin (k + 1)))
    (i : Fin (k + 2)) : foldingPrefix (s ∘ e) i ≤ foldingPrefix s i := by
  let w (j : Fin (k + 1)) : ℕ := if j.val < i.val then 1 else 0
  have hw : Antitone w := by
    intro a b h
    unfold w
    split_ifs <;> omega
  have ht : Antitone (fun j => (s j).val) := fun _ _ h => hs h
  have cut : finRangeTo (k + 1) i.val =
      Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val) := by
    ext j
    rw [finRangeTo, List.mem_toFinset, List.mem_take_iff_idxOf_lt (List.mem_finRange j),
      List.idxOf_finRange, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  simpa only [foldingPrefix, cut, Finset.sum_filter, Function.comp_apply, w,
    ite_mul, one_mul, zero_mul] using
    (hw.monovary ht).sum_mul_comp_perm_le_sum_mul (σ := e)

private theorem wordSize_le_perm (n : ℕ) (hs : Antitone s) (e : Equiv.Perm (Fin (k + 1)))
    (i : Fin (k + 1)) :
    2 ^ (n - foldingPrefix s i.castSucc) ≤ 2 ^ (n - foldingPrefix (s ∘ e) i.castSucc) :=
  Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (foldingPrefix_perm_le hs e i.castSucc) n)

/-- Larger folds first minimize the total number of word cells read. -/
theorem wordReads_le_perm (n : ℕ) (hs : Antitone s) (e : Equiv.Perm (Fin (k + 1))) :
    wordReads n s ≤ wordReads n (s ∘ e) := by
  unfold wordReads
  exact Finset.sum_le_sum fun i _ => wordSize_le_perm n hs e i

/-- If the folds fit the domain, only permutations preserving the schedule attain
the minimum. Equal-sized folds may be interchanged. -/
theorem wordReads_eq_perm_iff {n : ℕ} (hs : Antitone s) (fit : ∑ j, (s j : ℕ) ≤ n)
    (e : Equiv.Perm (Fin (k + 1))) :
    wordReads n s = wordReads n (s ∘ e) ↔ s ∘ e = s := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  unfold wordReads at h
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => wordSize_le_perm n hs e i)] at h
  have pre (i : Fin (k + 2)) : foldingPrefix (s ∘ e) i = foldingPrefix s i := by
    cases i using Fin.lastCases with
    | last =>
      rw [foldingPrefix_last, foldingPrefix_last]
      exact Equiv.sum_comp e (fun j => (s j).val)
    | cast i =>
      have eq := Nat.pow_right_injective (by decide : 1 < 2) (h i (Finset.mem_univ _))
      have le := (foldingPrefix_le s i.castSucc).trans fit
      exact ((tsub_right_inj le ((foldingPrefix_perm_le hs e i.castSucc).trans le)).mp eq).symm
  funext i
  have eq := pre i.succ
  rw [foldingPrefix_succ, foldingPrefix_succ, pre i.castSucc] at eq
  exact PNat.eq (Nat.add_left_cancel eq)

/-- For fixed folds and coefficient cap, a nonincreasing schedule minimizes the
read budget in every coordinate. -/
theorem readBudget_le_perm (n : ℕ) (d : ℕ+) (hs : Antitone s) (e : Equiv.Perm (Fin (k + 1))) :
    readBudget n s d ≤ readBudget n (s ∘ e) d := by
  unfold readBudget
  exact add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (nsmul_le_nsmul_left zero_le (wordReads_le_perm n hs e))))

open CompPoly PFunctor FreeM

/-- The sum of the fold budgets is independent of the order. The schedule changes
the number of representatives that pay for it. -/
private theorem sum_foldCheckBound_perm (b : ℕ) (e : Equiv.Perm (Fin (k + 1))) :
    ∑ i, foldCheckBound (s ∘ e) b i = ∑ i, foldCheckBound s b i := by
  simp only [foldCheckBound, Finset.sum_add_distrib, Function.comp_apply]
  rw [Equiv.sum_comp e (fun j => Arithmetic.nodalInterpolationProfileBound (2 ^ (s j).val)),
    Equiv.sum_comp e (fun j => Arithmetic.linearPassProfile (2 ^ (s j).val))]

/-- A largest first fold minimizes the bound on every arithmetic coordinate.
The order of the remaining folds does not enter this comparison. -/
theorem extractCostBound_le_perm (n : ℕ) (d : ℕ+) (b : ℕ) (hfirst : ∀ i, s i ≤ s 0)
    (e : Equiv.Perm (Fin (k + 1))) :
    extractCostBound n s d b ≤ extractCostBound n (s ∘ e) d b := by
  have cost := sum_foldCheckBound_perm (s := s) b e
  have total : ∑ j, ((s ∘ e) j).val = ∑ j, (s j).val := Equiv.sum_comp e fun j => (s j).val
  unfold extractCostBound scanBound
  rw [cost, total]
  exact add_le_add (nsmul_le_nsmul_left zero_le
    (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (hfirst (e 0)) n))) le_rfl

/-- Larger folds first minimize the thirteen bounds simultaneously. These are
budget comparisons between different protocols. Actual runs may stop early. -/
theorem budget_le_perm (n : ℕ) (d : ℕ+) (hs : Antitone s) (e : Equiv.Perm (Fin (k + 1))) :
    budget n s d ≤ budget n (s ∘ e) d :=
  add_le_add (readBudget_le_perm n d hs e) (arithmeticCounts_mono
    (extractCostBound_le_perm n d d (fun i => hs (Fin.zero_le i)) e))

/-- When the domain fits the schedule, no permutation with a different order of
arities attains the same total budget as this nonincreasing schedule. -/
theorem total_budget_eq_perm_iff {n : ℕ} (d : ℕ+) (hs : Antitone s)
    (fit : ∑ j, (s j : ℕ) ≤ n) (e : Equiv.Perm (Fin (k + 1))) :
    CountCost.total (budget n s d) = CountCost.total (budget n (s ∘ e) d) ↔ s ∘ e = s := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [total_budget, total_budget] at h
  apply (wordReads_eq_perm_iff hs fit e).mp
  have reads := wordReads_le_perm n hs e
  have arith := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => extractCostBound_le_perm (s := s) n d d (fun j => hs (Fin.zero_le j)) e i)
  omega

/-- Mathlib's descending sort attains the coordinatewise minimum over all orders
of the given folds. -/
theorem budget_sortDesc_le (n : ℕ) (s : Fin (k + 1) → ℕ+) (d : ℕ+)
    (e : Equiv.Perm (Fin (k + 1))) :
    budget n (s ∘ Tuple.sortDesc s) d ≤ budget n (s ∘ e) d := by
  have reorder : (s ∘ Tuple.sortDesc s) ∘ (e.trans (Tuple.sortDesc s).symm) = s ∘ e := by
    funext j
    simp
  exact reorder ▸ budget_le_perm n d (Tuple.antitone_sortDesc s) (e.trans (Tuple.sortDesc s).symm)

/-- With the largest arity first, the bound is quadratic even when the arities
and the number of folds vary with the domain. -/
theorem total_budget_sortDesc_le {n : ℕ} (s : Fin (k + 1) → ℕ+) (d : ℕ+)
    (hdom : 2 ^ (∑ i, (s i).val) * d.val ≤ 2 ^ n) :
    CountCost.total (budget n (s ∘ Tuple.sortDesc s) d) ≤ 139 * (2 ^ n) ^ 2 + 174 * 2 ^ n + 2 := by
  refine total_budget_le_of_first_max _ _ ?_ fun i => Tuple.antitone_sortDesc s (Fin.zero_le i)
  have eq : ∑ i, ((s ∘ Tuple.sortDesc s) i).val = ∑ i, (s i).val :=
    Equiv.sum_comp _ (fun i => (s i).val)
  rwa [eq]

end Fri.Extraction
