/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.Extraction
public import ArkLib.ProofSystem.Fri.Fibers
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
# Selecting positions from one period of checks

All positions in a first fold fiber pass or fail together, even when the committed
words disagree. The first block contains one position per fiber. Scan that block,
stopping if the cap is reached. To recover the selected positions in index order,
repeat its passing offsets in successive blocks, stopping at the original cap.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

private def blocks {a : ℕ} {β γ : Type} (f : Fin a → β → γ) (xs : List β)
    (m : ℕ) : List γ :=
  -- Enough copies to reach the cap. If the last block is partial, discard its suffix.
  if xs.isEmpty then [] else
    (((List.finRange a).take ((m - 1) / xs.length + 1)).flatMap fun i => xs.map (f i)).take m

private theorem blocks_eq {a : ℕ} {β γ : Type} (f : Fin a → β → γ)
    (xs : List β) (m : ℕ) :
    blocks f xs m = ((List.finRange a).flatMap fun i => xs.map (f i)).take m := by
  unfold blocks
  generalize List.finRange a = rows
  by_cases hx : xs = []
  · simp [hx]
  rw [ite_eq_right (by simpa using hx)]
  let r := (m - 1) / xs.length + 1
  by_cases h : rows.length ≤ r
  · rw [List.take_of_length_le h]
  have len (as : List (Fin a)) :
      (as.flatMap fun i => xs.map (f i)).length = as.length * xs.length := by
    induction as with
    | nil => simp
    | cons i as ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  have bound : m ≤ ((rows.take r).flatMap fun i => xs.map (f i)).length := by
    rw [len, List.length_take, min_eq_left (le_of_not_ge h)]
    have hit : m - 1 < r * xs.length :=
      (Nat.div_lt_iff_lt_mul (List.length_pos_of_ne_nil hx)).mp (Nat.lt_succ_self _)
    omega
  conv_rhs => rw [← List.take_append_drop r rows, List.flatMap_append,
    List.take_append_of_le_length bound]

private theorem blocks_take {a : ℕ} {β γ : Type} (f : Fin a → β → γ)
    (xs : List β) (m : ℕ) :
    blocks f (xs.take m) m = ((List.finRange a).flatMap fun i => xs.map (f i)).take m := by
  rw [blocks_eq]
  by_cases hx : xs.length ≤ m
  · rw [List.take_of_length_le hx]
  generalize List.finRange a = rows
  cases rows with
  | nil => rfl
  | cons i rows =>
    rw [List.flatMap_cons, List.flatMap_cons, List.take_append_of_le_length
      (by simp [le_of_not_ge hx]), List.take_append_of_le_length (by simp [le_of_not_ge hx])]
    simp

variable {r w N : ℕ}

private def atOffset (h : r * w = N) (i : Fin r) (j : Fin w) : Fin N :=
  ⟨i.val * w + j.val, (Nat.add_lt_add_left j.isLt _).trans_le
    (by rw [← Nat.succ_mul, ← h]; exact Nat.mul_le_mul_right _ i.isLt)⟩

private theorem finRange_blocks (h : r * w = N) :
    List.finRange N = (List.finRange r).flatMap fun i =>
      (List.finRange w).map (atOffset h i) := by
  subst N
  rw [← List.ofFn_id, List.ofFn_mul, List.flatMap_def]
  simp only [List.ofFn_eq_map]
  rfl

private theorem takeFilterFin_blocks (h : r * w = N) (p : Fin N → Bool) (q : Fin w → Bool)
    (hp : ∀ i j, p (atOffset h i j) = q j) (m : ℕ) :
    blocks (atOffset h) (takeFilterFin q m) m = takeFilterFin p m := by
  rw [takeFilterFin_eq, blocks_take, takeFilterFin_eq, finRange_blocks h, List.filter_flatMap]
  congr 2
  funext i
  rw [List.filter_map, show p ∘ atOffset h i = q from funext (hp i)]

open Domain CompPoly

variable {n k : ℕ} {F : Type} [Field F] [DecidableEq F] (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

include hs in
private theorem first_card :
    2 ^ foldingPrefix s (Fin.succ 0) * 2 ^ (n - foldingPrefix s (Fin.succ 0)) = 2 ^ n := by
  rw [Nat.mul_comm, pow_sub_mul_pow _ ((foldingPrefix_le s _).trans hs)]

/-- Reconstruct the first `m` passing positions from their offsets in the first block.
The copies only require index arithmetic. Values of the first word can still differ
on those positions and enter the interpolation separately. -/
@[no_expose] def liftPositions (m : ℕ) (offsets : List (FoldIndex n s 0)) : List (Fin (2 ^ n)) :=
  blocks (atOffset (first_card s hs)) offsets m

/-- The first block suffices to recover the original scan in the same order with
the same stopping rule. -/
theorem liftPositions_eq (v : Fin (k + 1) → F → F) (a : Fin (k + 1) → F)
    (q : CPolynomial F) :
    let m := 2 ^ (∑ j, (s j : ℕ)) * d.val
    let ok := fun z => (List.finRange (k + 1)).all (foldConsistent ω s hs v a q z)
    liftPositions s hs m (takeFilterFin (ok ∘ representative s 0) m) =
      selectedPositions ω s hs d v a q := by
  intro m ok
  apply takeFilterFin_blocks
  intro i j
  dsimp only [ok, Function.comp_apply]
  rw [foldConsistent_eq_of_first_eq ω s hs v a q (z' := representative s 0 j) ?_]
  rw [foldIndex_representative]
  apply Fin.ext
  simp only [foldIndex, CosetFftDomainClass.sqFoldMapGen, atOffset, Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

end Fri
