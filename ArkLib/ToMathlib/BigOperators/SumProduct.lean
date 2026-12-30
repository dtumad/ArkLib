/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# When a product bounds a sum of natural numbers

The block sizes of a folding schedule multiply. If each block has at least two
elements, their product also bounds their sum. The same reasoning applies to
any positive power of the block sizes.

The proof generalizes Alexander Hicks's argument for block sizes in
`Fri/Spec/Extraction/DomainCost.lean`. Parts of this file were produced with Codex.
-/

@[expose] public section

/-- For natural numbers at least two, even the sum is bounded by the product. -/
theorem Finset.sum_le_prod_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 2 ≤ f i) : ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj⟩ := hs
      have le := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
      have two : 2 ≤ ∑ k ∈ s, f k :=
        (hf j (Finset.mem_insert_of_mem hj)).trans
          (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj)
      exact (Nat.add_le_add_left le _).trans
        (Nat.add_le_mul (hf i (Finset.mem_insert_self ..)) (two.trans le))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
