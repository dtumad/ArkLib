/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import ArkLib.ProofSystem.Fri.Spec.DistinctQueries

/-!
# Checks for uniform subsets

Two distinct probes of a four-point domain must fail if only one position passes.
-/

open OracleComp Finset
open scoped ENNReal

-- Sampling a pair with replacement would give 1/4 and 1/16 in these two cases.
local instance : Nonempty {s : Finset (Fin 4) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ {0, 1}] =
    (1 / 6 : ℝ≥0∞) := by
  rw [Probability.prob_uniform_subset]
  norm_num [Nat.choose]

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ {0}] = 0 := by
  rw [Probability.prob_uniform_subset]
  norm_num [Nat.choose]
