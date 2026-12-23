/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ArkLib.ProofSystem.Fri.Spec.QuerySoundness

/-!
# Distinct FRI queries

For a fixed history, draw a uniform subset of the initial indices. Its acceptance probability
is a ratio of binomial coefficients. Sampling distinct indices satisfies the same density
bound as independent draws, including when too few positions pass.
-/

@[expose] public section

open OracleComp Finset
open scoped ENNReal

namespace Probability

variable {I : Type} [Fintype I]

/-- Probability that a uniform set of a prescribed size lies in a fixed set. -/
theorem prob_uniform_subset (good : Finset I) (k : ℕ)
    [SampleableType {s : Finset I // s.card = k}] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = k}}[s.val ⊆ good] =
      (good.card.choose k : ℝ≥0∞) / (Fintype.card I).choose k := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_finset_len,
    ← card_powersetCard k good]
  congr 2
  apply card_bij (fun s _ => s.val)
  · intro s hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, s.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    obtain ⟨h, hk⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s, hk⟩, by simp [h], rfl⟩

private theorem choose_mul_pow_le {a n : ℕ} (h : a ≤ n) (t : ℕ) :
    a.choose t * n ^ t ≤ n.choose t * a ^ t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← mul_assoc, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (a - t) * n ≤ (n - t) * a := by
      by_cases ht : t ≤ a
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm n a]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left t h) _
      · simp [Nat.sub_eq_zero_of_le (by omega : a ≤ t)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
      mul_mul_mul_comm, mul_mul_mul_comm (n - t)]
    exact Nat.mul_le_mul hstep ih

/-- Distinct uniform queries accept at most as often as independent queries. -/
theorem prob_uniform_subset_le_pow (good : Finset I) (t : ℕ)
    [SampleableType {s : Finset I // s.card = t}] [Nonempty I] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = t}}[s.val ⊆ good] ≤
      ((good.card : ℝ≥0∞) / Fintype.card I) ^ t := by
  have ht : t ≤ Fintype.card I := by
    obtain ⟨s, hs⟩ := Classical.choice (inferInstance : Nonempty {s : Finset I // s.card = t})
    exact hs ▸ card_le_univ s
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hp : 0 < ((Fintype.card I).choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hi : (good.card.choose t : ℝ) / (Fintype.card I).choose t ≤
      ((good.card : ℝ) / Fintype.card I) ^ t := by
    rw [div_pow, div_le_div_iff₀ hp (pow_pos hn _), mul_comm _ (↑((Fintype.card I).choose t) : ℝ)]
    exact_mod_cast choose_mul_pow_le (card_le_univ good) t
  rw [prob_uniform_subset]
  simpa [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_div_of_pos hp,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (good.card : ℝ) / Fintype.card I)] using
    ENNReal.ofReal_le_ofReal hi

end Probability

namespace Fri.Spec

open Domain Polynomial ProximityGap ReedSolomon
variable {F : Type} [NonBinaryField F] [DecidableEq F]
variable {n k : ℕ} {ω : SmoothCosetFftDomain n F}
variable (s : Fin (k + 1) → ℕ+) (d : ℕ+)

/-- The fixed-history query bound for a uniform subset of initial positions. -/
theorem distinct_query_checks_soundness
    (hs : (∑ j, (s j).val) ≤ n) (o : ∀ j, FinalOracleStatement s ω j)
    (α : FinalStatement F k) (θ δ : ℝ) (t : ℕ)
    [SampleableType {z : Finset (Fin (2 ^ n)) // z.card = t}] (hsafe : SafeHistory s d o α θ)
    (hdegree : (finalPolynomial s o).natDegree < d.val)
    (hdist : ∀ u ∈ code ω (2 ^ (∑ j, (s j).val) * d.val),
      δ ≤ (Code.relHammingDist (initialWord s o) u : ℝ)) :
    Pr{let z ← $ᵗ {z : Finset (Fin (2 ^ n)) // z.card = t}}[
      z.val ⊆ acceptingQueries s hs o α] ≤ ENNReal.ofReal (1 - min θ δ) ^ t := by
  refine (Probability.prob_uniform_subset_le_pow _ t).trans (pow_le_pow_left' ?_ t)
  have h := ENNReal.ofReal_le_ofReal
    (acceptingQueries_density_le s d hs o α θ δ hsafe hdegree hdist)
  simpa [ENNReal.ofReal_div_of_pos, show (0 : ℝ) < 2 ^ n by positivity] using h

end Fri.Spec
