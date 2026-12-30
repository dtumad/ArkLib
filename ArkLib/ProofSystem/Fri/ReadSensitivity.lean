/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.RealizablePaths
import PolyFun.PFunctor.Free.Path.Observation

/-!
# Terminal polynomial reads in native FRI extraction

For each low coefficient, at most one change per initial position can make the
last fold check pass. There is a field element outside all these forbidden values.
The size guard also matters, since adding a term of degree `d` preserves all the low
coefficients but makes the extractor return zero.

Every implementation of the named extractor must check the guard and all low
coefficients on every run that yields a nonzero polynomial.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Domain CompPoly

/-- Extraction from a nowhere-zero initial word returns zero exactly when no position
passes. This includes arbitrarily few passing positions below the cap. -/
theorem extractPolynomial_eq_zero_iff_of_ne_zero {F : Type} [Field F] [DecidableEq F]
    {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
    (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (w : Fin (k + 1) → F → F)
    (α : Fin (k + 1) → F) (q : CPolynomial F) (nz : ∀ z, w 0 (ω z) ≠ 0) :
    extractPolynomial ω s hs d w α q = 0 ↔
      ∀ z, ¬∀ i, foldConsistent ω s hs w α q z i = true := by
  constructor
  · intro eq z pass
    have pos : 0 < (acceptingSet ω s hs w α q).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pass⟩⟩
    have len : 0 < (selectedPositions ω s hs d w α q).length := by
      rw [length_selectedPositions]
      exact lt_min (Nat.mul_pos (Nat.two_pow_pos _) d.pos) pos
    obtain ⟨i, hi⟩ := List.length_pos_iff_exists_mem.mp len
    have he := extractPolynomial_eval ω s hs d w α q hi
    rw [eq, CPolynomial.toPoly_zero, Polynomial.eval_zero] at he
    exact nz i he.symm
  · exact extractPolynomial_eq_zero_of_no_pass ω s hs d w α q

end Fri

namespace Fri.Extraction

open Domain CompPoly

variable {F : Type} [Field F] {n k : ℕ} (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)
  (α : Fin (k + 1) → F) (w : Fin (k + 1) → F → F)

-- The domain embeds in the field and misses zero. No map the other way can be injective.
include ω in
private theorem exists_outside_image (f : Fin (2 ^ n) → F) : ∃ c, ∀ z, f z ≠ c := by
  by_contra! h
  choose g hg using h
  have inj : Function.Injective g := (show Function.LeftInverse f g from hg).injective
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective
    (inj.comp (CosetFftDomainClass.injective ω)) (g 0)
  exact CosetFftDomainClass.ne_zero ω z (inj hz)

variable [DecidableEq F] (base : CPolynomial F)

-- At each position precisely one value of the coefficient change can pass the last check.
private theorem exists_rejecting_coefficient (i : Fin d) :
    ∃ c : F, extractPolynomial ω s hs d w α (base + CPolynomial.monomial i.val c) = 0 := by
  let j := Fin.last k
  let lhs (z : Fin (2 ^ n)) := (Lagrange.interpolate Finset.univ (fiberPoint ω s hs z j)
    (fun t => w j (fiberPoint ω s hs z j t))).eval (α j)
  obtain ⟨c, avoid⟩ := exists_outside_image ω fun z =>
    (lhs z - base.eval (foldPoint ω s z j)) / foldPoint ω s z j ^ i.val
  refine ⟨c, extractPolynomial_eq_zero_of_no_pass ω s hs d _ _ _ ?_⟩
  intro z all
  have pass := all j
  rw [foldConsistent, dite_eq_right (show ¬ j.val < k by simp [j]),
    RoundConsistency.roundConsistencyCheck_eq_true_iff] at pass
  change lhs z = (base + CPolynomial.monomial i.val c).eval (foldPoint ω s z j) at pass
  rw [CPolynomial.eval_add, CPolynomial.eval_monomial] at pass
  have nz : foldPoint ω s z j ≠ 0 := pow_ne_zero _ (CosetFftDomainClass.ne_zero ω z)
  apply avoid z
  exact (div_eq_iff (pow_ne_zero _ nz)).mpr (by rw [pass, add_sub_cancel_left])

/-- Within the terminal size bound, changing a single guard or coefficient reply
can force a zero result, for arbitrary committed words and challenges. -/
private theorem exists_change (size : base.val.size ≤ d.val)
    (r : Request n s d) (hr : r = .guard ∨ ∃ i, r = .coefficient i) :
    ∃ q : CPolynomial F, guardedExtract ω s hs d ((α, q), w) = 0 ∧
      ∀ t : Request n s d, t ≠ r → answer ω s d ((α, q), w) t = answer ω s d ((α, base), w) t := by
  have same (m : ℕ) (c : F) (j : Fin d) (h : j.val ≠ m) :
      (base + CPolynomial.monomial m c).coeff j = base.coeff j := by
    rw [CPolynomial.coeff_add, CPolynomial.coeff_monomial, ite_eq_right h, add_zero]
  rcases hr with rfl | ⟨i, rfl⟩
  · obtain ⟨q, bad, low⟩ := exists_polynomial d false fun i => base.coeff i
    refine ⟨q, ite_eq_right (of_decide_eq_false bad), ?_⟩
    intro t ht
    cases t with
    | guard => exact absurd rfl ht
    | coefficient j => exact low j
    | _ => rfl
  · obtain ⟨c, reject⟩ := exists_rejecting_coefficient ω s hs d α w base i
    have fit : (base + CPolynomial.monomial i.val c).val.size ≤ d.val := by
      rw [← CPolynomial.mem_degreeLT_iff_size_le, CPolynomial.degreeLT_toPoly,
        Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [CPolynomial.toPoly_coeff, CPolynomial.coeff_add,
        CPolynomial.coeff_eq_zero_of_size_le _ (size.trans hj), CPolynomial.coeff_monomial,
        ite_eq_right (i.isLt.trans_le hj).ne', zero_add]
    refine ⟨base + CPolynomial.monomial i.val c, ?_, ?_⟩
    · rw [guardedExtract, ite_eq_left fit]
      exact reject
    intro t ht
    cases t with
    | guard => exact (decide_eq_true fit).trans (decide_eq_true size).symm
    | coefficient j =>
      exact same i.val c j fun eq => ht (congrArg Request.coefficient (Fin.ext eq))
    | _ => rfl

open Interactive Interaction OracleComp PFunctor FreeM

variable {ω s hs d} {l : ℕ} {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
  {θ δ : ℝ} {code : FreeM (historyInterface ω s hs d).ops (Option (CPolynomial F))}

/-- Every history is the history of a transcript. If each transcript admits a witness,
realizing the native extractor is equivalent to computing its function on histories. -/
theorem uniformlyRealizedBy_iff_run_history (inh : ∀ tr, Nonempty (WitOut tr)) :
    (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (interface ω s hs d WitOut) code ↔
    ∀ y, (historyInterface ω s hs d).run code y = some (guardedExtract ω s hs d y) := by
  constructor
  · rintro h ⟨⟨a, p⟩, u⟩
    obtain ⟨stmt, tr, eq⟩ := exists_extractionHistory n l s u a p
    obtain ⟨out⟩ := inh tr
    have e := h stmt tr out
    rw [friStraightLineExtractor_run, OracleComp.pure_inj] at e
    rw [← eq]
    exact e.symm
  · intro h stmt tr out
    rw [friStraightLineExtractor_run, OracleComp.pure_inj]
    exact (h (extractionHistory s stmt tr)).symm

/-- Every nonzero result requires reading the size guard and every low coefficient.
The program must compute the named function on all histories, including rejections. -/
theorem mem_positions_of_ne_zero
    (h : ∀ y, (historyInterface ω s hs d).run code y = some (guardedExtract ω s hs d y))
    (y : FinalStatement F k × (Fin (k + 1) → F → F))
    (nz : guardedExtract ω s hs d y ≠ 0)
    (r : Request n s d) (hr : r = .guard ∨ ∃ i, r = .coefficient i) :
    Sum.inl r ∈ Path.positions code
      (Path.ofHandler ((historyInterface ω s hs d).answer y) code) := by
  rcases y with ⟨⟨a, p⟩, u⟩
  have size : p.val.size ≤ d.val := by
    by_contra bad
    exact nz (ite_eq_right bad)
  obtain ⟨q, zero, agree⟩ := exists_change ω s hs d a u p size r hr
  let A := historyInterface ω s hs d
  refine Path.mem_positions_of_output_ne (g := A.answer ((a, q), u)) ?_ ?_
  · rintro (t | op) ne
    · exact agree t (fun e => ne (congrArg Sum.inl e))
    · rfl
  · rw [output_ofHandler, output_ofHandler]
    change A.run code ((a, q), u) ≠ A.run code ((a, p), u)
    rw [h, h, zero, ne_eq, Option.some.injEq]
    exact Ne.symm nz

end Fri.Extraction
