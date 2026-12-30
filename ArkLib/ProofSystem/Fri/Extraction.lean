/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.ProofSystem.Fri.Soundness
public import ArkLib.ToCompPoly.Univariate.ArithmeticNodalInterpolation

/-!
# The FRI extractor

This module defines the extractor of FRI's round-by-round knowledge soundness
(`ArkLib/ProofSystem/Fri/Knowledge.lean`) and proves its recovery lemma. The extractor and
the recovery argument follow GMW25, Corollary 5.6. The lemma proved here is weaker than the
corollary, as described below.

The extractor reads the history `w : Fin (k + 1) → F → F` of committed words, the fold challenges
`α` and the final polynomial `q`. A position `z` of the initial domain passes when every fold check
`foldConsistent ω s hs w α q z i` holds. The extractor scans the positions in index order and keeps
the first `D = 2 ^ (∑ j, s j) * d` positions that pass, stopping as soon as it has `D` of them
(`takeFilterFin`). It produces the positions one at a time and never builds the list of all
`2 ^ n` positions. It then interpolates the input word `w 0` at the points `ω z` of the kept
positions, with the quadratic nodal interpolation `CompPoly.Arithmetic.interpolateNodal`. If fewer
than `D` positions pass, it interpolates at all of them.

Suppose no fold is bad, `q` has degree less than `d`, and at least a `1 - θ` fraction of the
positions pass. Then the extracted polynomial has degree less than `D` and agrees with the input
word at every passing position (`extractPolynomial_spec`). This is all the lemma states.
GMW25, Corollary 5.6 also gives binding: enough passing positions determine a unique codeword.
The lemma states no uniqueness. Fewer than `D` positions may pass while the hypothesis on `θ`
holds (for `θ ≥ 1`, even no position at all). Then several polynomials of degree less than `D`
agree with the input word on the passing positions, and the extractor returns one of them. With
no passing position it returns `0`.

## Main definitions

* `Fri.takeFilter`: the first `m` elements of a list that satisfy a predicate, computed
  with an early stop.
* `Fri.takeFilterFrom`, `Fri.takeFilterFin`: the first `m` indices below `N` that
  satisfy a predicate, produced one at a time with an early stop.
* `Fri.acceptingSet`: the positions at which every fold check holds.
* `Fri.selectedPositions`: the first `D` positions of `acceptingSet`, in index order.
* `Fri.extractPolynomial`: the interpolant of the input word at the selected positions.

## Main statements

* `Fri.takeFilterFin_eq`: the scan is `((List.finRange N).filter p).take m`.
* `Fri.extractPolynomial_eq_interpolate`: the extractor is the Lagrange interpolant at the
  selected positions.
* `Fri.extractPolynomial_degree_lt`, `Fri.extractPolynomial_eval` and
  `Fri.extractPolynomial_eq_of_eval_eq` characterize the output on the selected points for
  arbitrary words, challenges and final polynomials. The degree bound
  `Fri.extractPolynomial_natDegree_lt` holds on all of these inputs.
* `Fri.extractPolynomial_spec` extends agreement to every passing position under the recovery
  hypotheses.
* `Fri.extractPolynomial_interpolationCost_le`: the operation count of the interpolation
  step. `ArkLib/ProofSystem/Fri/ExtractionCost.lean` bounds the whole extractor, scan
  included (`Fri.profileArithmetic_extractProgram_le`).

## Implementation notes

* **No failure case.** The legacy extractor (`Fri.Spec.Extractor.extractHistory`) returns `none`
  when fewer than `D` positions pass. Its knowledge theorem therefore assumes
  `min θ δ ≤ 1 - D / 2 ^ n`, under which enough positions pass. `extractPolynomial` interpolates
  at all passing positions in that case. The result has degree less than `D` and agrees with the
  input word at every passing position, the two facts that the knowledge proof needs.
* **Cost.** The extractor makes at most `2 ^ n` position checks of `k + 1` fold checks each, and
  one nodal interpolation at at most `D` nodes, of quadratic cost in `D`
  (`extractPolynomial_interpolationCost_le`). The scan holds only the kept positions, at most `D`
  of them: `takeFilterFin` produces each index when it tests it, where `List.finRange (2 ^ n)`
  would build all `2 ^ n` indices first. `ExtractionCost.lean` gives the extractor, scan and
  interpolation together, as a measured program over `CompPoly.ArithmeticSpec F`
  (`extractProgram`). It proves that the program returns `extractPolynomial` and bounds its
  instructions for each kind (`profileArithmetic_extractProgram_le`, with the closed form
  `extractCostBound_le`).

## References

* [Garreta, A., Mohnblatt, N., Wagner, B., *A Simplified Round-by-round Soundness Proof
  of FRI*][GMW25]

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Domain CompPoly ReedSolomon Polynomial

/-- **The first `m` elements of `l` that satisfy `p`**, in order. The computation stops as soon
as it has found `m` of them. `takeFilter_eq` states that it is `(l.filter p).take m`. -/
def takeFilter {α : Type} (p : α → Bool) : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, a :: l => if p a then a :: takeFilter p m l else takeFilter p (m + 1) l

/-- `takeFilter p m l` is the first `m` elements of `l.filter p`. -/
theorem takeFilter_eq {α : Type} (p : α → Bool) (m : ℕ) (l : List α) :
    takeFilter p m l = (l.filter p).take m := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      by_cases h : p a = true
      · simp only [takeFilter, h, ite_true, List.filter_cons_of_pos h, List.take_succ_cons, ih]
      · simp only [takeFilter, h, Bool.false_eq_true, ite_false,
          List.filter_cons_of_neg h, ih]

/-- **The first `m` indices `j ≥ i` below `N` with `p j`**, in increasing order, among at most
`r` indices. The scan produces the indices `i, i + 1, …` one at a time and stops as soon as it
has `m` of them, without building the list of all indices. `takeFilterFin` starts it at `0` with
`r = N`. -/
def takeFilterFrom {N : ℕ} (p : Fin N → Bool) : ℕ → ℕ → ℕ → List (Fin N)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | m + 1, i, r + 1 =>
    if h : i < N then
      if p ⟨i, h⟩ then ⟨i, h⟩ :: takeFilterFrom p m (i + 1) r
      else takeFilterFrom p (m + 1) (i + 1) r
    else []

/-- From index `i` with `r = N - i` indices left, `takeFilterFrom` is `takeFilter` on the indices
from `i` on. -/
theorem takeFilterFrom_eq {N : ℕ} (p : Fin N → Bool) (m i r : ℕ) (h : i + r = N) :
    takeFilterFrom p m i r = takeFilter p m ((List.finRange N).drop i) := by
  induction r generalizing m i with
  | zero =>
    rw [List.drop_of_length_le (by simp; omega)]
    cases m <;> simp [takeFilterFrom, takeFilter]
  | succ r ih =>
    have hi : i < N := by omega
    have hdrop : (List.finRange N).drop i = ⟨i, hi⟩ :: (List.finRange N).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_finRange]
      rfl
    rw [hdrop]
    cases m with
    | zero => simp [takeFilterFrom, takeFilter]
    | succ m => simp only [takeFilterFrom, hi, dite_true, takeFilter, ih _ (i + 1) (by omega)]

/-- **The first `m` indices below `N` with `p`**, in increasing order. The scan produces the
indices one at a time and stops as soon as it has `m` of them (`takeFilterFrom`).
`takeFilterFin_eq` states that it is `((List.finRange N).filter p).take m`. -/
def takeFilterFin {N : ℕ} (p : Fin N → Bool) (m : ℕ) : List (Fin N) :=
  takeFilterFrom p m 0 N

/-- `takeFilterFin p m` is the first `m` elements of `(List.finRange N).filter p`. -/
theorem takeFilterFin_eq {N : ℕ} (p : Fin N → Bool) (m : ℕ) :
    takeFilterFin p m = ((List.finRange N).filter p).take m := by
  rw [takeFilterFin, takeFilterFrom_eq p m 0 N (Nat.zero_add N), List.drop_zero, takeFilter_eq]

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

/-- **The positions that pass**: the positions `z` of the initial domain at which the fold check
`foldConsistent ω s hs w α q z i` holds at every level `i`. -/
def acceptingSet (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F) :
    Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun z => ∀ i, foldConsistent ω s hs w α q z i = true

/-- **The selected positions**: the first `2 ^ (∑ j, s j) * d` positions that pass, in index
order, or all of them if fewer pass. The scan (`takeFilterFin`) produces the positions one at a
time and stops as soon as it has found enough. -/
def selectedPositions (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F) :
    List (Fin (2 ^ n)) :=
  takeFilterFin (fun z => (List.finRange (k + 1)).all fun i => foldConsistent ω s hs w α q z i)
    (2 ^ (∑ j, (s j : ℕ)) * d)

/-- **The FRI extractor.** From the history `w` of committed words, the fold challenges `α` and
the final polynomial `q`, it interpolates the input word `w 0` at the points `ω z` of the selected
positions (`selectedPositions`), with the nodal interpolation
`CompPoly.Arithmetic.interpolateNodal`. `extractPolynomial_spec` states what it recovers. -/
def extractPolynomial (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F) :
    CPolynomial F :=
  let zs := selectedPositions ω s hs d w α q
  (profileArithmetic (Arithmetic.interpolateNodal (zs.map fun z => ω z).toArray
    (zs.map fun z => w 0 (ω z)).toArray zs.length)).1.val

/-- **The extractor is a Lagrange interpolant.** `extractPolynomial` is the interpolant of the
input word at the points of the selected positions. -/
theorem extractPolynomial_eq_interpolate (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    extractPolynomial ω s hs d w α q =
      CPolynomial.CLagrange.interpolate Finset.univ
        (fun i : Fin (selectedPositions ω s hs d w α q).length =>
          ω (selectedPositions ω s hs d w α q)[i])
        (fun i => w 0 (ω (selectedPositions ω s hs d w α q)[i])) := by
  simp only [extractPolynomial]
  rw [profileArithmetic_certified_fst]
  dsimp only
  congr 2 <;> funext i <;> simp

/-- The extractor keeps at most `2 ^ (∑ j, s j) * d` positions. -/
theorem length_selectedPositions_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    (selectedPositions ω s hs d w α q).length ≤ 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ) := by
  rw [selectedPositions, takeFilterFin_eq, List.length_take]
  exact min_le_left _ _

/-- **The cost of the interpolation step.** The interpolation that `extractPolynomial` runs makes,
for each kind of arithmetic operation, at most `nodalInterpolationProfileBound m` operations, where
`m ≤ 2 ^ (∑ j, s j) * d` is the number of selected positions (`length_selectedPositions_le`).
From four nodes onward this budget is quadratic in `m`. The scan that selects the positions is not
counted. -/
theorem extractPolynomial_interpolationCost_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (kind : ArithmeticCostKind) :
    let zs := selectedPositions ω s hs d w α q
    (profileArithmetic (Arithmetic.interpolateNodal (zs.map fun z => ω z).toArray
      (zs.map fun z => w 0 (ω z)).toArray zs.length)).2 kind ≤
      Arithmetic.nodalInterpolationProfileBound zs.length kind :=
  Arithmetic.profileArithmetic_interpolateNodal_le _ _ _ kind

/-- The positions of `acceptingSet` are those at which the check list of `selectedPositions`
passes. -/
theorem mem_acceptingSet_iff (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (z : Fin (2 ^ n)) :
    z ∈ acceptingSet ω s hs w α q ↔
      ((List.finRange (k + 1)).all fun i => foldConsistent ω s hs w α q z i) = true := by
  simp [acceptingSet, List.all_eq_true]

/-- The extracted polynomial in `Polynomial F`, written as a Lagrange interpolant. -/
private theorem toPoly_extractPolynomial (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    (extractPolynomial ω s hs d w α q).toPoly =
      Lagrange.interpolate Finset.univ
        (fun i : Fin (selectedPositions ω s hs d w α q).length =>
          ω (selectedPositions ω s hs d w α q)[i])
        (fun i => w 0 (ω (selectedPositions ω s hs d w α q)[i])) := by
  rw [extractPolynomial_eq_interpolate, CPolynomial.CLagrange.cinterpolate_eq_interpolate]

section
variable (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)

/-- The scan keeps each passing position at most once. -/
theorem selectedPositions_nodup : (selectedPositions ω s hs d w α q).Nodup := by
  rw [selectedPositions, takeFilterFin_eq]
  exact ((List.nodup_finRange _).filter _).take

private theorem passing_length :
    ((List.finRange (2 ^ n)).filter fun z =>
      (List.finRange (k + 1)).all fun i => foldConsistent ω s hs w α q z i).length =
      (acceptingSet ω s hs w α q).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext z
  simp [mem_acceptingSet_iff]

/-- The number of interpolation nodes is the number of passing positions, capped by the
degree bound. -/
theorem length_selectedPositions :
    (selectedPositions ω s hs d w α q).length =
      min (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) (acceptingSet ω s hs w α q).card := by
  rw [selectedPositions, takeFilterFin_eq, List.length_take, passing_length]

theorem mem_acceptingSet_of_mem_selectedPositions {z : Fin (2 ^ n)}
    (hz : z ∈ selectedPositions ω s hs d w α q) : z ∈ acceptingSet ω s hs w α q := by
  rw [selectedPositions, takeFilterFin_eq] at hz
  exact (mem_acceptingSet_iff ω s hs w α q z).mpr
    (List.mem_filter.mp (List.mem_of_mem_take hz)).2

/-- If the passing positions fit, all of them are selected. -/
theorem mem_selectedPositions_iff_of_card_le
    (h : (acceptingSet ω s hs w α q).card ≤ 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ))
    {z : Fin (2 ^ n)} :
    z ∈ selectedPositions ω s hs d w α q ↔ z ∈ acceptingSet ω s hs w α q := by
  rw [← passing_length ω s hs w α q] at h
  rw [selectedPositions, takeFilterFin_eq, List.take_of_length_le h, List.mem_filter,
    mem_acceptingSet_iff]
  simp

private theorem selectedPoints_injective :
    Function.Injective (fun i : Fin (selectedPositions ω s hs d w α q).length =>
      ω (selectedPositions ω s hs d w α q)[i]) := by
  intro i j h
  exact Fin.ext ((selectedPositions_nodup ω s hs d w α q).getElem_inj_iff.mp
    (CosetFftDomainClass.injective ω h))

/-- The interpolant has degree below the actual number of selected points. With no
selected points this says that it is zero. -/
theorem extractPolynomial_degree_lt :
    (extractPolynomial ω s hs d w α q).toPoly.degree <
      (selectedPositions ω s hs d w α q).length := by
  rw [toPoly_extractPolynomial]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun i : Fin (selectedPositions ω s hs d w α q).length =>
        w 0 (ω (selectedPositions ω s hs d w α q)[i]))
      (selectedPoints_injective ω s hs d w α q).injOn

/-- Every output meets the degree bound, independently of the fold checks and the number
of positions that pass. -/
theorem extractPolynomial_natDegree_lt :
    (extractPolynomial ω s hs d w α q).natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ) := by
  rw [CPolynomial.natDegree_toPoly]
  have hdeg := (extractPolynomial_degree_lt ω s hs d w α q).trans_le
    (WithBot.coe_le_coe.mpr (length_selectedPositions_le ω s hs d w α q))
  by_cases h : (extractPolynomial ω s hs d w α q).toPoly = 0
  · rw [h, natDegree_zero]
    exact Nat.mul_pos (Nat.two_pow_pos _) d.pos
  exact (natDegree_lt_iff_degree_lt h).mpr hdeg

/-- The extractor agrees with the input word on every selected point, even for an
inconsistent history. -/
theorem extractPolynomial_eval {z : Fin (2 ^ n)} (hz : z ∈ selectedPositions ω s hs d w α q) :
    (extractPolynomial ω s hs d w α q).toPoly.eval (ω z) = w 0 (ω z) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [toPoly_extractPolynomial]
  exact Lagrange.eval_interpolate_at_node (i := ⟨i, hi⟩) _
    (selectedPoints_injective ω s hs d w α q).injOn (Finset.mem_univ _)

/-- A polynomial of degree below the number of selected points is the output if it
agrees with the input word at those points. -/
theorem extractPolynomial_eq_of_eval_eq {P : Polynomial F}
    (h : P.degree < (selectedPositions ω s hs d w α q).length)
    (he : ∀ z ∈ selectedPositions ω s hs d w α q, P.eval (ω z) = w 0 (ω z)) :
    (extractPolynomial ω s hs d w α q).toPoly = P := by
  rw [toPoly_extractPolynomial]
  exact (Lagrange.eq_interpolate_of_eval_eq _ (selectedPoints_injective ω s hs d w α q).injOn
    (by rwa [Finset.card_univ, Fintype.card_fin])
    (fun i _ => he _ (List.getElem_mem i.isLt))).symm

end

/-- **The recovery lemma**, after the recovery argument of GMW25, Corollary 5.6. Suppose no fold is
bad for the words `w` and the challenges `α`, the final polynomial `q` has degree less than `d`,
and at least a `1 - θ` fraction of the positions pass (`acceptingSet`). Then the extracted
polynomial has degree less than `2 ^ (∑ j, s j) * d` and agrees with the input word `w 0` at `ω z`
for every passing position `z`.

The lemma states interpolation and agreement on the passing positions only. Unlike the corollary,
it states no binding or uniqueness. For large `θ` the hypothesis allows fewer than
`2 ^ (∑ j, s j) * d` passing positions, even none. Other polynomials of the same degree bound then
agree with `w 0` on the passing positions too, and the extracted polynomial is one of them.

If at least `2 ^ (∑ j, s j) * d` positions pass, the polynomial of the codeword of
`exists_codeword_agree_of_foldConsistent` agrees with the input word at the selected points, and
Lagrange uniqueness makes it the extracted polynomial. Otherwise the extractor interpolates at
every passing position. -/
theorem extractPolynomial_spec (θ : ℝ) (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (hsafe : ∀ j, ¬ FoldBad ω s d θ j (w j) (α j))
    (hq : q.natDegree < (d : ℕ))
    (hlarge : (2 ^ n : ℝ) * (1 - θ) ≤ (acceptingSet ω s hs w α q).card) :
    (extractPolynomial ω s hs d w α q).natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ) ∧
      ∀ z ∈ acceptingSet ω s hs w α q,
        (extractPolynomial ω s hs d w α q).eval (ω z) = w 0 (ω z) := by
  let D := 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)
  refine ⟨extractPolynomial_natDegree_lt ω s hs d w α q, ?_⟩
  simp only [CPolynomial.eval_toPoly]
  by_cases hshort : (acceptingSet ω s hs w α q).card ≤ D
  · -- The scan keeps every passing position.
    exact fun _ hz => extractPolynomial_eval ω s hs d w α q
      ((mem_selectedPositions_iff_of_card_le ω s hs d w α q hshort).mpr hz)
  -- The selected points determine the polynomial of the agreeing codeword.
  obtain ⟨u, hu, hagree⟩ := exists_codeword_agree_of_foldConsistent ω s hs d θ w α q hsafe hq
    (acceptingSet ω s hs w α q) (fun z hz => (Finset.mem_filter.1 hz).2) hlarge
  obtain ⟨P, hP, hPu⟩ := mem_code_iff_eval_of_ne_zero.1 hu
  have eq := extractPolynomial_eq_of_eval_eq ω s hs d w α q (P := P)
    (by
      rw [length_selectedPositions, min_eq_left (le_of_not_ge hshort)]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP))
    (fun z hz => (hPu z).trans
      (hagree z (mem_acceptingSet_of_mem_selectedPositions ω s hs d w α q hz)))
  rw [eq]
  exact fun z hz => (hPu z).trans (hagree z hz)


end Fri
