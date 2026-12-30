/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.ProofSystem.Fri.FiberScan
public import ArkLib.ToCompPoly.Univariate.ArithmeticEvaluation
public import ArkLib.ToCompPoly.Univariate.ArithmeticMeasured

/-!
# The FRI extractor as a measured program

This module gives the FRI extractor `extractPolynomial` (`Extraction.lean`), scan and
interpolation together, as a named program over the arithmetic instruction set
`CompPoly.ArithmeticSpec F`. It proves that the program returns `extractPolynomial` and bounds the
instructions it makes, for each kind of instruction, by an explicit vector.

The program has three layers.

* **The fold check** (`foldCheckProgram`). At a position `z` and a level `i`, it interpolates word
  `i` at the `2 ^ s i` points `fiberPoint ω s hs z i` with the nodal interpolation
  `CompPoly.Arithmetic.interpolateNodal`, evaluates the interpolant at `α i` by Horner's method,
  computes the next value and compares the two with one equality test. The next value is word
  `i + 1` at `foldPoint ω s z i` if `i < k`. If `i = k`, it is the final polynomial `q` there,
  evaluated by Horner's method. The program returns `foldConsistent ω s hs w α q z i`, the check of
  the protocol, computed through the same interpolant.
* **The scan** (`scanProgram`). It checks the first position in each first fold fiber,
  stopping earlier if `D = 2 ^ (∑ j, s j) * d` positions have passed. Every other position in
  that fiber has the same checks. Repeating the passing offsets in index order up to the
  original cap gives `selectedPositions` (`liftPositions_eq`).
* **The extractor** (`extractProgram`). It runs the scan, then `interpolateNodal` at the points of
  the kept positions, as `extractPolynomial` does. It returns `extractPolynomial`.

The cost of the fold check at the last level grows with the number of coefficients of `q`, and
nothing else in the input `(w, α, q)` bounds that number: the extractor runs on every statement,
including those whose final polynomial fails the degree check of the final fold. The budgets
therefore take a bound `e` on the number of coefficients of `q`. A final polynomial of degree less
than `d`, which passes that check, has at most `d` coefficients
(`CompPoly.CPolynomial.size_le_of_natDegree_lt`), and `e = d` then gives a budget in the protocol
parameters alone (`profileArithmetic_extractProgram_le_of_natDegree_lt`).

## What is charged

The program charges the instructions of `CompPoly.ArithmeticOp F` that it and the programs it
calls make: field additions, subtractions, multiplications, inversions and equality tests, the
node and value reads of `interpolateNodal`, the coefficient reads of Horner evaluation and of
`interpolateNodal`, and the metadata ticks of these programs. The program does not charge:

* computing the fiber points `fiberPoint ω s hs z i`, the fold points `foldPoint ω s z i` and the
  domain points `ω z` from `ω` and `s`;
* reading the words `w` and the challenges `α`, and building the node and value arrays of the
  interpolations from the words;
* direct access to the supplied final polynomial `q` and to the length of its coefficient array.
  Horner evaluation charges one coefficient read per coefficient of `q`, and nothing else
  charges for `q`;
* index arithmetic, list traversal, the scan's bookkeeping and the code between instructions;
* the bit complexity of field elements.

The bounds are therefore operation counts for the stated instruction set, not running time. The
legacy extractor (`ArkLib/ProofSystem/Fri/Spec/Extraction/`) charges more: reads of the retained
words, domain points, challenges and final polynomial, a request for the degree of the final
polynomial, setup and cache operations, and point arithmetic such as the squarings that compute
projected query points. The count of this module is narrower in those respects.

## Main definitions

* `Fri.allProgram`, `Fri.takeFilterFromProgram`: `List.all` with its short-circuit
  and `takeFilterFrom` with its early stop, over certified checks.
* `Fri.Tables` packages indexed points and word cells. `Fri.extractProgram_tables` shows
  that substituting these lookups preserves the whole arithmetic program.
* `Fri.foldCheckProgram`, `Fri.foldCheckBound`: the fold check and its budget.
* `Fri.scanProgram`, `Fri.scanBound`: the scan and its budget.
* `Fri.extractProgram`, `Fri.extractCostBound`: the extractor and its budget.
* `Fri.ExtractorInput`, `Fri.extractBudgetedProgram`: the extractor as a
  `PFunctor.FreeM.BudgetedProgram` on the inputs whose final polynomial has at most `e`
  coefficients.

## Main statements

* `Fri.profileArithmetic_foldCheckProgram_fst`,
  `Fri.profileArithmetic_foldCheckProgram_le`: the fold check returns `foldConsistent` and
  fits `foldCheckBound`.
* `Fri.profileArithmetic_scanProgram_fst`, `Fri.profileArithmetic_scanProgram_le`:
  the scan returns `selectedPositions` and fits `scanBound`.
* `Fri.profileArithmetic_extractProgram_fst`,
  `Fri.profileArithmetic_extractProgram_le`: the extractor returns `extractPolynomial` and
  fits `extractCostBound`.
* `Fri.profileArithmetic_extractProgram_le_of_natDegree_lt`: for a final polynomial of
  degree less than `d`, the extractor fits `extractCostBound` with `e = d`.
* `Fri.extractCostBound_le`: the closed form of the field-operation coordinates.
* `Fri.extractBudgetedProgram_budget`: the budget of the packaged extractor is
  `extractCostBound`.

## Implementation notes

* **Every path.** An answer of `ArithmeticSpec F` is fixed by its instruction. Each program
  therefore has one completed path, and its profile is the charge of that path
  (`CompPoly.costAtMost_arithmeticMeasuredProgram_iff`). A profile bound bounds every execution
  path.
* **The interpolation budget.** The extractor interpolates at the `m ≤ D` kept positions. The
  budget `nodalInterpolationProfileBound m` is not monotone in `m`. The extractor's budget uses
  `nodalInterpolationProfileBoundUpTo D`, the componentwise maximum of
  `nodalInterpolationProfileBound m` over at most `D` nodes. No single node count need maximize
  every coordinate: at `D = 4` the maximum of `add` comes from four nodes and the maximum of `eq`
  from three.
* **What the closed form overcounts.** `extractCostBound_le` charges all `k + 1` fold checks
  and the evaluation of `q` for each of the `2 ^ (n - s 0)` representatives. Each representative
  needs checks only up to its first failure. The scan stops after `D` successes. The bound
  charges every level `M`, a
  common upper bound on the fiber sizes, and it uses the factor `8` of
  `nodalInterpolationProfileBound_le_eight_mul_sq` for all five field coordinates. Its term
  `8 * D ^ 2` budgets the final interpolation through the cap `D` on the number of kept
  positions.
* **The knowledge state function.** `extractBudgetedProgram ω s hs d d` is the program of the
  query round's leaf stage in the measured knowledge state function of `fri`
  (`MeasuredKnowledge.lean`). The query round's leaf map receives every final statement, including
  one whose final polynomial fails the degree check, and a uniform cap `e = d` needs
  `q.val.size ≤ d`. That leaf therefore runs the program only when `q` has at most `d`
  coefficients and returns `0` otherwise, which does not change the knowledge relation
  (`finalRelation_guardedExtract_iff`).

## References

* [Garreta, A., Mohnblatt, N., Wagner, B., *A Simplified Round-by-round Soundness Proof
  of FRI*][GMW25]

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Domain CompPoly OracleComp PFunctor.FreeM

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Certified scans -/

section Scans

/-- **`List.all` as a program.** From a certified program `check a` for each `p a`, it runs the
checks along `l` in order and stops at the first that fails. It returns `l.all p`. -/
def allProgram {A : Type} (p : A → Bool)
    (check : (a : A) → OracleComp (ArithmeticSpec F) {b : Bool // b = p a}) :
    (l : List A) → OracleComp (ArithmeticSpec F) {b : Bool // b = l.all p}
  | [] => pure ⟨true, rfl⟩
  | a :: l => do
    let b ← check a
    if hb : b.val = true then
      let r ← allProgram p check l
      pure ⟨r.val, by rw [r.property, List.all_cons, ← b.property, hb, Bool.true_and]⟩
    else
      pure ⟨false, by rw [List.all_cons, ← b.property, Bool.eq_false_iff.2 hb, Bool.false_and]⟩

/-- If each check `check a` costs at most `B a`, then `allProgram p check l` costs at most the sum
of `B` along `l`. -/
theorem profileArithmetic_allProgram_le {A : Type} (p : A → Bool)
    (check : (a : A) → OracleComp (ArithmeticSpec F) {b : Bool // b = p a})
    (B : A → ArithmeticCost) (hB : ∀ a, (profileArithmetic (check a)).2 ≤ B a) (l : List A) :
    (profileArithmetic (allProgram p check l)).2 ≤ (l.map B).sum := by
  induction l with
  | nil => simp [allProgram]
  | cons a l ih =>
    intro kind
    simp only [allProgram, profileArithmetic_bind_certified, List.map_cons, List.sum_cons,
      Pi.add_apply]
    by_cases hp : p a = true
    · simp only [hp, dite_true, profileArithmetic_bind_certified, profileArithmetic_pure,
        add_zero]
      exact Nat.add_le_add (hB a kind) (ih kind)
    · simp only [hp, Bool.false_eq_true, dite_false, profileArithmetic_pure, Pi.zero_apply,
        add_zero]
      exact (hB a kind).trans (Nat.le_add_right _ _)

/-- **`takeFilterFrom` as a program.** From a certified program `check z` for each `p z`, it runs
the checks at the indices `i, i + 1, …` in order, among at most `r` indices, and stops as soon as
`m` of them have passed. It returns `takeFilterFrom p m i r`. -/
def takeFilterFromProgram {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z}) :
    (m i r : ℕ) → OracleComp (ArithmeticSpec F) {l : List (Fin N) // l = takeFilterFrom p m i r}
  | 0, _, _ => pure ⟨[], by simp [takeFilterFrom]⟩
  | _ + 1, _, 0 => pure ⟨[], by simp [takeFilterFrom]⟩
  | m + 1, i, r + 1 =>
    if h : i < N then do
      let b ← check ⟨i, h⟩
      if hb : b.val = true then
        let rest ← takeFilterFromProgram p check m (i + 1) r
        pure ⟨⟨i, h⟩ :: rest.val, by
          rw [rest.property, takeFilterFrom, dite_eq_left h, ite_eq_left (b.property ▸ hb)]⟩
      else
        let rest ← takeFilterFromProgram p check (m + 1) (i + 1) r
        pure ⟨rest.val, by
          rw [rest.property, takeFilterFrom, dite_eq_left h,
            ite_eq_right fun hp => hb (b.property.trans hp)]⟩
    else pure ⟨[], by rw [takeFilterFrom, dite_eq_right h]⟩

/- Building the result after each recursive call leaves a stack of binds around the rest
of the scan. In the free monad each bind traverses every subsequent request. Instead, collect
the passing indices in reverse order and reverse them once on return. -/
private def gatherPassing {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z})
    {out : List (Fin N)} : (m i r : ℕ) → (acc : List (Fin N)) →
    acc.reverse ++ takeFilterFrom p m i r = out →
    OracleComp (ArithmeticSpec F) {l : List (Fin N) // l = out}
  | 0, _, _, acc, inv => pure ⟨acc.reverse, by simpa [takeFilterFrom] using inv⟩
  | _ + 1, _, 0, acc, inv => pure ⟨acc.reverse, by simpa [takeFilterFrom] using inv⟩
  | m + 1, i, r + 1, acc, inv =>
    if h : i < N then do
      let b ← check ⟨i, h⟩
      if hb : b.val = true then
        gatherPassing p check m (i + 1) r (⟨i, h⟩ :: acc) (by
          rw [← inv, takeFilterFrom, dite_eq_left h, ite_eq_left (b.property ▸ hb),
            List.reverse_cons, List.append_assoc, List.singleton_append])
      else
        gatherPassing p check (m + 1) (i + 1) r acc (by
          rw [← inv, takeFilterFrom, dite_eq_left h,
            ite_eq_right fun hp => hb (b.property.trans hp)])
    else pure ⟨acc.reverse, by simpa [takeFilterFrom, h] using inv⟩

private theorem gatherPassing_eq {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z})
    {out : List (Fin N)} (m i r : ℕ) (acc : List (Fin N))
    (inv : acc.reverse ++ takeFilterFrom p m i r = out) :
    gatherPassing p check m i r acc inv = (do
      let zs ← takeFilterFromProgram p check m i r
      pure ⟨acc.reverse ++ zs.val, by rw [zs.property, inv]⟩) := by
  induction r generalizing m i acc with
  | zero => cases m <;> simp [gatherPassing, takeFilterFromProgram]
  | succ r ih =>
    cases m with
    | zero => simp [gatherPassing, takeFilterFromProgram]
    | succ m =>
      by_cases h : i < N
      · simp only [gatherPassing, takeFilterFromProgram, h, dite_true, bind_assoc]
        congr 1
        funext b
        split
        · rw [ih]
          simp only [bind_assoc, LawfulMonad.pure_bind, List.reverse_cons, List.append_assoc,
            List.singleton_append]
        · rw [ih]
          simp only [bind_assoc, LawfulMonad.pure_bind]
      · simp [gatherPassing, takeFilterFromProgram, h]

/-- Collect passing indices in reverse order, then reverse once at the end of the scan. -/
@[no_expose] def takeFilterFromProgramTR {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z})
    (m i r : ℕ) : OracleComp (ArithmeticSpec F) {l : List (Fin N) // l = takeFilterFrom p m i r} :=
  gatherPassing p check m i r [] rfl

/-- The compiled scan preserves the full tree of arithmetic requests and its result. -/
@[csimp] theorem takeFilterFromProgram_eq_tr :
    @takeFilterFromProgram = @takeFilterFromProgramTR := by
  funext F _ _ N p check m i r
  symm
  refine (gatherPassing_eq (out := takeFilterFrom p m i r) p check m i r [] rfl).trans ?_
  simp

/-- If each check costs at most `C`, then `takeFilterFromProgram p check m i r`, which runs at
most `r` checks, costs at most `r • C`. -/
theorem profileArithmetic_takeFilterFromProgram_le {N : ℕ} (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z})
    (C : ArithmeticCost) (hC : ∀ z, (profileArithmetic (check z)).2 ≤ C) (m i r : ℕ) :
    (profileArithmetic (takeFilterFromProgram p check m i r)).2 ≤ r • C := by
  induction r generalizing m i with
  | zero =>
    intro kind
    cases m <;> simp [takeFilterFromProgram]
  | succ r ih =>
    intro kind
    cases m with
    | zero => simp [takeFilterFromProgram]
    | succ m =>
      rw [succ_nsmul, Pi.add_apply]
      by_cases h : i < N
      · simp only [takeFilterFromProgram, h, dite_true, profileArithmetic_bind_certified,
          Pi.add_apply]
        by_cases hp : p ⟨i, h⟩ = true
        · simp only [hp, dite_true, profileArithmetic_bind_certified, profileArithmetic_pure,
            add_zero]
          exact (Nat.add_le_add (hC _ kind) (ih m (i + 1) kind)).trans_eq (Nat.add_comm _ _)
        · simp only [hp, Bool.false_eq_true, dite_false, profileArithmetic_bind_certified,
            profileArithmetic_pure, add_zero]
          exact (Nat.add_le_add (hC _ kind) (ih (m + 1) (i + 1) kind)).trans_eq (Nat.add_comm _ _)
      · simp [takeFilterFromProgram, h]

/-- Restricting the check to an initial segment can only reduce its charges.
This accounts for early termination in both scans. -/
theorem profileArithmetic_takeFilterFromProgram_mono {N W : ℕ} (hw : W ≤ N)
    (p : Fin N → Bool)
    (check : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z})
    (m i : ℕ) {r R : ℕ} (hr : r ≤ R) :
    (profileArithmetic (takeFilterFromProgram (p ∘ Fin.castLE hw)
      (fun j => check (Fin.castLE hw j)) m i r)).2 ≤
    (profileArithmetic (takeFilterFromProgram p check m i R)).2 := by
  induction r generalizing m i R with
  | zero =>
    intro kind
    cases m <;> simp [takeFilterFromProgram]
  | succ r ih =>
    cases R with
    | zero => omega
    | succ R =>
      cases m with
      | zero => simp [takeFilterFromProgram]
      | succ m =>
        have next := Nat.le_of_succ_le_succ hr
        by_cases hi : i < W
        · have hn := hi.trans_le hw
          simp only [takeFilterFromProgram, hi, hn, dite_true, profileArithmetic_bind_certified,
            Function.comp_apply, Fin.castLE_mk]
          by_cases h : p ⟨i, hn⟩ = true <;>
            simp only [h, Bool.false_eq_true, dite_false, dite_true,
              profileArithmetic_bind_certified, profileArithmetic_pure, add_zero] <;>
            exact add_le_add le_rfl (ih _ _ next)
        · intro kind
          rw [takeFilterFromProgram, dite_eq_right hi, profileArithmetic_pure]
          exact Nat.zero_le _


end Scans

/-! ### The fold check -/

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

/-! ### Access by domain index -/

open CosetFftDomainClass (sqFoldMapGen pow_eq_subdomain_sqFoldMapGen)

/-- Entries used by the scan and the final interpolation. The equations let a caller
provide prepared arrays without changing the program's result or instruction trace. -/
structure Tables (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
    (w : Fin (k + 1) → F → F) where
  /-- Domain point at an index of the indicated level. -/
  point : (r : ℕ) → Fin (2 ^ (n - r)) → F
  /-- Value of the committed word at an index of its own domain. -/
  cell : (i : Fin (k + 1)) → Fin (2 ^ (n - foldingPrefix s i.castSucc)) → F
  point_eq : ∀ r j, point r j = ω.subdomain r j
  cell_eq : ∀ i j, cell i j = w i (ω.subdomain (foldingPrefix s i.castSucc) j)

namespace Tables

variable (w : Fin (k + 1) → F → F)

/-- Evaluate each entry directly. -/
def direct : Tables ω s w where
  point r j := ω.subdomain r j
  cell i j := w i (ω.subdomain (foldingPrefix s i.castSucc) j)
  point_eq _ _ := rfl
  cell_eq _ _ := rfl

variable {ω s w} (T : Tables ω s w)

omit [DecidableEq F] in
theorem eq_direct : T = direct ω s w := by
  obtain ⟨p, v, hp, hv⟩ := T
  have ep := funext fun r => funext (hp r)
  have ev := funext fun i => funext (hv i)
  subst p v
  rfl

/-- Read word `i` on the path through the initial position `z`. -/
def onPath (z : Fin (2 ^ n)) (i : Fin (k + 1)) : F :=
  T.cell i (sqFoldMapGen z)

omit [DecidableEq F] in
theorem onPath_eq (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    T.onPath z i = w i (ω z ^ 2 ^ foldingPrefix s i.castSucc) := by
  rw [onPath, T.cell_eq, pow_eq_subdomain_sqFoldMapGen]

omit [DecidableEq F] in
theorem onPath_zero (z : Fin (2 ^ n)) : T.onPath z 0 = w 0 (ω z) := by
  rw [onPath_eq, Fin.castSucc_zero, foldingPrefix_zero, pow_zero, pow_one]

end Tables

omit [DecidableEq F] in
/-- The array of the values of `xs : Fin m → F`, read at `t : Fin m` with default `0`, gives
`xs t`. -/
private theorem getD_ofFn {m : ℕ} (xs : Fin m → F) (t : Fin m) :
    (Array.ofFn xs)[t.val]?.getD 0 = xs t := by
  simp

/-- The interpolant at `m` distinct points has at most `m` coefficients. -/
private theorem size_interpolate_le {m : ℕ} {xs : Fin m → F} (hxs : Function.Injective xs)
    (ys : Fin m → F) :
    (CPolynomial.CLagrange.interpolate Finset.univ xs ys).val.size ≤ m := by
  rw [← CPolynomial.mem_degreeLT_iff_size_le, CPolynomial.degreeLT_toPoly,
    Polynomial.mem_degreeLT, CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  simpa using Lagrange.degree_interpolate_lt (s := Finset.univ) ys hxs.injOn

/-- **The next value of the fold check** as a program: word `i + 1` at the fold point
`foldPoint ω s z i`, read without charge, if `i < k`, and the final polynomial `q` at that point,
evaluated by Horner's method, if `i = k`. -/
def nextValueProgram (w : Fin (k + 1) → F → F) (q : CPolynomial F) (z : Fin (2 ^ n))
    (i : Fin (k + 1)) (T : Tables ω s w := .direct ω s w) :
    OracleComp (ArithmeticSpec F) {a : F // a =
      if h : (i : ℕ) < k then w ⟨i + 1, by omega⟩ (foldPoint ω s z i)
      else q.eval (foldPoint ω s z i)} :=
  if h : (i : ℕ) < k then
    pure ⟨T.onPath z ⟨i + 1, by omega⟩, by rw [dite_eq_left h, T.onPath_eq]; rfl⟩
  else do
    let a ← Arithmetic.evalRawHorner q.val (T.point (foldingPrefix s i.succ) (sqFoldMapGen z))
    pure ⟨a.val, by
      rw [dite_eq_right h, a.property, CPolynomial.Raw.eval_val, T.point_eq,
        pow_eq_subdomain_sqFoldMapGen]
      rfl⟩

/-- **The fold check as a program.** At the position `z` and the level `i`, it interpolates word
`i` at the `2 ^ s i` points `fiberPoint ω s hs z i` with `interpolateNodal`, evaluates the
interpolant at `α i` by Horner's method, computes the next value (`nextValueProgram`) and compares
the two with one equality test. It returns `foldConsistent ω s hs w α q z i`. -/
def foldCheckProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (z : Fin (2 ^ n)) (i : Fin (k + 1)) (T : Tables ω s w := .direct ω s w) :
    OracleComp (ArithmeticSpec F) {b : Bool // b = foldConsistent ω s hs w α q z i} := do
  let p ← Arithmetic.interpolateNodal
    (Array.ofFn fun t => T.point (foldingPrefix s i.castSucc) (fiberAddress s hs z i t))
    (Array.ofFn fun t => T.cell i (fiberAddress s hs z i t)) (2 ^ (s i : ℕ))
  let y ← Arithmetic.evalRawHorner p.val.val (α i)
  let next ← nextValueProgram ω s w q z i T
  let b ← Arithmetic.eq y.val next.val
  pure ⟨b.val, by
    rw [b.property, y.property, CPolynomial.Raw.eval_val, p.property, next.property]
    simp only [getD_ofFn, T.point_eq, T.cell_eq]
    rfl⟩

/-- The fold check returns `foldConsistent ω s hs w α q z i`. -/
theorem profileArithmetic_foldCheckProgram_fst (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    (profileArithmetic (foldCheckProgram ω s hs w α q z i)).1.val =
      foldConsistent ω s hs w α q z i :=
  profileArithmetic_certified_val _

/-- **The budget of a fold check** at the level `i`, for a final polynomial of at most `e`
coefficients: `nodalInterpolationProfileBound (2 ^ s i)` for the interpolation,
`linearPassProfile (2 ^ s i)` for the Horner evaluation of the interpolant, `linearPassProfile e`
for the Horner evaluation of the final polynomial at the last level, and one equality test. -/
def foldCheckBound (e : ℕ) (i : Fin (k + 1)) : ArithmeticCost :=
  Arithmetic.nodalInterpolationProfileBound (2 ^ (s i : ℕ)) +
    Arithmetic.linearPassProfile (2 ^ (s i : ℕ)) +
    (if (i : ℕ) < k then 0 else Arithmetic.linearPassProfile e) +
    Pi.single ArithmeticCostKind.eq 1

omit [Field F] [DecidableEq F] in
/-- An equality test costs one equality test. -/
private theorem arithmeticCost_eq (a b : F) :
    arithmeticCost (ArithmeticOp.eq a b) = Pi.single ArithmeticCostKind.eq 1 := by
  funext kind
  cases kind <;> simp [arithmeticCost, ArithmeticOp.costKind]

/-- The next value costs nothing below the last level, and one Horner evaluation of `q` at the
last level. -/
private theorem profileArithmetic_nextValueProgram_le (w : Fin (k + 1) → F → F)
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (nextValueProgram ω s w q z i)).2 ≤
      if (i : ℕ) < k then 0 else Arithmetic.linearPassProfile e := by
  intro kind
  by_cases h : (i : ℕ) < k
  · simp [nextValueProgram, h]
  · simp only [nextValueProgram, h, dite_false, ite_false, profileArithmetic_bind_certified,
      profileArithmetic_pure, add_zero]
    rw [Arithmetic.profileArithmetic_evalRawHorner]
    exact Arithmetic.linearPassProfile_mono hq kind

/-- **The cost of a fold check.** For a final polynomial `q` of at most `e` coefficients, the fold
check at the level `i` costs at most `foldCheckBound s e i`. -/
theorem profileArithmetic_foldCheckProgram_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (z : Fin (2 ^ n)) (i : Fin (k + 1)) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (foldCheckProgram ω s hs w α q z i)).2 ≤ foldCheckBound s e i := by
  intro kind
  have hnext : (profileArithmetic (nextValueProgram ω s w q z i)).2 kind ≤
      (if (i : ℕ) < k then 0 else Arithmetic.linearPassProfile e) kind :=
    profileArithmetic_nextValueProgram_le ω s w q z i hq kind
  have hsize : (CPolynomial.CLagrange.interpolate Finset.univ
      (fun t : Fin (2 ^ (s i : ℕ)) => (Array.ofFn (fiberPoint ω s hs z i))[t.val]?.getD 0)
      (fun t => (Array.ofFn fun t => w i (fiberPoint ω s hs z i t))[t.val]?.getD 0)).val.size ≤
      2 ^ (s i : ℕ) := by
    simpa only [getD_ofFn] using size_interpolate_le (fiberPoint_injective ω s hs z i)
      (fun t => w i (fiberPoint ω s hs z i t))
  have hhorner : Arithmetic.linearPassProfile _ kind ≤
      Arithmetic.linearPassProfile (2 ^ (s i : ℕ)) kind :=
    Arithmetic.linearPassProfile_mono hsize kind
  have hinterp := Arithmetic.profileArithmetic_interpolateNodal_le
    (Array.ofFn (fiberPoint ω s hs z i)) (Array.ofFn fun t => w i (fiberPoint ω s hs z i t))
    (2 ^ (s i : ℕ)) kind
  simp only [foldCheckProgram, Tables.direct, profileArithmetic_bind_certified,
    profileArithmetic_eq, profileArithmetic_pure, arithmeticCost_eq, Pi.add_apply, add_zero,
    foldCheckBound]
  rw [Arithmetic.profileArithmetic_evalRawHorner]
  simp only [add_assoc]
  exact add_le_add hinterp (add_le_add hhorner (add_le_add_left hnext _))

/-! ### The scan -/

/-- **The check of one position** as a program: the fold checks at the levels `0, …, k`, in order,
stopping at the first that fails. It returns the predicate of `selectedPositions`. -/
def positionCheckProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (z : Fin (2 ^ n)) (T : Tables ω s w := .direct ω s w) :
    OracleComp (ArithmeticSpec F)
      {b : Bool // b = (List.finRange (k + 1)).all fun i => foldConsistent ω s hs w α q z i} :=
  allProgram _ (fun i => foldCheckProgram ω s hs w α q z i T) (List.finRange (k + 1))

/-- The scan tests one representative of each first fold fiber, stopping early if
enough pass. It recovers the original positions in index order from those offsets. -/
def scanProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (T : Tables ω s w := .direct ω s w) :
    OracleComp (ArithmeticSpec F)
      {zs : List (Fin (2 ^ n)) // zs = selectedPositions ω s hs d w α q} := do
  let m := 2 ^ (∑ j, (s j : ℕ)) * d.val
  let offsets ← takeFilterFromProgram _
    (fun u => positionCheckProgram ω s hs w α q (representative s 0 u) T)
    m 0 (2 ^ (n - foldingPrefix s (Fin.succ 0)))
  pure ⟨liftPositions s hs m offsets.val, by
    rw [offsets.property]
    exact liftPositions_eq ω s hs d w α q⟩

/-- The scan returns `selectedPositions ω s hs d w α q`. -/
theorem profileArithmetic_scanProgram_fst (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    (profileArithmetic (scanProgram ω s hs d w α q)).1.val = selectedPositions ω s hs d w α q :=
  profileArithmetic_certified_val _

/-- On the same words, challenges and polynomial, every arithmetic coordinate is bounded
by the charge of checking the positions individually up to the same cap. -/
theorem profileArithmetic_scanProgram_le_individual (w : Fin (k + 1) → F → F)
    (α : Fin (k + 1) → F) (q : CPolynomial F) :
    (profileArithmetic (scanProgram ω s hs d w α q)).2 ≤
      (profileArithmetic (takeFilterFromProgram _ (fun z => positionCheckProgram ω s hs w α q z)
        (2 ^ (∑ j, (s j : ℕ)) * d.val) 0 (2 ^ n))).2 := by
  have hw : 2 ^ (n - foldingPrefix s (Fin.succ 0)) ≤ 2 ^ n :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  simp only [scanProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
  exact profileArithmetic_takeFilterFromProgram_mono hw _
    (fun z => positionCheckProgram ω s hs w α q z) _ _ hw


variable (n) in
/-- Charge all levels at one position per first fold fiber. The final polynomial has
at most `e` coefficients. -/
def scanBound (e : ℕ) : ArithmeticCost :=
  2 ^ (n - (s 0 : ℕ)) • ∑ i, foldCheckBound s e i

/-- The scan tests at most `2 ^ (n - s 0)` representatives. The remaining positions
need only index arithmetic and list operations, outside the arithmetic profile. -/
theorem profileArithmetic_scanProgram_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (scanProgram ω s hs d w α q)).2 ≤ scanBound n s e := by
  have size : foldingPrefix s (Fin.succ 0) = (s 0 : ℕ) := by
    rw [foldingPrefix_succ, Fin.castSucc_zero, foldingPrefix_zero, zero_add]
  simp only [scanProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero,
    scanBound, ← size]
  refine profileArithmetic_takeFilterFromProgram_le _ _ _ (fun u => ?_) _ _ _
  rw [Fin.sum_univ_def]
  exact profileArithmetic_allProgram_le _ _ _
    (fun i => profileArithmetic_foldCheckProgram_le ω s hs w α q (representative s 0 u) i hq) _

/-! ### The extractor -/

/-- **The FRI extractor as a program.** It runs the scan (`scanProgram`) and interpolates the
input word `w 0` at the points `ω z` of the kept positions with `interpolateNodal`, as
`extractPolynomial` does. It returns `extractPolynomial ω s hs d w α q`. -/
def extractProgram (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (T : Tables ω s w := .direct ω s w) :
    OracleComp (ArithmeticSpec F) {p : CPolynomial F // p = extractPolynomial ω s hs d w α q} := do
  let zs ← scanProgram ω s hs d w α q T
  let p ← Arithmetic.interpolateNodal (zs.val.map fun z => T.point 0 z).toArray
    (zs.val.map fun z => T.onPath z 0).toArray zs.val.length
  pure ⟨p.val, by
    rw [p.property, zs.property]
    simp only [T.point_eq, T.onPath_zero, CosetFftDomainClass.subdomain_0_apply]
    exact (profileArithmetic_certified_val _).symm⟩

/-- Replacing direct evaluation with any certified tables leaves the entire arithmetic
program unchanged. This preserves the selected result and every instruction. -/
theorem extractProgram_tables (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (T : Tables ω s w) :
    extractProgram ω s hs d w α q T = extractProgram ω s hs d w α q := by
  rw [T.eq_direct]

/-- The extractor program returns `extractPolynomial ω s hs d w α q`. -/
theorem profileArithmetic_extractProgram_fst (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) :
    (profileArithmetic (extractProgram ω s hs d w α q)).1.val = extractPolynomial ω s hs d w α q :=
  profileArithmetic_certified_val _

variable (n) in
/-- **The budget of the extractor**, for a final polynomial of at most `e` coefficients: the scan
budget `scanBound n s e` plus the interpolation budget `nodalInterpolationProfileBoundUpTo D` on
at most `D = 2 ^ (∑ j, s j) * d` nodes. -/
def extractCostBound (e : ℕ) : ArithmeticCost :=
  scanBound n s e + Arithmetic.nodalInterpolationProfileBoundUpTo (2 ^ (∑ j, (s j : ℕ)) * d)

/-- **The cost of the extractor.** For a final polynomial `q` of at most `e` coefficients, the
extractor program costs at most `extractCostBound n s d e`, for each kind of instruction. -/
theorem profileArithmetic_extractProgram_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) {e : ℕ} (hq : q.val.size ≤ e) :
    (profileArithmetic (extractProgram ω s hs d w α q)).2 ≤ extractCostBound n s d e := by
  intro kind
  have hscan : (profileArithmetic (scanProgram ω s hs d w α q)).2 kind ≤ scanBound n s e kind :=
    profileArithmetic_scanProgram_le ω s hs d w α q hq kind
  have hlen := length_selectedPositions_le ω s hs d w α q
  have hinterp := Arithmetic.profileArithmetic_interpolateNodal_le
    ((selectedPositions ω s hs d w α q).map fun z => (Tables.direct ω s w).point 0 z).toArray
    ((selectedPositions ω s hs d w α q).map fun z => (Tables.direct ω s w).onPath z 0).toArray
    (selectedPositions ω s hs d w α q).length kind
  have hupTo : Arithmetic.nodalInterpolationProfileBound _ kind ≤
      Arithmetic.nodalInterpolationProfileBoundUpTo (2 ^ (∑ j, (s j : ℕ)) * d) kind :=
    Arithmetic.nodalInterpolationProfileBound_le_upTo hlen kind
  simp only [extractProgram, profileArithmetic_bind_certified, profileArithmetic_pure,
    Pi.add_apply, add_zero, extractCostBound]
  exact add_le_add hscan (hinterp.trans hupTo)

/-- **The cost of the extractor at a final polynomial of degree less than `d`.** Such a polynomial
passes the degree check of the final fold, and the extractor program costs at most
`extractCostBound n s d d`. -/
theorem profileArithmetic_extractProgram_le_of_natDegree_lt (w : Fin (k + 1) → F → F)
    (α : Fin (k + 1) → F) (q : CPolynomial F) (hq : q.natDegree < (d : ℕ)) :
    (profileArithmetic (extractProgram ω s hs d w α q)).2 ≤ extractCostBound n s d d :=
  profileArithmetic_extractProgram_le ω s hs d w α q (CPolynomial.size_le_of_natDegree_lt q hq)

/-! ### The closed form -/

/-- Below its last level, a sum over `Fin (k + 1)` that is `0` except at the last level is its
value there. -/
private theorem sum_last_level (k a : ℕ) :
    (∑ i : Fin (k + 1), if (i : ℕ) < k then 0 else a) = a := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- **The closed form of the extractor's field operations.** Let `M` be a common upper bound on
the fiber sizes `2 ^ s j`, for example `M = 2 ^ (max_j s j)`, and let the final polynomial have at
most `e` coefficients. Then the budget `extractCostBound n s d e` allows at most
`2 ^ (n - s 0) * ((k + 1) * (8 * M ^ 2 + M + 1) + e) + 8 * D ^ 2` additions, and as many
subtractions, multiplications, inversions and equality tests, where `D = 2 ^ (∑ j, s j) * d`.

The bound charges every representative all `k + 1` fold checks and the evaluation of
the final polynomial, while the scan stops at a position's first failing check and after `D` kept
positions. It charges every level the common bound `M`. Each fold check is charged `8 * M ^ 2` for
the interpolation, `M` for the evaluation of the interpolant and one equality test. The term
`8 * D ^ 2` budgets the final interpolation through the cap `D` on the number of kept positions.
The factor `8` is the one of `nodalInterpolationProfileBound_le_eight_mul_sq`, which covers the
additions of the nodal method and the Lagrange-basis fallback below four nodes, and it is used for
all five coordinates. -/
theorem extractCostBound_le (e M : ℕ) (hM : ∀ j, 2 ^ (s j : ℕ) ≤ M) {kind : ArithmeticCostKind}
    (hkind : kind ∈ [.add, .sub, .mul, .inv, .eq]) :
    extractCostBound n s d e kind ≤
      2 ^ (n - (s 0 : ℕ)) * ((k + 1) * (8 * M ^ 2 + M + 1) + e) +
        8 * (2 ^ (∑ j, (s j : ℕ)) * d) ^ 2 := by
  have hcheck : ∀ i, foldCheckBound s e i kind ≤
      (8 * M ^ 2 + M + 1) + if (i : ℕ) < k then 0 else e := by
    intro i
    have hinterp := Arithmetic.nodalInterpolationProfileBound_le_eight_mul_sq
      (2 ^ (s i : ℕ)) hkind
    have hsq : 8 * (2 ^ (s i : ℕ)) ^ 2 ≤ 8 * M ^ 2 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (hM i) 2)
    have hMi := hM i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkind
    simp only [foldCheckBound, Pi.add_apply]
    split_ifs <;>
      rcases hkind with rfl | rfl | rfl | rfl | rfl <;>
      simp [Arithmetic.linearPassProfile] at hinterp ⊢ <;> omega
  have hsum : (∑ i, foldCheckBound s e i) kind ≤ (k + 1) * (8 * M ^ 2 + M + 1) + e := by
    rw [Finset.sum_apply]
    refine (Finset.sum_le_sum fun i _ => hcheck i).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_last_level, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hupTo := Arithmetic.nodalInterpolationProfileBoundUpTo_le_eight_mul_sq
    (2 ^ (∑ j, (s j : ℕ)) * d) hkind
  simp only [extractCostBound, scanBound, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hsum) hupTo

/-! ### The budgeted program -/

variable (F k) in
/-- **The extractor's inputs with a final polynomial of at most `e` coefficients**: the committed
words `w`, the fold challenges `α` and the final polynomial `q`, with `q.val.size ≤ e`. -/
abbrev ExtractorInput (e : ℕ) : Type :=
  {x : (Fin (k + 1) → F → F) × (Fin (k + 1) → F) × CPolynomial F // x.2.2.val.size ≤ e}

/-- **The FRI extractor as a budgeted program.** On the inputs `(w, α, q)` whose final polynomial
has at most `e` coefficients, the measured program of `extractProgram` realizes
`extractPolynomial ω s hs d w α q`, and every execution path costs at most
`extractCostBound n s d e`. -/
def extractBudgetedProgram (e : ℕ) :
    BudgetedProgram
      (fun x : ExtractorInput F k e => extractPolynomial ω s hs d x.val.1 x.val.2.1 x.val.2.2)
      ArithmeticCost :=
  arithmeticBudgetedProgram _ (fun x => extractProgram ω s hs d x.val.1 x.val.2.1 x.val.2.2)
    (extractCostBound n s d e)
    fun x => profileArithmetic_extractProgram_le ω s hs d x.val.1 x.val.2.1 x.val.2.2 x.property

/-- The budget of `extractBudgetedProgram` is `extractCostBound n s d e`. -/
@[simp]
theorem extractBudgetedProgram_budget (e : ℕ) :
    (extractBudgetedProgram ω s hs d e).budget = extractCostBound n s d e :=
  rfl

end Fri
