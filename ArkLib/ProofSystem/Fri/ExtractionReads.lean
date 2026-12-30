/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.UniformKnowledgeSoundness
public import ArkLib.ProofSystem.Fri.ExtractionHistory
public import ArkLib.ProofSystem.Fri.PointTable
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reading the input of the FRI extractor

The extractor asks whether the final polynomial has at most `d` coefficients. If so,
it reads `d` coefficients with zero padding, the `k + 1` fold challenges and every cell of
each committed word on its own subdomain. `extractProfile_congr` shows that values away
from those subdomains affect neither the result nor its arithmetic charges.

A read returns one field element or the degree-guard bit. The counts exclude handling
the requests, indexing the local tables, trimming zero coefficients when reconstructing the
final polynomial and field work outside the measured arithmetic program. The public point
table has a separate setup charge in `PointTable.lean`.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly PFunctor FreeM
open Domain.CosetFftDomainClass (pow_eq_subdomain_sqFoldMapGen)

section

variable {F : Type} [Field F] [DecidableEq F]
-- Certified answers determine when both scans stop. Only the costs of the visited checks matter.
private theorem profileArithmetic_allProgram_congr {A : Type} {p q : A → Bool}
    {f : (a : A) → OracleComp (ArithmeticSpec F) {b : Bool // b = p a}}
    {g : (a : A) → OracleComp (ArithmeticSpec F) {b : Bool // b = q a}}
    {l : List A} (same : p = q)
    (cost : ∀ a, (profileArithmetic (f a)).2 = (profileArithmetic (g a)).2) :
    (profileArithmetic (allProgram p f l)).2 = (profileArithmetic (allProgram q g l)).2 := by
  subst q
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a = true <;> simp [allProgram, ha, cost, ih]

private theorem profileArithmetic_takeFilterFromProgram_congr {N : ℕ} {p q : Fin N → Bool}
    {f : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = p z}}
    {g : (z : Fin N) → OracleComp (ArithmeticSpec F) {b : Bool // b = q z}}
    {m i r : ℕ} (same : p = q)
    (cost : ∀ z, (profileArithmetic (f z)).2 = (profileArithmetic (g z)).2) :
    (profileArithmetic (takeFilterFromProgram p f m i r)).2 =
      (profileArithmetic (takeFilterFromProgram q g m i r)).2 := by
  subst q
  induction r generalizing m i with
  | zero => cases m <;> simp [takeFilterFromProgram]
  | succ r ih =>
    cases m with
    | zero => simp [takeFilterFromProgram]
    | succ m =>
      by_cases hi : i < N
      · by_cases hp : p ⟨i, hi⟩ = true <;> simp [takeFilterFromProgram, hi, hp, cost, ih]
      · simp [takeFilterFromProgram, hi]

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

/-- Agreement on each word's subdomain preserves the extracted polynomial and the exact
arithmetic counts, including the cost of the checks before the scan stops. -/
theorem extractProfile_congr (w v : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F)
    (h : ∀ i j, w i (ω.subdomain (foldingPrefix s i.castSucc) j) =
      v i (ω.subdomain (foldingPrefix s i.castSucc) j)) :
    extractPolynomial ω s hs d w α q = extractPolynomial ω s hs d v α q ∧
      (profileArithmetic (extractProgram ω s hs d w α q)).2 =
        (profileArithmetic (extractProgram ω s hs d v α q)).2 := by
  have check (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
      foldConsistent ω s hs w α q z i = foldConsistent ω s hs v α q z i ∧
        (profileArithmetic (foldCheckProgram ω s hs w α q z i)).2 =
          (profileArithmetic (foldCheckProgram ω s hs v α q z i)).2 := by
    have fiber (t : Fin (2 ^ (s i : ℕ))) :
        w i (fiberPoint ω s hs z i t) = v i (fiberPoint ω s hs z i t) :=
      h i _
    have next (hi : (i : ℕ) < k) :
        w ⟨i + 1, by omega⟩ (foldPoint ω s z i) =
          v ⟨i + 1, by omega⟩ (foldPoint ω s z i) := by
      rw [foldPoint, ← pow_eq_subdomain_sqFoldMapGen]
      exact h _ _
    constructor
    · simp only [foldConsistent, fiber]
      split
      · rw [next (by assumption)]
      · rfl
    · have nextCost : (profileArithmetic (nextValueProgram ω s w q z i)).2 =
          (profileArithmetic (nextValueProgram ω s v q z i)).2 := by
        by_cases hi : (i : ℕ) < k <;> simp [nextValueProgram, hi, Tables.direct]
      simp only [foldCheckProgram, profileArithmetic_bind_certified, profileArithmetic_eq,
        profileArithmetic_pure, add_zero]
      have cells (t : Fin (2 ^ (s i : ℕ))) :
          (Tables.direct ω s w).cell i (fiberAddress s hs z i t) =
            (Tables.direct ω s v).cell i (fiberAddress s hs z i t) := fiber t
      rw [nextCost, funext cells]
      rfl
  have fold : foldConsistent ω s hs w α q = foldConsistent ω s hs v α q :=
    funext fun z => funext fun i => (check z i).1
  have selected : selectedPositions ω s hs d w α q = selectedPositions ω s hs d v α q := by
    unfold selectedPositions
    rw [fold]
  have scan : (profileArithmetic (scanProgram ω s hs d w α q)).2 =
      (profileArithmetic (scanProgram ω s hs d v α q)).2 := by
    unfold scanProgram
    apply profileArithmetic_takeFilterFromProgram_congr
    · rw [fold]
    · intro z
      unfold positionCheckProgram
      exact profileArithmetic_allProgram_congr (congrFun fold z) (fun i => (check z i).2)
  have first (z : Fin (2 ^ n)) : w 0 (ω z) = v 0 (ω z) := by
    have hzero : foldingPrefix s (Fin.castSucc 0) = 0 := foldingPrefix_zero s
    have hfirst := h 0
    rw [hzero] at hfirst
    simpa using hfirst z
  constructor
  · unfold extractPolynomial
    rw [selected, funext first]
  · simp only [extractProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
    have same (z : Fin (2 ^ n)) :
        (Tables.direct ω s w).onPath z 0 = (Tables.direct ω s v).onPath z 0 := by
      rw [Tables.onPath_zero, Tables.onPath_zero, first]
    rw [scan, selected, funext same]
    rfl

end

namespace Extraction

variable {F : Type} [Zero F] [DecidableEq F]

/-- Extend an indexed table by zero to specify its values as a field function.
The arithmetic program reads by index and never searches for the point. -/
def lookup {m : ℕ} (points values : Fin m → F) (x : F) : F :=
  match (List.finRange m).find? (fun i => decide (points i = x)) with
  | some i => values i
  | none => 0

theorem lookup_at {m : ℕ} {points : Fin m → F} (hinj : Function.Injective points)
    (values : Fin m → F) (i : Fin m) : lookup points values (points i) = values i := by
  unfold lookup
  split
  next j h =>
    have ok := List.find?_some h
    exact congrArg values (hinj (of_decide_eq_true ok))
  next h => exact False.elim ((List.find?_eq_none.mp h) i (by simp) (by simp))

section
variable {F : Type} [Field F] [DecidableEq F]

/-- Reconstruct a polynomial from a fixed number of coefficients. -/
def polynomial {m : ℕ} (a : Vector F m) : {q : CPolynomial F // q.val.size ≤ m} :=
  ⟨CPolynomial.ofFn a.get, by
    rw [← CPolynomial.mem_degreeLT_iff_size_le, CPolynomial.degreeLT_toPoly,
      Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    rw [CPolynomial.toPoly_coeff, CPolynomial.coeff_ofFn, dite_eq_right (by omega)]⟩

theorem polynomial_ofFn {m : ℕ} (q : CPolynomial F) (h : q.val.size ≤ m) :
    (polynomial (Vector.ofFn fun i : Fin m => q.coeff i)).val = q := by
  unfold polynomial
  refine CPolynomial.eq_iff_coeff.mpr fun i => ?_
  rw [CPolynomial.coeff_ofFn]
  split
  · simp
  · exact (CPolynomial.coeff_eq_zero_of_size_le q (by omega)).symm

end

/-! ## Operations and their prices -/

/-- Separate the guard, coefficient, challenge and word reads from the arithmetic profile. -/
inductive ReadKind
  | guard
  | coefficient
  | challenge
  | word
  deriving DecidableEq, Repr

instance : Fintype ReadKind where
  elems := {.guard, .coefficient, .challenge, .word}
  complete kind := by cases kind <;> simp

/-- The data reads and the operations inside the arithmetic extractor. -/
abbrev Kind := ReadKind ⊕ ArithmeticCostKind

/-- The prices or budgets of all operations. -/
abbrev Cost := Kind → ℕ

/-- Charge one read and no arithmetic. -/
def readCost (kind : ReadKind) : Cost :=
  Sum.elim (fun j => if j = kind then 1 else 0) 0

/-- Read requests depend on the public parameters. A word can only be read at points of its
own subdomain, and a coefficient can only be read below the cutoff. -/
inductive Request (n : ℕ) {k : ℕ} (s : Fin (k + 1) → ℕ+) (d : ℕ+)
  | guard
  | coefficient (i : Fin d)
  | challenge (i : Fin (k + 1))
  | word (i : Fin (k + 1)) (j : Fin (2 ^ (n - foldingPrefix s i.castSucc)))

variable {n k l : ℕ} {s : Fin (k + 1) → ℕ+} {d : ℕ+}

/-- The read charged by a request. -/
def Request.kind : Request n s d → ReadKind
  | .guard => .guard
  | .coefficient _ => .coefficient
  | .challenge _ => .challenge
  | .word _ _ => .word

variable {F : Type} [Field F] [DecidableEq F]

/-- Each request returns one field element except for the Boolean guard. -/
def Request.Answer (F : Type) : Request n s d → Type
  | .guard => Bool
  | .coefficient _ => F
  | .challenge _ => F
  | .word _ _ => F

variable (n s d) in
/-- The operations used to retrieve retained data. -/
def reads (F : Type) : PFunctor.{0, 0} :=
  ⟨Request n s d, Request.Answer F⟩

variable (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (d : ℕ+)

/-- Answer one data request from the history. The final polynomial is zero-padded. -/
def answerAt (points : PointAt ω) (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (r : Request n s d) → r.Answer F
  | .guard => decide (x.1.2.val.size ≤ (d : ℕ))
  | .coefficient i => x.1.2.coeff i
  | .challenge i => x.1.1 i
  | .word i j => x.2 i (points (foldingPrefix s i.castSucc) j).val

/-- The mathematical read operation, using the subdomain map directly. -/
abbrev answer := answerAt ω s d (PointAt.direct ω)

variable (WitOut : OracleTranscript (friProtocolSpec F n k l) → Type)

/-- The statement, transcript and dependent output witness for one run. -/
abbrev RunInput (F : Type) [Field F] [DecidableEq F] (n k l : ℕ)
    (out : OracleTranscript (friProtocolSpec F n k l) → Type) :=
  Extractor.OracleInput (friProtocolSpec F n k l)
    ((Fin 0 → F) × (historySlot F 0).bundle.Data) out

/-- Serve each word from the supplied point table and an already decoded history. -/
def historyAccess (points : PointAt ω) : Extractor.Access
    (FinalStatement F k × (Fin (k + 1) → F → F)) Kind where
  ops := reads n s d F
  answer := answerAt ω s d points
  cost r := readCost r.kind
  zero_eq r h := by
    have he := congrFun h (.inl r.kind)
    simp [readCost] at he

/-- The FRI extractor receives the statement and the transcript in the read handler only.
It ignores the output witness. -/
def access : Extractor.Access (RunInput F n k l WitOut) Kind where
  ops := reads n s d F
  answer x := answer ω s d (extractionHistory s x.stmt x.tr)
  cost r := readCost r.kind
  zero_eq r h x y := (historyAccess ω s d (PointAt.direct ω)).zero_eq r h
    (extractionHistory s x.stmt x.tr) (extractionHistory s y.stmt y.tr)

/-! ## Reading the retained tables -/

/-- The specification of the retained words and direct indexing operations on their
local copies. The size proof refers to the local polynomial, even on inconsistent paths. -/
structure Retained (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (d : ℕ+) where
  /-- Words, challenges and size-bounded polynomial. -/
  data : ExtractorInput F k d
  /-- Each cell agrees with the corresponding word at its domain point. -/
  tables : Tables ω s data.val.1

/-- Read a single word in domain order. The uniform result type lets the outer
`Vector.ofFnM` copy words of different lengths. -/
def readWord (n : ℕ) (s : Fin (k + 1) → ℕ+) (d : ℕ+) (F : Type) [Zero F]
    (i : Fin (k + 1)) : FreeM (reads n s d F) (ℕ → F) :=
  (fun xs j => xs.toArray[j]?.getD 0) <$>
    Vector.ofFnM fun j => FreeM.lift (P := reads n s d F) (.word i j)

/-- Read the coefficients, challenges and words after a successful guard. -/
def readTables (points : PointAt ω) : FreeM (reads n s d F) (Retained ω s d) := do
  let q ← Vector.ofFnM fun i => FreeM.lift (P := reads n s d F) (.coefficient i)
  let α ← Vector.ofFnM fun i => FreeM.lift (P := reads n s d F) (.challenge i)
  let w ← Vector.ofFnM (readWord n s d F)
  let cell := fun (i : Fin (k + 1)) (j : Fin (2 ^ (n - foldingPrefix s i.castSucc))) =>
    w.get i j.val
  let word := fun (i : Fin (k + 1)) => lookup (ω.subdomain (foldingPrefix s i.castSucc)) (cell i)
  pure ⟨⟨(word, α.get, (polynomial q).val), (polynomial q).property⟩,
    ⟨fun r j => (points r j).val, cell, fun r j => (points r j).property, fun i j =>
      (lookup_at (CosetFftDomainClass.injective _) (cell i) j).symm⟩⟩

/-- The guard bounds the size of the local polynomial even for inconsistent answers. -/
def readInput (points : PointAt ω) : FreeM (reads n s d F) (Option (Retained ω s d)) := do
  let fits : Bool ← FreeM.lift (P := reads n s d F) .guard
  if fits then some <$> readTables ω s d points else pure none

/-- Interpolating on the copies gives the same result and the same arithmetic charges
as on the original words. A failed guard returns zero without running the arithmetic. -/
theorem extract_readInput (points : PointAt ω) (hs : ∑ j, (s j : ℕ) ≤ n)
    (x : RunInput F n k l WitOut) :
    let y := extractionHistory s x.stmt x.tr
    let u := (access ω s d WitOut).run (readInput ω s d points) x
    (u.map fun z => extractPolynomial ω s hs d z.data.val.1 z.data.val.2.1 z.data.val.2.2).getD 0 =
      guardedExtract ω s hs d y ∧
    (u.map fun z =>
      (profileArithmetic
        (extractProgram ω s hs d z.data.val.1 z.data.val.2.1 z.data.val.2.2)).2).getD 0 =
      if y.1.2.val.size ≤ d.val then (profileArithmetic (extractProgram ω s hs d y.2 y.1.1 y.1.2)).2
      else 0 := by
  intro y u
  unfold u
  unfold readInput
  erw [Extractor.Access.run_bind, Extractor.Access.run_lift]
  have guard : ((access ω s d WitOut).answer x .guard : Bool) =
      decide (y.1.2.val.size ≤ (d : ℕ)) := rfl
  erw [guard]
  simp only [decide_eq_true_eq, guardedExtract]
  by_cases h : y.1.2.val.size ≤ d.val
  · simp only [ite_eq_left h]
    erw [Extractor.Access.run_map, readTables, Extractor.Access.run_bind,
      Extractor.Access.run_ofFnM,
      Extractor.Access.run_bind, Extractor.Access.run_ofFnM, Extractor.Access.run_bind,
      Extractor.Access.run_ofFnM, Extractor.Access.run_pure]
    let cells := (Vector.ofFn fun i => (access ω s d WitOut).run (readWord n s d F i) x).get
    let w := fun (i : Fin (k + 1)) =>
      lookup (ω.subdomain (foldingPrefix s i.castSucc)) (fun j => cells i j.val)
    let q := (polynomial (Vector.ofFn fun j : Fin d => y.1.2.coeff j)).val
    change extractPolynomial ω s hs d w (Vector.ofFn y.1.1).get q = _ ∧
      (profileArithmetic (extractProgram ω s hs d w (Vector.ofFn y.1.1).get q)).2 = _
    unfold q
    rw [polynomial_ofFn y.1.2 h,
      show (Vector.ofFn y.1.1).get = y.1.1 by funext i; simp]
    apply extractProfile_congr
    intro i j
    unfold w
    rw [lookup_at (CosetFftDomainClass.injective _)]
    simp only [cells, Vector.get_eq_getElem, Vector.getElem_ofFn]
    unfold readWord
    erw [Extractor.Access.run_map, Extractor.Access.run_ofFnM]
    simp only [Vector.toArray_ofFn, Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    rfl
  · simp only [ite_eq_right h]
    exact ⟨rfl, rfl⟩

/-! ## Budgets shared by all inputs -/

variable (n) in
/-- One read for each point of each word's subdomain. -/
def wordReads : ℕ :=
  ∑ i : Fin (k + 1), 2 ^ (n - foldingPrefix s i.castSucc)

/-- The sum of all retained word sizes is less than twice the initial domain size. Each fold
consumes at least one bit of the exponent. -/
theorem wordReads_lt (hs : ∑ j, (s j : ℕ) ≤ n) : wordReads n s < 2 * 2 ^ n := by
  let height := fun i => 2 ^ (n - foldingPrefix s i)
  have step (i : Fin (k + 1)) : 2 * height i.succ ≤ height i.castSucc := by
    have h := (foldingPrefix_le s i.succ).trans hs
    have hp := (s i).property
    unfold height
    rw [mul_comm, ← pow_succ]
    apply Nat.pow_le_pow_right two_pos
    rw [foldingPrefix_succ] at h ⊢
    rw [← Nat.sub_sub]
    have bound : (s i : ℕ) ≤ n - foldingPrefix s i.castSucc := Nat.le_sub_of_add_le' h
    exact Nat.sub_lt (hp.trans_le bound) hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [← Finset.mul_sum] at hsum
  have shift := (Fin.sum_univ_castSucc height).symm.trans (Fin.sum_univ_succ height)
  have hfirst : height 0 = 2 ^ n := by simp [height]
  have hlast : 0 < height (Fin.last (k + 1)) := pow_pos two_pos _
  change (∑ i : Fin (k + 1), height i.castSucc) < 2 * 2 ^ n
  omega

variable (n) in
/-- Reading the statement and transcript costs one guard, `d` coefficients, `k + 1`
challenges and `wordReads n s` word cells when the guard passes. -/
def readBudget : Cost :=
  readCost .guard + ((d : ℕ) • readCost .coefficient +
    ((k + 1) • readCost .challenge + wordReads n s • readCost .word))

section
variable {P : PFunctor.{0, 0}} {α : Type} {c : P.A → Cost}

private theorem charge_lift (a : P.A) (p : Path (FreeM.lift (P := P) a)) :
    Path.charge c (FreeM.lift a) p = c a := by
  rcases p with ⟨_, _⟩
  exact add_zero _

/-- If every path through each entry has the same price, the price of reading the
whole vector is the sum of those prices, independently of the answers. -/
private theorem charge_ofFnM {n : ℕ} (f : Fin n → FreeM P α) (B : Fin n → Cost)
    (hf : ∀ i (p : Path (f i)), Path.charge c (f i) p = B i) :
    ∀ p : Path (Vector.ofFnM f), Path.charge c (Vector.ofFnM f) p = ∑ i, B i := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    simp [Path.charge_pure]
  | succ n ih =>
    rw [Vector.ofFnM_succ, Fin.sum_univ_castSucc]
    intro p
    erw [Path.charge_splitBind, ih _ _ (fun i => hf i.castSucc), Path.charge_splitBind,
      hf, Path.charge_pure, add_zero]

end

/-- A word costs exactly one field request per domain point, whatever the replies. -/
theorem charge_readWord (i : Fin (k + 1)) (p : Path (readWord n s d F i)) :
    Path.charge (access ω s d WitOut).cost (readWord n s d F i) p =
      2 ^ (n - foldingPrefix s i.castSucc) • readCost .word := by
  let A := access ω s d WitOut
  have h := charge_ofFnM (c := A.cost)
    (fun j => FreeM.lift (P := reads n s d F) (.word i j))
    (fun _ => readCost .word) (fun j => charge_lift (P := reads n s d F) (Request.word i j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  unfold readWord
  erw [Path.charge_pullMap]
  exact h _

/-- Every path pays for the guard. Its answer alone determines which other requests
the program makes, even if the replies do not describe any possible FRI transcript. -/
theorem charge_readInput (points : PointAt ω) :
    ∀ p : Path (readInput ω s d points),
      Path.charge (access ω s d WitOut).cost (readInput ω s d points) p =
      let fits : Bool := p.1
      if fits then readBudget n s d else readCost .guard := by
  let A := access ω s d WitOut
  have hq := charge_ofFnM (c := A.cost)
    (fun j => FreeM.lift (P := reads n s d F) (.coefficient j))
    (fun _ => readCost .coefficient)
    (fun j => charge_lift (P := reads n s d F) (Request.coefficient j))
  have ha := charge_ofFnM (c := A.cost)
    (fun j => FreeM.lift (P := reads n s d F) (.challenge j))
    (fun _ => readCost .challenge)
    (fun j => charge_lift (P := reads n s d F) (Request.challenge j))
  have hw := charge_ofFnM (c := A.cost)
    (readWord n s d F)
    (fun i => 2 ^ (n - foldingPrefix s i.castSucc) • readCost .word)
    (charge_readWord ω s d WitOut)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hq ha
  rw [← Finset.sum_smul] at hw
  have cost : ∀ p : Path (readTables ω s d points),
      readCost .guard + Path.charge A.cost (readTables ω s d points) p = readBudget n s d := by
    unfold readTables
    intro path
    erw [Path.charge_splitBind, hq, Path.charge_splitBind, ha, Path.charge_splitBind,
      hw, Path.charge_pure, add_zero]
    rfl
  rintro ⟨fits, p⟩
  cases fits
  · exact add_zero _
  · change readCost .guard + Path.charge A.cost (some <$> readTables ω s d points) p = _
    erw [Path.charge_pullMap]
    exact cost _

theorem costAtMost_readInput (points : PointAt ω) :
    (access ω s d WitOut).CostAtMost (readInput ω s d points) (readBudget n s d) := by
  intro p
  erw [charge_readInput ω s d WitOut points]
  dsimp only
  split
  · exact le_rfl
  · exact le_self_add

end Extraction
end Fri
