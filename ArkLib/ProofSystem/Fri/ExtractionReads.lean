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
    simp only [scanProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero]
    apply profileArithmetic_takeFilterFromProgram_congr
    · rw [fold]
    · intro z
      unfold positionCheckProgram
      exact profileArithmetic_allProgram_congr (congrFun fold (representative s 0 z))
        (fun i => (check (representative s 0 z) i).2)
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
def access : Extractor.Access (RunInput F n k l WitOut) Kind :=
  (historyAccess ω s d (PointAt.direct ω)).contramap fun x => extractionHistory s x.stmt x.tr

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
    (y : FinalStatement F k × (Fin (k + 1) → F → F)) :
    let u := (historyAccess ω s d (PointAt.direct ω)).run (readInput ω s d points) y
    (u.map fun z => extractPolynomial ω s hs d z.data.val.1 z.data.val.2.1 z.data.val.2.2).getD 0 =
      guardedExtract ω s hs d y ∧
    (u.map fun z =>
      (profileArithmetic
        (extractProgram ω s hs d z.data.val.1 z.data.val.2.1 z.data.val.2.2)).2).getD 0 =
      if y.1.2.val.size ≤ d.val then (profileArithmetic (extractProgram ω s hs d y.2 y.1.1 y.1.2)).2
      else 0 := by
  intro u
  unfold u
  unfold readInput
  erw [Extractor.Access.run_bind, Extractor.Access.run_lift]
  have guard : ((historyAccess ω s d (PointAt.direct ω)).answer y .guard : Bool) =
      decide (y.1.2.val.size ≤ (d : ℕ)) := rfl
  erw [guard]
  simp only [decide_eq_true_eq, guardedExtract]
  by_cases h : y.1.2.val.size ≤ d.val
  · simp only [ite_eq_left h]
    erw [Extractor.Access.run_map, readTables, Extractor.Access.run_bind,
      Extractor.Access.run_ofFnM,
      Extractor.Access.run_bind, Extractor.Access.run_ofFnM, Extractor.Access.run_bind,
      Extractor.Access.run_ofFnM, Extractor.Access.run_pure]
    let cells := (Vector.ofFn fun i =>
      (historyAccess ω s d (PointAt.direct ω)).run (readWord n s d F i) y).get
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

/-! ## Charging individual addresses -/

namespace Request

variable {n : ℕ} {s : Fin (k + 1) → ℕ+} {d : ℕ+}

/-- The requests are one guard, the low coefficients, the challenges and the disjoint
union of all word positions. -/
def equiv : (Unit ⊕ Fin d ⊕ Fin (k + 1) ⊕
    Σ i : Fin (k + 1), Fin (2 ^ (n - foldingPrefix s i.castSucc))) ≃ Request n s d where
  toFun
    | .inl _ => .guard
    | .inr (.inl i) => .coefficient i
    | .inr (.inr (.inl i)) => .challenge i
    | .inr (.inr (.inr ⟨i, j⟩)) => .word i j
  invFun
    | .guard => .inl ()
    | .coefficient i => .inr (.inl i)
    | .challenge i => .inr (.inr (.inl i))
    | .word i j => .inr (.inr (.inr ⟨i, j⟩))
  left_inv := by rintro (⟨⟩ | (_ | (_ | ⟨_, _⟩))) <;> rfl
  right_inv := by intro r; cases r <;> rfl

instance : Fintype (Request n s d) := Fintype.ofEquiv _ equiv

/-- Sum a price function over the four classes of read. -/
theorem sum_eq {C : Type*} [AddCommMonoid C] (c : Request n s d → C) :
    ∑ t, c t = c .guard + ((∑ i, c (.coefficient i)) +
      ((∑ i, c (.challenge i)) + ∑ i, ∑ j, c (.word i j))) := by
  rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

end Request

variable (n) in
/-- The read budget is the cost of one visit to each address. -/
theorem sum_readCost : ∑ t : Request n s d, readCost t.kind = readBudget n s d := by
  rw [Request.sum_eq]
  simp only [Request.kind, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_smul]
  rfl

section Prices

variable {C : Type*} [AddCommMonoid C] (c : Request n s d → C)

omit [DecidableEq F] in
private theorem charge_readWord (i : Fin (k + 1)) (p : Path (readWord n s d F i)) :
    Path.charge c (readWord n s d F i) p = ∑ j, c (.word i j) := by
  have h := Path.charge_ofFnM (P := reads n s d F) (c := c)
    (fun j => FreeM.lift (P := reads n s d F) (.word i j))
    (fun j => c (.word i j)) (fun j => Path.charge_lift (P := reads n s d F) (c := c) (.word i j))
  simp only [Fin.sum_ofFn] at h
  unfold readWord
  erw [Path.charge_pullMap]
  exact h _

/-- Under any additive prices the guard decides between its own cost and the cost
of visiting each address once. -/
theorem charge_readInput_eq (points : PointAt ω) :
    ∀ p : Path (readInput ω s d points), Path.charge c (readInput ω s d points) p =
      let fits : Bool := p.1
      if fits then ∑ r, c r else c .guard := by
  have hq := Path.charge_ofFnM (P := reads n s d F) (c := c)
    (fun j => FreeM.lift (P := reads n s d F) (.coefficient j))
    (fun j => c (.coefficient j))
    (fun j => Path.charge_lift (P := reads n s d F) (c := c) (.coefficient j))
  have ha := Path.charge_ofFnM (P := reads n s d F) (c := c)
    (fun j => FreeM.lift (P := reads n s d F) (.challenge j))
    (fun j => c (.challenge j))
    (fun j => Path.charge_lift (P := reads n s d F) (c := c) (.challenge j))
  have hw := Path.charge_ofFnM (P := reads n s d F) (c := c) (readWord n s d F)
    (fun i => ∑ j, c (.word i j))
    (charge_readWord s d c)
  simp only [Fin.sum_ofFn] at hq ha hw
  rintro ⟨fits, p⟩
  cases fits
  · exact add_zero _
  · change c .guard + Path.charge c (some <$> readTables ω s d points) p = ∑ r, c r
    unfold readTables
    erw [Path.charge_pullMap, Path.charge_splitBind, hq, Path.charge_splitBind, ha,
      Path.charge_splitBind, hw, Path.charge_pure, add_zero, Request.sum_eq]

end Prices

/-- Each path pays for its guard and, when the guard succeeds, the retained tables. -/
theorem charge_readInput (points : PointAt ω) :
    ∀ p : Path (readInput ω s d points),
      Path.charge (historyAccess ω s d points).cost (readInput ω s d points) p =
      let fits : Bool := p.1
      if fits then readBudget n s d else readCost .guard := by
  intro path
  rw [← sum_readCost]
  exact charge_readInput_eq ω s d (fun r => readCost r.kind) points path

theorem costAtMost_readInput (points : PointAt ω) :
    (historyAccess ω s d points).CostAtMost (readInput ω s d points) (readBudget n s d) := by
  intro p
  erw [charge_readInput ω s d points]
  dsimp only
  split
  · exact le_rfl
  · exact le_self_add

end Extraction
end Fri
