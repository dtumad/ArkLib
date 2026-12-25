/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.UniformKnowledgeSoundness
public import ArkLib.ProofSystem.Fri.ExtractionHistory

/-!
# Reading the input of the FRI extractor

The extractor asks whether the final polynomial has at most `d` coefficients. If so,
it reads `d` coefficients with zero padding, the `k + 1` fold challenges and every cell of
each committed word on its own subdomain. `extractPolynomial_congr` shows why values away
from those subdomains never matter.

A read returns one field element or the degree-guard bit. The counts exclude handling
the requests, evaluating domain points, indexing the local tables and field work outside
the measured interpolation program.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly PFunctor FreeM
open Domain.CosetFftDomainClass (pow_eq_subdomain_sqFoldMapGen)

section

variable {F : Type} [Field F] [DecidableEq F]
variable {n k l : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

/-- The extractor depends on each word only at points of its own subdomain. -/
theorem extractPolynomial_congr (w v : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F)
    (h : ∀ i j, w i (ω.subdomain (foldingPrefix s i.castSucc) j) =
      v i (ω.subdomain (foldingPrefix s i.castSucc) j)) :
    extractPolynomial ω s hs d w α q = extractPolynomial ω s hs d v α q := by
  have fold (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
      foldConsistent ω s hs w α q z i = foldConsistent ω s hs v α q z i := by
    have fiber (t : Fin (2 ^ (s i : ℕ))) :
        w i (fiberPoint ω s hs z i t) = v i (fiberPoint ω s hs z i t) :=
      h i _
    have next (hi : (i : ℕ) < k) :
        w ⟨i + 1, by omega⟩ (foldPoint ω s z i) =
          v ⟨i + 1, by omega⟩ (foldPoint ω s z i) := by
      rw [foldPoint, ← pow_eq_subdomain_sqFoldMapGen]
      exact h _ _
    simp only [foldConsistent, fiber]
    split
    · rw [next (by assumption)]
    · rfl
  have first (z : Fin (2 ^ n)) : w 0 (ω z) = v 0 (ω z) := by
    have hzero : foldingPrefix s (Fin.castSucc 0) = 0 := foldingPrefix_zero s
    have hfirst := h 0
    rw [hzero] at hfirst
    simpa using hfirst z
  unfold extractPolynomial selectedPositions
  rw [funext (fun z => funext (fold z)), funext first]

end

namespace Extraction

variable {F : Type} [Zero F] [DecidableEq F]

/-- Read a point from a local copy of a word. The value outside the domain is zero. -/
def lookup {m : ℕ} (points : Fin m → F) (values : Vector F m) (x : F) : F :=
  match (List.finRange m).find? (fun i => decide (points i = x)) with
  | some i => values.get i
  | none => 0

theorem lookup_ofFn {m : ℕ} (points : Fin m → F) (w : F → F) (i : Fin m) :
    lookup points (Vector.ofFn fun j => w (points j)) (points i) = w (points i) := by
  unfold lookup
  split
  next j h =>
    have hj := List.find?_some h
    simp [of_decide_eq_true hj]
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
def answer (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (r : Request n s d) → r.Answer F
  | .guard => decide (x.1.2.val.size ≤ (d : ℕ))
  | .coefficient i => x.1.2.coeff i
  | .challenge i => x.1.1 i
  | .word i j => x.2 i (ω.subdomain (foldingPrefix s i.castSucc) j)

variable (WitOut : OracleTranscript (friProtocolSpec F n k l) → Type)

/-- The FRI extractor receives the statement and the transcript in the read handler only.
It ignores the output witness. -/
def access : Extractor.Access
    (Extractor.OracleInput (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) WitOut) Kind where
  ops := reads n s d F
  answer x := answer ω s d (extractionHistory s x.stmt x.tr)
  cost r := readCost r.kind
  zero_eq r h := by
    have he := congrFun h (.inl r.kind)
    simp [readCost] at he

/-! ## Reading the retained tables -/

/-- One word, copied into a table in the order of its own domain. -/
def readWord (i : Fin (k + 1)) : FreeM (reads n s d F) (F → F) :=
  lookup (ω.subdomain (foldingPrefix s i.castSucc)) <$>
    Vector.ofFnM fun j => FreeM.lift (P := reads n s d F) (.word i j)

/-- If the degree guard passes, read the coefficients, challenges and committed words.
The guard bounds the size of the local polynomial even for inconsistent answers. -/
def readInput : FreeM (reads n s d F) (Option (ExtractorInput F k d)) := do
  let fits : Bool ← FreeM.lift (P := reads n s d F) .guard
  if fits then
    let q ← Vector.ofFnM fun i => FreeM.lift (P := reads n s d F) (.coefficient i)
    let α ← Vector.ofFnM fun i => FreeM.lift (P := reads n s d F) (.challenge i)
    let w ← Vector.ofFnM (readWord ω s d)
    pure (some ⟨(w.get, α.get, (polynomial q).val), (polynomial q).property⟩)
  else
    pure none

/-- Interpolating on the copies gives the same result as the guarded extractor on the
complete history. A failed guard takes the same zero branch on both sides. -/
theorem extract_readInput (hs : ∑ j, (s j : ℕ) ≤ n)
    (x : Extractor.OracleInput (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) WitOut) :
    (((access ω s d WitOut).run (readInput ω s d) x).map
      fun y => extractPolynomial ω s hs d y.1.1 y.1.2.1 y.1.2.2).getD 0 =
      guardedExtract ω s hs d (extractionHistory s x.stmt x.tr) := by
  unfold readInput
  erw [Extractor.Access.run_bind, Extractor.Access.run_lift]
  have guard : ((access ω s d WitOut).answer x .guard : Bool) =
      decide ((extractionHistory s x.stmt x.tr).1.2.val.size ≤ (d : ℕ)) := rfl
  erw [guard]
  simp only [decide_eq_true_eq]
  unfold guardedExtract
  split
  next h =>
    erw [Extractor.Access.run_bind, Extractor.Access.run_ofFnM,
      Extractor.Access.run_bind, Extractor.Access.run_ofFnM, Extractor.Access.run_bind,
      Extractor.Access.run_ofFnM, Extractor.Access.run_pure, Option.map_some, Option.getD_some]
    let y := extractionHistory s x.stmt x.tr
    change extractPolynomial ω s hs d
      (Vector.ofFn (fun i => (access ω s d WitOut).run (readWord ω s d i) x)).get
      (Vector.ofFn y.1.1).get
      (polynomial (Vector.ofFn fun j : Fin d => y.1.2.coeff j)).val = _
    rw [polynomial_ofFn y.1.2 h,
      show (Vector.ofFn y.1.1).get = y.1.1 by funext i; simp]
    apply extractPolynomial_congr
    intro i j
    simp only [Vector.get_eq_getElem, Vector.getElem_ofFn]
    unfold readWord
    erw [Extractor.Access.run_map, Extractor.Access.run_ofFnM]
    exact lookup_ofFn _ (y.2 i) j
  next => rfl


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

theorem costAtMost_readWord (i : Fin (k + 1)) :
    (access ω s d WitOut).CostAtMost (readWord ω s d i)
      (2 ^ (n - foldingPrefix s i.castSucc) • readCost .word) := by
  let A := access ω s d WitOut
  have h := A.costAtMost_ofFnM (fun j => FreeM.lift (P := reads n s d F) (.word i j))
    (fun _ => readCost .word) (fun j => A.costAtMost_lift (.word i j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.map _

/-- The same read budget applies even if responses at different addresses disagree. -/
theorem costAtMost_readInput :
    (access ω s d WitOut).CostAtMost (readInput ω s d) (readBudget n s d) := by
  let A := access ω s d WitOut
  have hq := A.costAtMost_ofFnM (fun j => FreeM.lift (P := reads n s d F) (.coefficient j))
    (fun _ => readCost .coefficient) (fun j => A.costAtMost_lift (.coefficient j))
  have ha := A.costAtMost_ofFnM (fun j => FreeM.lift (P := reads n s d F) (.challenge j))
    (fun _ => readCost .challenge) (fun j => A.costAtMost_lift (.challenge j))
  have hw := A.costAtMost_ofFnM (readWord ω s d)
    (fun i => 2 ^ (n - foldingPrefix s i.castSucc) • readCost .word)
    (costAtMost_readWord ω s d WitOut)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hq ha
  rw [← Finset.sum_smul] at hw
  unfold readInput readBudget
  refine (A.costAtMost_lift .guard).bind ?_
  intro fits
  split
  · refine hq.bind fun q => ha.bind fun α => ?_
    rw [LawfulMonad.bind_pure_comp]
    exact hw.map _
  · exact (A.costAtMost_pure _).mono zero_le

end Extraction
end Fri
