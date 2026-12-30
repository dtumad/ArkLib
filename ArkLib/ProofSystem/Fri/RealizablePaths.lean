/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.RealizablePaths
public import ArkLib.ProofSystem.Fri.UniformKnowledgeSoundness

/-!
# Realizing every path of the native FRI extractor

The FRI read requests are independent. A word can have arbitrary values on the
points of its own domain. The low coefficients can be prescribed independently of
the guard by setting the coefficient of degree `d` to zero or one.

The program copies each input cell at most once. Local arithmetic instructions
have certified results. Consequently every completed path arises from a statement
and transcript, when each transcript has a possible output witness. The transcripts
need not be accepted by the verifier.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri.Extraction

open Interactive Interaction Domain CompPoly OracleComp PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F] {n k l : ℕ} (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (hs : ∑ i, (s i : ℕ) ≤ n) (d : ℕ+)
  {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}

omit [DecidableEq F] in
/-- Prescribe the guard and all low coefficients independently. -/
theorem exists_polynomial (fits : Bool) (a : Fin d → F) :
    ∃ q : CPolynomial F, decide (q.val.size ≤ d.val) = fits ∧ ∀ i : Fin d, q.coeff i = a i := by
  classical
  let p := polynomial (Vector.ofFn a)
  have coeff (i : Fin d) : p.val.coeff i = a i := by
    change (CPolynomial.ofFn (Vector.ofFn a).get).coeff i = a i
    rw [CPolynomial.coeff_ofFn, dite_eq_left i.isLt]
    simp
  cases fits
  · let q := p.val + CPolynomial.monomial d.val 1
    have bad : ¬ q.val.size ≤ d.val := by
      intro h
      have hz := CPolynomial.coeff_eq_zero_of_size_le _ h
      unfold q at hz
      rw [CPolynomial.coeff_add,
        CPolynomial.coeff_eq_zero_of_size_le _ p.property,
        CPolynomial.coeff_monomial, ite_eq_left rfl, zero_add] at hz
      exact one_ne_zero hz
    refine ⟨q, decide_eq_false bad, fun i => ?_⟩
    unfold q
    rw [CPolynomial.coeff_add, CPolynomial.coeff_monomial, ite_eq_right i.isLt.ne,
      add_zero, coeff]
  · exact ⟨p.val, decide_eq_true p.property, coeff⟩

/-- Any assignment of responses to the read operations can be encoded as a statement
and transcript with an output witness. -/
theorem access_surjective (inh : ∀ tr, Nonempty (WitOut tr)) :
    Function.Surjective (access ω s d WitOut).answer := by
  intro f
  let α : Fin (k + 1) → F := fun i => f (.challenge i)
  let w : Fin (k + 1) → F → F := fun i =>
    lookup (ω.subdomain (foldingPrefix s i.castSucc)) fun j => f (.word i j)
  obtain ⟨q, size, coeff⟩ := exists_polynomial d (F := F) (f .guard) fun i => f (.coefficient i)
  obtain ⟨stmt, tr, eq⟩ := exists_extractionHistory n l s w α q
  refine ⟨⟨stmt, tr, Classical.choice (inh tr)⟩, ?_⟩
  change answer ω s d (extractionHistory s stmt tr) = f
  rw [eq]
  funext r
  cases r with
  | guard => exact size
  | coefficient i => exact coeff i
  | challenge i => rfl
  | word i j =>
    exact lookup_at (F := F) (CosetFftDomainClass.injective
      (ω.subdomain (foldingPrefix s i.castSucc))) (fun a => f (.word i a)) j

/-- Every completed path of the fixed extractor is reached by a concrete input. -/
theorem exists_input_program (inh : ∀ tr, Nonempty (WitOut tr))
    (p : Path (program ω s hs d)) :
    ∃ x, Path.ofHandler ((interface ω s hs d WitOut).answer x)
      (program ω s hs d) = p := by
  classical
  obtain ⟨stmt, tr, _⟩ := exists_extractionHistory n l s (fun _ _ => (0 : F)) (fun _ => 0) 0
  let : Nonempty (RunInput F n k l WitOut) :=
    ⟨⟨stmt, tr, Classical.choice (inh tr)⟩⟩
  refine (access ω s d WitOut).exists_input_postprocess (compute ω s hs d)
    (readInput ω s d (PointAt.direct ω)) (access_surjective ω s d inh) ?_ ?_ p
  · intro (r : Request n s d) _ path
    erw [charge_readInput_eq ω s d (fun i => if i = r then 1 else 0)]
    dsimp only
    split
    · erw [Finset.sum_ite_eq' Finset.univ r (fun _ => (1 : ℕ))]
      simp
    · split <;> decide
  · rintro (_ | v) op
    · exact inferInstanceAs (Subsingleton PUnit)
    · exact ⟨fun x y => (eq_arithmeticAnswer op x).trans (eq_arithmeticAnswer op y).symm⟩

/-- Exactly the budgets that bound the recorded charges on actual inputs bound every
completed path, including in the arithmetic coordinates. -/
theorem costAtMost_program_iff (inh : ∀ tr, Nonempty (WitOut tr)) (b : Cost) :
    (interface ω s hs d WitOut).CostAtMost (program ω s hs d) b ↔
      ∀ x, ((interface ω s hs d WitOut).runWithCost (program ω s hs d) x).2 ≤ b :=
  (interface ω s hs d WitOut).costAtMost_iff_forall_runWithCost
    (exists_input_program ω s hs d inh) b

end Fri.Extraction
