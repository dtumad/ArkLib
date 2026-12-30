/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import ArkLib.ProofSystem.Fri.UniformKnowledgeSoundness

/-!
# What zero budget means for FRI

The statement-indexed contract admits a program with no instructions that returns the very
same FRI extractor result. In the uniform contract even one fold rules this out. On the
constant word `1` and final polynomial `1`, every correct program in FRI's read model must
pay for both a word read and a guard read. Changing the word to `0` changes the result.
Changing just the polynomial to `1 + X^d` also changes the result, even though the two
polynomials agree at every coefficient the program can read.

Parts of this file were produced with Codex.
-/

namespace Fri.UniformTest

open Interactive Interaction Domain CompPoly OracleComp PFunctor FreeM
open scoped ENNReal

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

private theorem guarded_zero (α : Fin (k + 1) → F) :
    guardedExtract ω s hs d ((α, 1), fun _ _ => 0) = 0 := by
  unfold guardedExtract
  split
  · apply CPolynomial.toPoly_injective
    rw [extractPolynomial_eq_interpolate, CPolynomial.CLagrange.cinterpolate_eq_interpolate,
      CPolynomial.toPoly_zero]
    exact map_zero _
  · rfl

private theorem guarded_one (α : Fin (k + 1) → F) :
    guardedExtract ω s hs d ((α, 1), fun _ _ => 1) = 1 := by
  have check (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
      foldConsistent ω s hs (fun _ _ => 1) α 1 z i = true := by
    rw [foldConsistent, RoundConsistency.roundConsistencyCheck_eq_true_iff]
    have hne : (Finset.univ : Finset (Fin (2 ^ (s i : ℕ)))).Nonempty :=
      ⟨⟨0, Nat.two_pow_pos _⟩, Finset.mem_univ _⟩
    have h := Lagrange.interpolate_one (fiberPoint_injective ω s hs z i).injOn hne
    simp only [Pi.one_def] at h
    rw [h, Polynomial.eval_one]
    simp [CPolynomial.eval_toPoly]
  have hsize : (1 : CPolynomial F).val.size ≤ (d : ℕ) :=
    CPolynomial.size_le_of_natDegree_lt _ (by rw [CPolynomial.natDegree_one]; exact d.pos)
  rw [guardedExtract, ite_eq_left hsize]
  apply CPolynomial.toPoly_injective
  rw [extractPolynomial_eq_interpolate, CPolynomial.CLagrange.cinterpolate_eq_interpolate,
    CPolynomial.toPoly_one]
  let zs := selectedPositions ω s hs d (fun _ _ => 1) α 1
  have hzs : zs = (List.finRange (2 ^ n)).take (2 ^ (∑ j, (s j : ℕ)) * d.val) := by
    unfold zs selectedPositions
    rw [takeFilterFin_eq, List.filter_eq_self.mpr]
    exact fun z _ => List.all_eq_true.mpr fun i _ => check z i
  have nd : zs.Nodup := by rw [hzs]; exact (List.nodup_finRange _).take
  have pos : 0 < zs.length := by
    rw [hzs, List.length_take, List.length_finRange]
    exact lt_min (mul_pos (Nat.two_pow_pos _) d.pos) (Nat.two_pow_pos _)
  exact Lagrange.interpolate_one
    (fun i _ j _ h => Fin.ext (nd.getElem_inj_iff.mp (CosetFftDomainClass.injective ω h)))
    ⟨⟨0, pos⟩, Finset.mem_univ _⟩

/-! ## The original contract -/

/-- Select a constant program from the statement and transcript. Retain the arithmetic
operation set and prices, but ask for no operation. -/
private def freeProgram (l : ℕ)
    {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} :
    Extractor.StraightLineProgram oracleRoles (friProtocolSpec F n k l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (CPolynomial F) WitOut ArithmeticCost :=
  fun stmt tr =>
    { View := Unit
      view := fun _ => ()
      Op := ArithmeticOp F
      spec := fun _ => ArithmeticSpec F
      program := fun _ => pure (some (guardedExtract ω s hs d (extractionHistory s stmt tr)))
      answer := fun _ op => arithmeticAnswer op
      cost := arithmeticCost }

-- Keep the named extractor, knowledge error and decoder fixed. The old contract holds at zero
-- cost because it puts the computation of the answer in the choice of program.
example [SampleableType F] (l : ℕ) (θ δ : ℝ)
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit) :
    (Choreo.oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨Choreo.uniformDraw (friProtocolSpec F n k l)⟩)
      {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ)
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
      (freeProgram ω s hs d l) (fun _ _ => 0) :=
  ⟨(fri_nonAdaptiveKnowledgeSoundnessWithResources_le ω s hs d l θ δ outputRelation D).1,
    fun stmt tr out => friStraightLineExtractor_run ω s hs d θ δ stmt tr out,
    fun _ _ _ _ => le_rfl⟩

/-! ## A fixed program -/

section
variable (s : Fin 1 → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (l : ℕ) (θ δ : ℝ)

private def input (a : F) (q : CPolynomial F) :
    Extractor.OracleInput (friProtocolSpec F n 0 l)
      ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ => Unit) :=
  ⟨(Fin.elim0, fun _ _ => a), ⟨(0 : F), ⟨q, ⟨fun _ => 0, ⟨⟩⟩⟩⟩, ()⟩

-- Realization applies on every input, even if the word and final polynomial are inconsistent.
private theorem run_input {J : Type}
    (A : Extractor.Access
      (Extractor.OracleInput (friProtocolSpec F n 0 l)
        ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ => Unit)) J)
    (code : FreeM A.ops (Option (CPolynomial F)))
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy A code)
    (a : F) (q : CPolynomial F) :
    A.run code (input (n := n) l a q) =
      some (guardedExtract ω s hs d ((Fin.snoc Fin.elim0 0, q), fun _ _ => a)) := by
  let x := input (n := n) l a q
  have eq := h x.stmt x.tr ()
  rw [friStraightLineExtractor_run, OracleComp.pure_inj] at eq
  exact eq.symm

-- Every run of every fixed implementation pays a positive charge in some coordinate.
example {J : Type}
    (A : Extractor.Access
      (Extractor.OracleInput (friProtocolSpec F n 0 l)
        ((Fin 0 → F) × (historySlot F 0).bundle.Data) (fun _ => Unit)) J)
    (code : FreeM A.ops (Option (CPolynomial F)))
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy A code) :
    ∀ x, (A.runWithCost code x).2 ≠ 0 := by
  intro x hzero
  have hz := run_input ω d s hs l θ δ A code h 0 1
  have ho := run_input ω d s hs l θ δ A code h 1 1
  rw [guarded_zero] at hz
  rw [guarded_one] at ho
  have same := fun y => A.run_eq_of_zero_cost x y hzero
  exact zero_ne_one (Option.some.inj (((same _).trans hz).symm.trans ((same _).trans ho)))

private theorem oversized :
    ¬ (1 + CPolynomial.monomial d.val (1 : F)).val.size ≤ d.val := by
  intro h
  have hz := CPolynomial.coeff_eq_zero_of_size_le _ h
  rw [CPolynomial.coeff_add, CPolynomial.coeff_one, CPolynomial.coeff_monomial,
    ite_eq_right d.pos.ne', ite_eq_left rfl, zero_add] at hz
  exact one_ne_zero hz

-- Both reads occur on the very same run, regardless of the cost of the other operations.
example
    (code : FreeM (Extraction.interface ω s hs d (l := l) (fun _ => Unit)).ops
      (Option (CPolynomial F)))
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (Extraction.interface ω s hs d (fun _ => Unit)) code) :
    let A := Extraction.interface ω s hs d (l := l) (fun _ => Unit)
    let x := input (F := F) (n := n) l 1 1
    let C := Path.charge A.cost code (Path.ofHandler (A.answer x) code)
    0 < C (.inl .word) ∧ 0 < C (.inl .guard) := by
  intro A x C
  have diff (a : F) (q : CPolynomial F)
      (hz : guardedExtract ω s hs d ((Fin.snoc Fin.elim0 0, q), fun _ _ => a) = 0)
      (agree : ∀ op, A.cost op ≤ C → A.answer x op = A.answer (input (n := n) l a q) op) :
      False := by
    have eq := A.run_eq_of_agree_of_charge_le (code := code) (budget := C) x
      (input (n := n) l a q) le_rfl agree
    have ho := run_input ω d s hs l θ δ A code h 1 1
    have ha := run_input ω d s hs l θ δ A code h a q
    rw [guarded_one] at ho
    rw [hz] at ha
    exact one_ne_zero (Option.some.inj (ho.symm.trans (eq.trans ha)))
  constructor
  · refine Nat.pos_of_ne_zero fun hw => diff 0 1 (guarded_zero ω s hs d _) ?_
    intro op price
    cases op with
    | inr p => rfl
    | inl r =>
      cases r with
      | word i j =>
        have hm := price (.inl .word)
        rw [hw] at hm
        exact False.elim (Nat.not_succ_le_zero 0 hm)
      | _ => rfl
  · refine Nat.pos_of_ne_zero fun hg => diff 1 (1 + CPolynomial.monomial d.val 1) ?_ ?_
    · exact ite_eq_right (oversized (F := F) d)
    intro op price
    cases op with
    | inr p => rfl
    | inl r =>
      cases r with
      | guard =>
        have hm := price (.inl .guard)
        rw [hg] at hm
        exact False.elim (Nat.not_succ_le_zero 0 hm)
      | coefficient i =>
        change (1 : CPolynomial F).coeff i = (1 + CPolynomial.monomial d.val (1 : F)).coeff i
        rw [CPolynomial.coeff_add, CPolynomial.coeff_monomial, ite_eq_right i.isLt.ne, add_zero]
      | _ => rfl

end
end Fri.UniformTest
