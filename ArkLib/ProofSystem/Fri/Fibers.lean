/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ProofSystem.Fri.Rounds

/-!
# Enumerating the fibers of a native FRI fold

The domain of a committed word is partitioned by the indices of the next domain.
Each index of the latter has one canonical representative in the initial domain.
All positions above that index give the same check at the fold and at all later folds.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Fri

open Domain
open CosetFftDomainClass (sqFoldMapGen pow_eq_subdomain_sqFoldMapGen)

variable {n k : ℕ} {F : Type} [Field F] (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (i : Fin (k + 1))

/-- Index in the domain immediately after fold `i`. -/
abbrev FoldIndex (n : ℕ) (s : Fin (k + 1) → ℕ+) (i : Fin (k + 1)) :=
  Fin (2 ^ (n - foldingPrefix s i.succ))

/-- Projection of an initial position to a folded index. -/
def foldIndex (z : Fin (2 ^ n)) : FoldIndex n s i :=
  sqFoldMapGen z

/-- First position above a folded index. -/
def representative (u : FoldIndex n s i) : Fin (2 ^ n) :=
  ⟨u.val, u.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))⟩

theorem foldIndex_representative (u : FoldIndex n s i) :
    foldIndex s i (representative s i u) = u :=
  Fin.ext (Nat.mod_eq_of_lt u.isLt)

variable {s i} {z z' : Fin (2 ^ n)}

theorem fiberAddress_eq_of_foldIndex_eq (h : foldIndex s i z = foldIndex s i z') :
    fiberAddress s hs z i = fiberAddress s hs z' i := by
  have dv : 2 ^ (n - foldingPrefix s i.castSucc - (s i : ℕ)) ∣
      2 ^ (n - foldingPrefix s i.castSucc) := pow_dvd_pow _ (Nat.sub_le _ _)
  have hm := congrArg Fin.val h
  simp only [foldIndex, sqFoldMapGen, foldingPrefix_succ, ← Nat.sub_sub] at hm
  funext t
  apply Fin.ext
  simp only [fiberAddress, fiberIndex_val, sqFoldMapGen, Nat.mod_mod_of_dvd _ dv, hm]

theorem foldIndex_eq_of_first_eq (h : foldIndex s 0 z = foldIndex s 0 z')
    (j : Fin (k + 1)) : foldIndex s j z = foldIndex s j z' := by
  induction j using Fin.induction with
  | zero => exact h
  | succ j ih =>
    have dv : 2 ^ (n - foldingPrefix s j.succ.succ) ∣
        2 ^ (n - foldingPrefix s j.castSucc.succ) := by
      refine pow_dvd_pow _ (Nat.sub_le_sub_left ?_ _)
      rw [foldingPrefix_succ s j.succ, Fin.succ_castSucc]
      exact Nat.le_add_right _ _
    apply Fin.ext
    have hm := congrArg Fin.val ih
    simp only [foldIndex, sqFoldMapGen] at hm ⊢
    rw [← Nat.mod_mod_of_dvd _ dv, hm, Nat.mod_mod_of_dvd _ dv]

variable (s i)

theorem foldPoint_eq_subdomain (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    foldPoint ω s z i = ω.subdomain (foldingPrefix s i.succ) (foldIndex s i z) :=
  (pow_eq_subdomain_sqFoldMapGen (ω := ω) z).symm

theorem foldPoint_representative (u : FoldIndex n s i) :
    foldPoint ω s (representative s i u) i = ω.subdomain (foldingPrefix s i.succ) u := by
  rw [foldPoint_eq_subdomain, foldIndex_representative]

/-- Every word cell belongs to exactly one fiber and occurs once in it. -/
def cellOfFiber (p : FoldIndex n s i × Fin (2 ^ (s i : ℕ))) :
    Fin (2 ^ (n - foldingPrefix s i.castSucc)) :=
  fiberAddress s hs (representative s i p.1) i p.2

theorem cellOfFiber_bijective : Function.Bijective (cellOfFiber s hs i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨u, t⟩ ⟨v, w⟩ e
    have proj (a : FoldIndex n s i) (b : Fin (2 ^ (s i : ℕ))) :
        (cellOfFiber s hs i (a, b)).val % 2 ^ (n - foldingPrefix s i.succ) = a.val := by
      have dv : 2 ^ (n - foldingPrefix s i.castSucc - (s i : ℕ)) ∣
          2 ^ (n - foldingPrefix s i.castSucc) := pow_dvd_pow _ (Nat.sub_le _ _)
      have ha : a.val < 2 ^ (n - foldingPrefix s i.castSucc - (s i : ℕ)) := by
        exact a.isLt.trans_eq (by rw [foldingPrefix_succ, ← Nat.sub_sub])
      simp only [cellOfFiber, fiberAddress, fiberIndex_val, sqFoldMapGen, representative,
        foldingPrefix_succ, ← Nat.sub_sub, Nat.add_mul_mod_self_right,
        Nat.mod_mod_of_dvd _ dv, Nat.mod_eq_of_lt ha]
    have he : u.val = v.val := by rw [← proj u t, ← proj v w, e]
    obtain rfl := Fin.ext he
    exact Prod.ext rfl (fiberIndex_injective (le_sub_foldingPrefix s hs i) _ e)
  · simp only [FoldIndex, Fintype.card_prod, Fintype.card_fin, foldingPrefix_succ, ← Nat.sub_sub]
    exact pow_sub_mul_pow _ (le_sub_foldingPrefix s hs i)

theorem fiberPoint_eq_of_foldIndex_eq (h : foldIndex s i z = foldIndex s i z') :
    fiberPoint ω s hs z i = fiberPoint ω s hs z' i := by
  funext t
  exact congrArg (ω.subdomain _) (congrFun (fiberAddress_eq_of_foldIndex_eq hs h) t)

variable [DecidableEq F]

/-- Positions with the same first fold index pass or fail each check together, even with
dishonest messages. -/
theorem foldConsistent_eq_of_first_eq (w : Fin (k + 1) → F → F)
    (α : Fin (k + 1) → F) (q : CompPoly.CPolynomial F)
    (h : foldIndex s 0 z = foldIndex s 0 z') :
    foldConsistent ω s hs w α q z = foldConsistent ω s hs w α q z' := by
  funext j
  have hj := foldIndex_eq_of_first_eq h j
  have he : foldPoint ω s z j = foldPoint ω s z' j := by
    rw [foldPoint_eq_subdomain, hj, ← foldPoint_eq_subdomain]
  unfold foldConsistent
  rw [he, fiberPoint_eq_of_foldIndex_eq ω s hs j hj]

end Fri
