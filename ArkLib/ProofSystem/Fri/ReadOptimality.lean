/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Choreo.TranscriptSupport
public import ArkLib.ProofSystem.Fri.ReadSensitivity
import ArkLib.ProofSystem.Fri.Fibers
import ArkLib.ToMathlib.LinearAlgebra.LagrangePowerFiber
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import PolyFun.PFunctor.Free.Path.Parity

/-!
# Sharp read budgets for native FRI

Hold the terminal polynomial at one and vary all challenges and word cells independently
over a Boolean cube. An odd number of assignments give nonzero output. On one of them the
program must visit every varying read. Otherwise, flipping an unread bit pairs up all
assignments with nonzero output. At this input the program must also check the size guard
and every low coefficient. Changing just one such reply can force the result to zero.

Any implementation correct on all transcripts incurs this cost even on some accepting
transcript. Correctness on rejected transcripts matters in the proof. A different extractor
or a different read interface can change the budget.

`knowledgeSoundnessWithReadBudget_iff` separates the error of the named extractor from
the cost of its uniform implementation when only input operations carry a price.
Under uniform challenges and successful decoding, the expensive input can occur in the
actual extraction game (`exists_prEvent_readBudget_le`).

Parts of this file were produced with Codex.
-/

@[expose] public section

/-! ## Counting Boolean assignments on folding fibers

When the first challenge is zero, rotating the signs in a fiber preserves its check.
A rotation of order a power of two leaves only the two constant rows to count modulo two.
When the first challenge is a node, flipping a different sign on the same fiber pairs up
its rows. -/

namespace Fri.Extraction.Cube

variable {r : ℕ}

private theorem parity_fixed {α : Type} [Finite α] (f : α → α) (h : f^[2 ^ r] = id) :
    Odd (Nat.card α) ↔ Odd (Nat.card f.fixedPoints) := by
  classical
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.odd_iff, Nat.odd_iff]
  exact iff_of_eq (congrArg (· = 1) (Equiv.Perm.card_fixedPoints_modEq h))

/-- A free coordinate pairs the satisfying assignments. -/
private theorem even_of_free {I : Type} [Finite I] {p : (I → Bool) → Prop} (i : I)
    (free : ∀ x y, (∀ j, j ≠ i → y j = x j) → p x → p y) :
    Even (Nat.card (Subtype p)) := by
  classical
  let f : Subtype p → Subtype p := fun x =>
    ⟨Function.update x.val i (!x.val i),
      free _ _ (fun j h => Function.update_of_ne h _ _) x.property⟩
  have twice : f^[2 ^ 1] = id := by
    funext x
    apply Subtype.ext
    simp [f, Function.iterate_succ_apply]
  rw [← Nat.not_odd_iff_even, parity_fixed f twice]
  have : IsEmpty f.fixedPoints := ⟨by
    rintro ⟨x, hx⟩
    have h := congrArg (fun y : Subtype p => y.val i) (show f x = x from hx)
    simp [f] at h⟩
  simp

open scoped Fin.NatCast in
/-- The parity of a rotation-invariant predicate on a dyadic row depends only on its two
constant rows. When the all-true row satisfies it, the other row determines the parity. -/
private theorem odd_of_rotate {p : (Fin (2 ^ r) → Bool) → Prop}
    (rotate : ∀ x, p x → p (fun j => x (j + 1))) (yes : p (fun _ => true)) :
    Odd (Nat.card (Subtype p)) ↔ ¬p (fun _ => false) := by
  classical
  let f : Subtype p → Subtype p := fun x => ⟨fun j => x.val (j + 1), rotate _ x.property⟩
  have iter (x : Subtype p) (k : ℕ) (j : Fin (2 ^ r)) : (f^[k] x).val j = x.val (j + k) := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (f^[k] x).val (j + 1) = _
      rw [ih, Nat.cast_succ, add_assoc, add_comm 1]
  have period : f^[2 ^ r] = id := by
    funext x
    apply Subtype.ext
    funext j
    rw [iter, Fin.natCast_self, add_zero]
    rfl
  have const (x : f.fixedPoints) : (fun _ => x.val.val 0) = x.val.val := by
    funext j
    have h := iter x.val j.val 0
    rw [Function.iterate_fixed (show f x.val = x.val from x.property) j.val, zero_add,
      Fin.cast_val_eq_self] at h
    exact h
  let e : f.fixedPoints ≃ {b : Bool // p fun _ => b} :=
    { toFun x := ⟨x.val.val 0, (const x).symm ▸ x.val.property⟩
      invFun b := ⟨⟨fun _ => b.val, b.property⟩, rfl⟩
      left_inv x := Subtype.ext (Subtype.ext (const x))
      right_inv _ := rfl }
  rw [parity_fixed f period, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : p (fun _ => false) <;>
    simp [Fintype.univ_bool, Finset.filter_insert, Finset.filter_singleton, h, yes]

private theorem odd_product {I : Type} [Fintype I] (f : I → ℕ) :
    Odd (∏ i, f i) ↔ ∀ i, Odd (f i) := by
  simp only [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.prime_two.prime.dvd_finsetProd_iff,
    Finset.mem_univ, true_and, not_exists]

/-- Sum the products of the row counts over the outer parameters. Exactly one parameter
setting permits an odd number of rows at every point. -/
private theorem odd_assignments {A U T : Type} [Finite A] [Finite U] [Finite T]
    (p : A → U → T → Prop) (a₀ : A)
    (unique : ∀ a, (∀ u, Odd (Nat.card {t // p a u t})) ↔ a = a₀) :
    Odd (Nat.card {x : A × (U → T) // ∀ u, p x.1 u (x.2 u)}) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite U
  let e : {x : A × (U → T) // ∀ u, p x.1 u (x.2 u)} ≃ (Σ a, (u : U) → {t // p a u t}) :=
    { toFun x := ⟨x.val.1, fun u => ⟨x.val.2 u, x.property u⟩⟩
      invFun y := ⟨(y.1, fun u => (y.2 u).val), fun u => (y.2 u).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.odd_sum_iff_odd_card_odd]
  have rows (a : A) : Odd (Nat.card ((u : U) → {t // p a u t})) ↔ a = a₀ := by
    rw [Nat.card_pi, odd_product]
    exact unique a
  have oddRows :
      Finset.univ.filter (fun a => Odd (Nat.card ((u : U) → {t // p a u t}))) =
        {a₀} := by
    ext a
    simp [rows]
  rw [oddRows, Finset.card_singleton]
  exact odd_one

end Fri.Extraction.Cube

/-! ## Two possible replies at every challenge and word cell

Take the final polynomial to be one. Working backwards, a target `b(y)` lifts to the
word `x * b(x^m)` on a fiber of width `m`. With the original word, the check at challenge
one returns the target and the check at minus one returns its negative. Each upper entry
can also be set to zero, independently of the others.

The first word is constant on each fiber up to independent signs. Its challenge is
zero or one distinguished node of the first fiber. All these first-word cells are
nonzero, so a single passing position ensures a nonzero interpolant. -/

namespace Fri.Extraction.Cube

open Domain CompPoly

variable {F : Type} [Field F] {n k : ℕ} (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n)

/-- The target at a folded point in the original assignment. -/
private def base (i : Fin (k + 1)) : F → F :=
  Fin.reverseInduction (motive := fun _ => F → F) (fun _ => 1)
    (fun j b x => x * b (x ^ 2 ^ (s j.succ : ℕ))) i

@[local simp] private theorem base_last (x : F) : base s (Fin.last k) x = 1 := by
  simp [base]

private theorem base_succ (i : Fin k) (x : F) :
    base s i.castSucc x = x * base s i.succ (x ^ 2 ^ (s i.succ : ℕ)) := by
  simp [base]

private theorem base_ne_zero (i : Fin (k + 1)) {x : F} (hx : x ≠ 0) : base s i x ≠ 0 := by
  induction i using Fin.reverseInduction generalizing x with
  | last => simp
  | cast i ih =>
    rw [base_succ]
    exact mul_ne_zero hx (ih (pow_ne_zero _ hx))

/-- All positions in the first word above a fixed folded index. -/
private abbrev Row (s : Fin (k + 1) → ℕ+) := Fin (2 ^ (s 0 : ℕ)) → Bool

/-- A sign for each cell of the initial word. -/
private abbrev Signs (n : ℕ) (s : Fin (k + 1) → ℕ+) := FoldIndex n s 0 → Row s

/-- Positions of the later words. -/
private abbrev Cell (n : ℕ) (s : Fin (k + 1) → ℕ+) (i : Fin k) :=
  Fin (2 ^ (n - foldingPrefix s i.succ.castSucc))

/-- Challenges and positions of the later words. -/
private abbrev Outer (n : ℕ) (s : Fin (k + 1) → ℕ+) :=
  Fin (k + 1) ⊕ Σ i : Fin k, Cell n s i

/-- One bit at every outer address. -/
private abbrev Flags (n : ℕ) (s : Fin (k + 1) → ℕ+) := Outer n s → Bool

variable {s}

private abbrev chal (a : Flags n s) (i : Fin (k + 1)) := a (.inl i)
private abbrev cell (a : Flags n s) (i : Fin k) (j : Cell n s i) := a (.inr ⟨i, j⟩)

variable (s)

/-- Interpolation nodes of the first fiber with index `u`. -/
private def nodes (u : FoldIndex n s 0) :=
  fiberPoint ω s hs (representative s 0 u) 0

/-- Point in the next domain that names this fiber. -/
private def point (u : FoldIndex n s 0) := ω.subdomain (foldingPrefix s (Fin.succ 0)) u

private theorem nodes_pow (u : FoldIndex n s 0) (j : Fin (2 ^ (s 0 : ℕ))) :
    nodes ω s hs u j ^ 2 ^ (s 0 : ℕ) = point ω s u := by
  rw [nodes, fiberPoint_pow, foldPoint_representative, point]

private theorem nodes_injective :
    Function.Injective (fun p : FoldIndex n s 0 × Fin (2 ^ (s 0 : ℕ)) =>
      nodes ω s hs p.1 p.2) :=
  (CosetFftDomainClass.injective (ω.subdomain _)).comp (cellOfFiber_bijective s hs 0).1

variable {s} [DecidableEq F]

private def marked {I : Type} [Fintype I] (v : I → F) (f : I → Bool) (x : F) : Bool :=
  decide (∃ i, v i = x ∧ f i = true)

omit [Field F] in
private theorem marked_at {I : Type} [Fintype I] {v : I → F} (inj : Function.Injective v)
    (f : I → Bool) (i : I) : marked v f (v i) = f i := by
  apply Bool.eq_iff_iff.mpr
  simp [marked, inj.eq_iff]

/-- The first word chooses an independent sign on every node. -/
private def first (y : Signs n s) (x : F) : F :=
  let bit := marked (fun p : FoldIndex n s 0 × Fin (2 ^ (s 0 : ℕ)) => nodes ω s hs p.1 p.2)
    (Function.uncurry y) x
  if bit then -base s 0 (x ^ 2 ^ (s 0 : ℕ)) else base s 0 (x ^ 2 ^ (s 0 : ℕ))

private theorem first_ne_zero (y : Signs n s) {x : F} (hx : x ≠ 0) : first ω hs y x ≠ 0 := by
  have nz := base_ne_zero s 0 (pow_ne_zero (2 ^ (s 0 : ℕ)) hx)
  simp only [first]
  split
  · exact neg_ne_zero.mpr nz
  · exact nz

private theorem first_at (y : Signs n s) (u : FoldIndex n s 0) (j : Fin (2 ^ (s 0 : ℕ))) :
    first ω hs y (nodes ω s hs u j) =
      if y u j then -base s 0 (point ω s u) else base s 0 (point ω s u) := by
  have h := marked_at (nodes_injective ω s hs) (Function.uncurry y) (u, j)
  dsimp only at h
  unfold first
  rw [h, nodes_pow]
  rfl

/-- Each entry in a later word can be zeroed independently. -/
private def upper (a : Flags n s) (i : Fin k) (x : F) : F :=
  if marked (ω.subdomain (foldingPrefix s i.succ.castSucc)) (cell a i) x then 0
  else base s i.castSucc x

private theorem upper_at (a : Flags n s) (i : Fin k) (j : Cell n s i) :
    let x := ω.subdomain (foldingPrefix s i.succ.castSucc) j
    upper ω a i x = if cell a i j then 0 else base s i.castSucc x := by
  intro x
  unfold upper x
  rw [marked_at (CosetFftDomainClass.injective _)]

/-- All committed words on a chosen assignment of bits. -/
private def words (a : Flags n s) (y : Signs n s) : Fin (k + 1) → F → F :=
  Fin.cases (first ω hs y) (upper ω a)

private theorem words_zero (a : Flags n s) (y : Signs n s) :
    words ω hs a y 0 = first ω hs y := by simp [words]

private theorem words_succ (a : Flags n s) (y : Signs n s) (i : Fin k) :
    words ω hs a y i.succ = upper ω a i := by simp [words]

omit [DecidableEq F] in
/-- The first challenge is zero or a node. Later challenges are one or minus one. -/
private def challenges (a : Flags n s) : Fin (k + 1) → F :=
  Fin.cases (if chal a 0 then nodes ω s hs 0 0 else 0)
    (fun i => if chal a i.succ then -1 else 1)

omit [DecidableEq F] in
private theorem challenges_zero (a : Flags n s) :
    challenges ω hs a 0 = if chal a 0 then nodes ω s hs 0 0 else 0 := by simp [challenges]

omit [DecidableEq F] in
private theorem challenges_succ (a : Flags n s) (i : Fin k) :
    challenges ω hs a i.succ = if chal a i.succ then -1 else 1 := by simp [challenges]

end Fri.Extraction.Cube

/-! ## When all first fibers can pass

The all-positive first word passes all checks exactly when the later words and challenges
are unchanged, given a first challenge of zero. On an unmodified word every fiber of a
later fold has a linear interpolant. Changing that fold's challenge asks for the negative
of the expected value, whereas every target is either the expected value or zero. -/

namespace Fri.Extraction.Cube

open Domain Polynomial

variable {F : Type} [Field F] [DecidableEq F] {n k : ℕ} (ω : SmoothCosetFftDomain n F)
  {s : Fin (k + 1) → ℕ+} (hs : ∑ j, (s j : ℕ) ≤ n)
  (a : (Fin (k + 1) ⊕ Σ i : Fin k, Fin (2 ^ (n - foldingPrefix s i.succ.castSucc))) → Bool)

/-- The value a fiber is required to interpolate. -/
private def target (i : Fin (k + 1)) (z : Fin (2 ^ n)) : F :=
  Fin.lastCases 1
    (fun j => upper ω a j (foldPoint ω s z j.castSucc)) i

/-- The native check at a single position and level. -/
private def check (y : Signs n s) (z : Fin (2 ^ n)) (i : Fin (k + 1)) : Prop :=
  foldConsistent ω s hs (words ω hs a y) (challenges ω hs a) 1 z i = true

private theorem check_iff (y : Signs n s) (z : Fin (2 ^ n)) (i : Fin (k + 1)) :
    check ω hs a y z i ↔
      (Lagrange.interpolate Finset.univ (fiberPoint ω s hs z i)
        (fun t => words ω hs a y i (fiberPoint ω s hs z i t))).eval (challenges ω hs a i) =
          target ω a i z := by
  have h : (if hi : i.val < k then
        words ω hs a y ⟨i.val + 1, by omega⟩ (foldPoint ω s z i)
      else (1 : CompPoly.CPolynomial F).eval (foldPoint ω s z i)) = target ω a i z := by
    cases i using Fin.lastCases with
    | last => simp [target, CompPoly.CPolynomial.eval_one]
    | cast j =>
      have hj : j.castSucc.val < k := j.isLt
      rw [dite_eq_left hj, target, Fin.lastCases_castSucc]
      exact congrFun (words_succ ω hs a y j) (foldPoint ω s z j.castSucc)
  rw [check, foldConsistent, h]
  exact RoundConsistency.roundConsistencyCheck_eq_true_iff _ _ _

omit [DecidableEq F] in
private theorem base_fold_ne_zero (i : Fin (k + 1)) (z : Fin (2 ^ n)) :
    base s i (foldPoint ω s z i) ≠ 0 :=
  base_ne_zero s i (pow_ne_zero (2 ^ foldingPrefix s i.succ) (CosetFftDomainClass.ne_zero ω z))

private theorem target_cast (i : Fin k) (z : Fin (2 ^ n)) :
    target ω a i.castSucc z =
      if cell a i (foldIndex s i.castSucc z) then 0
      else base s i.castSucc (foldPoint ω s z i.castSucc) := by
  rw [target, Fin.lastCases_castSucc, foldPoint_eq_subdomain]
  exact upper_at ω a i (foldIndex s i.castSucc z)

private def CleanAt (i : Fin (k + 1)) :=
  ∀ z, target ω a i z = base s i (foldPoint ω s z i)

private theorem cleanAt_upper (i : Fin k) :
    CleanAt ω a i.castSucc ↔ ∀ j, cell a i j = false := by
  constructor
  · intro clean j
    by_contra bad
    let z := representative (n := n) s i.castSucc j
    have idx : foldIndex s i.castSucc z = j := foldIndex_representative (n := n) s i.castSucc j
    have bit := (congrArg (cell a i) idx).trans (Bool.eq_true_of_not_eq_false bad)
    have h := target_cast ω a i z
    rw [ite_eq_left bit] at h
    exact base_fold_ne_zero ω (s := s) i.castSucc z ((clean z).symm.trans h)
  · intro good z
    simp only [target_cast, good, Bool.false_eq_true, ite_false]

/-- Neither possible target at a fold equals the negative of its original value. -/
private theorem target_ne_neg (h2 : (2 : F) ≠ 0) (i : Fin (k + 1)) (z : Fin (2 ^ n)) :
    target ω a i z ≠ -base s i (foldPoint ω s z i) := by
  let b := base s i (foldPoint ω s z i)
  have nz : b ≠ 0 := base_fold_ne_zero ω (s := s) i z
  have ne : b ≠ -b := by
    intro eq
    exact mul_ne_zero h2 nz (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact eq)
  have opts : target ω a i z = 0 ∨ target ω a i z = b := by
    unfold b
    cases i using Fin.lastCases with
    | last => simp [target, base_last]
    | cast j =>
      rw [target_cast]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact fun he => opts.elim (fun h => neg_ne_zero.mpr nz (he.symm.trans h))
    fun h => ne (h.symm.trans he)

private theorem check_upper_iff (i : Fin k) (hc : ∀ j, cell a i j = false)
    (y : Signs n s) (z : Fin (2 ^ n)) :
    check ω hs a y z i.succ ↔ target ω a i.succ z =
      if chal a i.succ then -base s i.succ (foldPoint ω s z i.succ)
      else base s i.succ (foldPoint ω s z i.succ) := by
  let b := base s i.succ (foldPoint ω s z i.succ)
  let v := fiberPoint ω s hs z i.succ
  have nz : b ≠ 0 := base_fold_ne_zero ω (s := s) i.succ z
  have deg : (Polynomial.X * C b).degree <
      ((Finset.univ : Finset (Fin (2 ^ (s i.succ : ℕ)))).card : WithBot ℕ) := by
    rw [degree_mul_C nz, degree_X, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (one_lt_pow₀ (by decide) (s i.succ).pos.ne')
  have eq : Polynomial.X * C b = Lagrange.interpolate Finset.univ v
      (fun t => upper ω a i (v t)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (fiberPoint_injective ω s hs z i.succ).injOn
      deg ?_
    intro t _
    have e : upper ω a i (v t) = base s i.castSucc (v t) := by
      unfold v fiberPoint
      simpa only [hc, Bool.false_eq_true, ite_false] using
        upper_at ω a i (fiberAddress s hs z i.succ t)
    rw [eval_mul, eval_X, eval_C, e, base_succ, show v t ^ 2 ^ (s i.succ : ℕ) =
      foldPoint ω s z i.succ from fiberPoint_pow ω s hs z i.succ t]
  rw [check_iff, words_succ, ← eq, eval_mul, eval_X, eval_C, challenges_succ]
  split <;> simp [b, eq_comm]

private theorem check_first_iff (z : Fin (2 ^ n)) :
    check ω hs a (fun _ _ => false) z 0 ↔
      target ω a 0 z = base s 0 (foldPoint ω s z 0) := by
  let b := base s 0 (foldPoint ω s z 0)
  let v := fiberPoint ω s hs z 0
  have deg : (C b).degree < (Finset.univ : Finset (Fin (2 ^ (s 0 : ℕ)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_C_le.trans_lt (by exact_mod_cast Nat.two_pow_pos _)
  have eq : C b = Lagrange.interpolate Finset.univ v
      (fun t => first ω hs (fun _ _ => false) (v t)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (fiberPoint_injective ω s hs z 0).injOn deg ?_
    intro t _
    have h := fiberAddress_eq_of_foldIndex_eq hs
      (foldIndex_representative s 0 (foldIndex s 0 z))
    have node : v t = nodes ω s hs (foldIndex s 0 z) t :=
      congrArg (ω.subdomain _) (congrFun h.symm t)
    rw [eval_C, node, first_at]
    simp only [b, foldPoint_eq_subdomain, point, Bool.false_eq_true, ite_false]
  rw [check_iff, words_zero, ← eq, eval_C]
  exact eq_comm

/-- When the first challenge is zero, the all-positive first word passes everywhere
exactly when all outer bits are clear. -/
private theorem all_clean (h2 : (2 : F) ≠ 0) (hc : chal a 0 = false) :
    (∀ z i, check ω hs a (fun _ _ => false) z i) ↔ a = fun _ => false := by
  constructor
  · intro ok
    have all (j : Fin (k + 1)) : chal a j = false ∧ CleanAt ω a j := by
      induction j using Fin.induction with
      | zero => exact ⟨hc, fun z => (check_first_iff ω hs a z).mp (ok z 0)⟩
      | succ i ih =>
        have cellOk := (cleanAt_upper ω a i).mp ih.2
        have hv (z) := (check_upper_iff ω hs a i cellOk _ z).mp (ok z i.succ)
        have bit : chal a i.succ = false := by
          by_contra! ne
          have h := hv 0
          rw [ite_eq_left (Bool.eq_true_of_not_eq_false ne)] at h
          exact target_ne_neg ω a h2 i.succ 0 h
        exact ⟨bit, fun z => by simpa only [bit, Bool.false_eq_true, ite_false] using hv z⟩
    funext r
    rcases r with j | ⟨i, j⟩
    · exact (all j).1
    · exact (cleanAt_upper ω a i).mp (all _).2 j
  · rintro rfl
    let off : Flags n s := fun _ => false
    have clean (j : Fin (k + 1)) : CleanAt ω off j := by
      cases j using Fin.lastCases with
      | last => intro z; simp [target, base_last]
      | cast i => exact (cleanAt_upper ω off i).mpr fun _ => rfl
    intro z j
    induction j using Fin.cases with
    | zero => exact (check_first_iff ω hs off z).mpr (clean 0 z)
    | succ i => exact (check_upper_iff ω hs off i (fun _ => rfl) _ _).mpr (clean i.succ z)

end Fri.Extraction.Cube

/-! ## An odd number of zero outputs for the guarded FRI extractor

Fix the bits outside the first word. Each first fiber then has a separate set of ways
to fail. At challenge zero the parity of the number of ways to fail depends only on the
two constant signs. The negative sign always fails. Therefore the product of the counts
is odd exactly when every positive row passes, which requires all the outer bits clear.
At the alternative challenge, one row count is even. -/

namespace Fri

open Domain CompPoly

namespace Extraction.Cube

variable {F : Type} [Field F] [DecidableEq F] {n k : ℕ} (ω : SmoothCosetFftDomain n F)
  {s : Fin (k + 1) → ℕ+} (hs : ∑ j, (s j : ℕ) ≤ n)
  (a : (Fin (k + 1) ⊕ Σ i : Fin k, Fin (2 ^ (n - foldingPrefix s i.succ.castSucc))) → Bool)

omit [DecidableEq F] in
private def values (u : FoldIndex n s 0) (row : Row s) (j : Fin (2 ^ (s 0 : ℕ))) :=
  if row j then -base s 0 (point ω s u) else base s 0 (point ω s u)

private noncomputable def value (u : FoldIndex n s 0) (row : Row s) :=
  (Lagrange.interpolate Finset.univ (nodes ω s hs u) (values ω u row)).eval (challenges ω hs a 0)

private def fails (u : FoldIndex n s 0) (row : Row s) : Prop :=
  let z := representative s 0 u
  ¬(value ω hs a u row = target ω a 0 z ∧
    ∀ i : Fin k, check ω hs a (fun _ _ => false) z i.succ)

private theorem not_fails_iff (y : Signs n s) (z : Fin (2 ^ n)) :
    ¬ fails ω hs a (foldIndex s 0 z) (y (foldIndex s 0 z)) ↔
      ∀ i, check ω hs a y z i := by
  let u := foldIndex s 0 z
  let z' := representative s 0 u
  have he : check ω hs a y z = check ω hs a y z' := by
    unfold check
    funext i
    rw [foldConsistent_eq_of_first_eq ω s hs _ _ _ (foldIndex_representative s 0 u).symm]
  rw [he, Fin.forall_fin_succ]
  have h : check ω hs a y z' 0 ↔ value ω hs a u (y u) = target ω a 0 z' := by
    rw [check_iff, words_zero]
    have eq : (fun j => first ω hs y (fiberPoint ω s hs z' 0 j)) = values ω u (y u) :=
      funext fun j => first_at ω hs y u j
    rw [eq]
    rfl
  have tail (i : Fin k) :
      check ω hs a y z' i.succ ↔ check ω hs a (fun _ _ => false) z' i.succ := by
    rw [check_iff, check_iff, words_succ, words_succ]
  simp only [fails, not_not, h, tail]
  rfl

variable {d : ℕ+}

private theorem zero_iff (y : Signs n s) :
    guardedExtract ω s hs d ((challenges ω hs a, 1), words ω hs a y) = 0 ↔
      ∀ u, fails ω hs a u (y u) := by
  have nz (z : Fin (2 ^ n)) : words ω hs a y 0 (ω z) ≠ 0 := by
    rw [words_zero]
    exact first_ne_zero ω hs y (CosetFftDomainClass.ne_zero ω z)
  have fit : (1 : CPolynomial F).val.size ≤ (d : ℕ) :=
    CPolynomial.size_le_of_natDegree_lt _ (by rw [CPolynomial.natDegree_one]; exact d.pos)
  simp only [guardedExtract, ite_eq_left fit]
  rw [extractPolynomial_eq_zero_iff_of_ne_zero ω s hs d (words ω hs a y)
    (challenges ω hs a) 1 nz]
  change (∀ z, ¬ ∀ i, check ω hs a y z i) ↔ _
  simp only [← not_fails_iff, not_not]
  refine ⟨?_, fun h z => h (foldIndex s 0 z)⟩
  intro h u
  simpa only [foldIndex_representative] using h (representative s 0 u)

omit [DecidableEq F] in
private theorem rotate_value (h2 : (2 : F) ≠ 0) (hc : chal a 0 = false)
    (u : FoldIndex n s 0) (row : Row s) :
    value ω hs a u (fun j => row (j + 1)) = value ω hs a u row := by
  have hm : ((2 ^ (s 0 : ℕ) : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ h2
  have eq (r : Row s) : value ω hs a u r * ((2 ^ (s 0 : ℕ) : ℕ) : F) = ∑ j, values ω u r j := by
    rw [value, challenges_zero, ite_eq_right (by simp [hc])]
    have h := Lagrange.eval_interpolate_zero_mul_card
      (s := Finset.univ) (fiberPoint_injective ω s hs (representative s 0 u) 0).injOn
      (by
        intro i _ j _
        rw [Finset.card_univ, Fintype.card_fin]
        exact (nodes_pow ω s hs u i).trans (nodes_pow ω s hs u j).symm)
      (values ω u r)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  apply mul_right_cancel₀ hm
  rw [eq, eq]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (2 ^ (s 0 : ℕ)))) (values ω u row)

private theorem negative_fails (h2 : (2 : F) ≠ 0)
    (u : FoldIndex n s 0) : fails ω hs a u (fun _ => true) := by
  let b := base s 0 (point ω s u)
  have eq : value ω hs a u (fun _ => true) = -b := by
    have deg : (Polynomial.C (-b)).degree <
        (Finset.univ : Finset (Fin (2 ^ (s 0 : ℕ)))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.two_pow_pos _)
    have h := Lagrange.eq_interpolate (fiberPoint_injective ω s hs (representative s 0 u) 0).injOn
      deg
    simp only [Polynomial.eval_C] at h
    unfold value
    change (Lagrange.interpolate _ (fiberPoint ω s hs (representative s 0 u) 0)
      (fun _ => -b)).eval _ = -b
    rw [← h, Polynomial.eval_C]
  rintro ⟨he, _⟩
  apply target_ne_neg ω a h2 0 (representative s 0 u)
  rw [foldPoint_representative]
  exact he.symm.trans eq

private theorem even_at_node (hc : chal a 0 = true) :
    Even (Nat.card (Subtype (fails ω hs a 0))) := by
  let i : Fin (2 ^ (s 0 : ℕ)) := ⟨1, one_lt_pow₀ (by decide) (s 0).pos.ne'⟩
  have hi : (0 : Fin (2 ^ (s 0 : ℕ))) ≠ i := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  apply even_of_free i
  intro x y agree
  have he (r) : value ω hs a 0 r = values ω 0 r 0 := by
    rw [value, challenges_zero, ite_eq_left hc]
    exact Lagrange.eval_interpolate_at_node _ (fiberPoint_injective ω s hs _ _).injOn
      (Finset.mem_univ _)
  have same : value ω hs a 0 y = value ω hs a 0 x := by rw [he, he, values, agree 0 hi]; rfl
  simp only [fails, same, imp_self]

private theorem odd_rows (h2 : (2 : F) ≠ 0) :
    (∀ u, Odd (Nat.card (Subtype (fails ω hs a u)))) ↔ a = fun _ => false := by
  by_cases hc : chal a 0 = false
  · have row (u) : Odd (Nat.card (Subtype (fails ω hs a u))) ↔
        ¬fails ω hs a u (fun _ => false) := by
      refine odd_of_rotate ?_ (negative_fails ω hs a h2 u)
      intro r h
      simpa only [fails, rotate_value ω hs a h2 hc] using h
    simp only [row]
    rw [← all_clean ω hs a h2 hc]
    constructor
    · exact fun h z => (not_fails_iff ω hs a (fun _ _ => false) z).mp (h _)
    · intro ok u
      have h := (not_fails_iff ω hs a (fun _ _ => false)
        (representative s 0 u)).mpr (ok _)
      simpa only [foldIndex_representative] using h
  · have bad := even_at_node ω hs a (Bool.eq_true_of_not_eq_false hc)
    exact iff_of_false (fun h => Nat.not_odd_iff_even.mpr bad (h 0)) (fun h => hc (h ▸ rfl))

/-- An odd number of assignments of the independent bits give the zero polynomial. -/
private theorem odd_zero (d : ℕ+) (h2 : (2 : F) ≠ 0) :
    Odd (Nat.card {p : Flags n s × Signs n s //
      guardedExtract ω s hs d
        ((challenges ω hs p.1, 1), words ω hs p.1 p.2) = 0}) := by
  have eq : (fun p : Flags n s × Signs n s => guardedExtract ω s hs d
      ((challenges ω hs p.1, 1), words ω hs p.1 p.2) = 0) =
      (fun p => ∀ u, fails ω hs p.1 u (p.2 u)) :=
    funext fun p => propext (zero_iff ω hs (d := d) p.1 p.2)
  rw [eq]
  exact odd_assignments (fails ω hs) (fun _ => false) fun a =>
    odd_rows ω hs a h2

end Extraction.Cube
end Fri

/-! ## A run that visits every input address -/

namespace Fri.Extraction

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp PFunctor FreeM

namespace Cube

variable {F : Type} [Field F] [DecidableEq F] {n k l : ℕ} (ω : SmoothCosetFftDomain n F)
  {s : Fin (k + 1) → ℕ+} (hs : ∑ j, (s j : ℕ) ≤ n) {d : ℕ+}

private abbrev Index (n : ℕ) (s : Fin (k + 1) → ℕ+) :=
  Outer n s ⊕ (FoldIndex n s 0 × Fin (2 ^ (s 0 : ℕ)))

private def splitBits : (Index n s → Bool) ≃ Flags n s × Signs n s where
  toFun b := (fun i => b (.inl i), fun u t => b (.inr (u, t)))
  invFun p := Sum.elim p.1 (Function.uncurry p.2)
  left_inv b := by funext i; cases i <;> rfl
  right_inv _ := rfl

private def request : Index n s → Request n s d
  | .inl (.inl i) => .challenge i
  | .inl (.inr ⟨i, j⟩) => .word i.succ j
  | .inr p => .word 0 (cellOfFiber s hs 0 p)

private theorem cases_request (t : Request n s d) :
    (t = .guard ∨ ∃ i, t = .coefficient i) ∨ ∃ i, t = request hs i := by
  cases t with
  | guard => exact .inl (.inl rfl)
  | coefficient i => exact .inl (.inr ⟨i, rfl⟩)
  | challenge i => exact .inr ⟨.inl (.inl i), rfl⟩
  | word i j =>
    right
    cases i using Fin.cases with
    | zero =>
      obtain ⟨p, rfl⟩ := (cellOfFiber_bijective s hs 0).2 j
      exact ⟨.inr p, rfl⟩
    | succ i => exact ⟨.inl (.inr ⟨i, j⟩), rfl⟩

private def tables (b : Index n s → Bool) (q : CPolynomial F) :=
  let p := splitBits b
  ((challenges ω hs p.1, q), words ω hs p.1 p.2)

private theorem local_answer (b c : Index n s → Bool) (i : Index n s)
    (h : b i = c i) :
    answer ω s d (tables ω hs b 1) (request hs i) =
      answer ω s d (tables ω hs c 1) (request hs i) := by
  rcases i with (j | ⟨j, t⟩) | ⟨u, t⟩
  · cases j using Fin.cases with
    | zero =>
      simp only [tables, request, answer, answerAt, challenges_zero]
      exact congrArg (fun v : Bool => if v then nodes ω s hs 0 0 else 0) h
    | succ j =>
      simp only [tables, request, answer, answerAt, challenges_succ]
      exact congrArg (fun v : Bool => if v then (-1 : F) else 1) h
  · simp only [tables, request, answer, answerAt, PointAt.direct, words_succ, upper_at]
    exact congrArg (fun v : Bool => if v then 0 else base s j.castSucc
      (ω.subdomain (foldingPrefix s j.succ.castSucc) t)) h
  · have node : ω.subdomain (foldingPrefix s (0 : Fin (k + 1)).castSucc)
        (cellOfFiber s hs 0 (u, t)) = nodes ω s hs u t := rfl
    simp only [tables, request, answer, answerAt, PointAt.direct, words_zero, node, first_at]
    exact congrArg (fun v : Bool =>
      if v then -base s 0 (point ω s u) else base s 0 (point ω s u)) h

private theorem odd_nonzero (d : ℕ+) :
    Odd (Nat.card {b // guardedExtract ω s hs d (tables ω hs b 1) ≠ 0}) := by
  classical
  let p := fun v : Flags n s × Signs n s =>
    guardedExtract ω s hs d ((challenges ω hs v.1, 1), words ω hs v.1 v.2) = 0
  let e := Equiv.subtypeEquiv splitBits (p := fun b => p (splitBits b)) (q := p) (fun _ => Iff.rfl)
  have npos : 0 < n := (s 0).pos.trans_le
    ((Finset.single_le_sum (f := fun i => (s i : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)).trans hs)
  have : NeZero n := ⟨npos.ne'⟩
  have even : Even (Nat.card (Index n s → Bool)) := by
    let : Nonempty (Index n s) := ⟨.inl (.inl 0)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
    exact even_two.pow_of_ne_zero Fintype.card_pos.ne'
  rw [← Nat.card_congr (Equiv.sumCompl (fun b => p (splitBits b))), Nat.card_sum,
    Nat.card_congr e, Nat.even_add'] at even
  exact even.mp (odd_zero ω hs d (CosetFftDomainClass.domain_implies_2_ne_0 ω))

end Cube

open Cube in
/-- A single history forces every read. The terminal polynomial is one and the output
is nonzero. The argument uses only the function on histories and its read interface. -/
theorem exists_history_forall_mem_positions {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
    (hs : ∑ i, (s i : ℕ) ≤ n) (d : ℕ+)
    {code : FreeM (historyInterface ω s hs d).ops (Option (CPolynomial F))}
    (h : ∀ y, (historyInterface ω s hs d).run code y = some (guardedExtract ω s hs d y)) :
    ∃ y : FinalStatement F k × (Fin (k + 1) → F → F),
      y.1.2 = 1 ∧ guardedExtract ω s hs d y ≠ 0 ∧
      ∀ r : Request n s d, Sum.inl r ∈ Path.positions code
        (Path.ofHandler ((historyInterface ω s hs d).answer y) code) := by
  classical
  let A := historyInterface ω s hs d
  let H (b : Index n s → Bool) := A.answer (tables ω hs b 1)
  let E (b : Index n s → Bool) := guardedExtract ω s hs d (tables ω hs b 1) ≠ 0
  have run b : FreeM.output code (Path.ofHandler (H b) code) =
      some (guardedExtract ω s hs d (tables ω hs b 1)) := by
    rw [output_ofHandler]
    exact h _
  let addr : Index n s → A.ops.A := fun i => Sum.inl (request hs (d := d) i)
  have all : ∃ b, E b ∧ ∀ i, addr i ∈ Path.positions code (Path.ofHandler (H b) code) := by
    refine Path.exists_forall_mem_positions_of_odd_card addr H code E
      ?_ ?_ (odd_nonzero ω hs d)
    · rintro b c i off (t | op) ne
      · rcases cases_request hs t with (rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rfl
        · rfl
        · exact local_answer ω hs c b j (off j (fun e => ne (congrArg addr e)))
      · rfl
    · intro b c same good
      have eq := (run c).symm.trans ((congrArg (FreeM.output code) same).trans (run b))
      exact fun z => good ((Option.some.inj eq).symm.trans z)
  obtain ⟨b, good, visit⟩ := all
  refine ⟨tables ω hs b 1, rfl, good, fun t => ?_⟩
  rcases cases_request hs t with ht | ⟨i, rfl⟩
  · exact mem_positions_of_ne_zero h _ good t ht
  · exact visit i

/-- Every fixed implementation correct on all inputs reads every address on one accepting
transcript with terminal polynomial one and nonzero output. A possible output witness
on every transcript lets us supply the constructed input. -/
theorem exists_accepting_forall_mem_positions {F : Type} [Field F] [DecidableEq F] {n k l : ℕ}
    (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
    (hs : ∑ i, (s i : ℕ) ≤ n) (d : ℕ+)
    {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    (inh : ∀ tr, Nonempty (WitOut tr))
    {θ δ : ℝ} {code : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F))}
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (interface ω s hs d WitOut) code) :
    ∃ x : RunInput F n k l WitOut,
      (oracleVerifier (fri ω s hs d l)).validAcceptance x.stmt x.tr Set.univ ∧
      (extractionHistory s x.stmt x.tr).1.2 = 1 ∧
      guardedExtract ω s hs d (extractionHistory s x.stmt x.tr) ≠ 0 ∧
      ∀ r : Request n s d, Sum.inl r ∈ Path.positions code
        (Path.ofHandler ((interface ω s hs d WitOut).answer x) code) := by
  obtain ⟨⟨⟨a, p⟩, u⟩, terminal, nz, visits⟩ := exists_history_forall_mem_positions ω s hs d
    ((uniformlyRealizedBy_iff_run_history inh).mp h)
  obtain ⟨stmt, tr, eq, acc⟩ := exists_extractionHistory_accepting ω s hs d l u a p
  obtain ⟨out⟩ := inh tr
  refine ⟨⟨stmt, tr, out⟩, acc nz, ?_⟩
  change (extractionHistory s stmt tr).1.2 = 1 ∧ guardedExtract ω s hs d
    (extractionHistory s stmt tr) ≠ 0 ∧ ∀ r : Request n s d, Sum.inl r ∈ Path.positions code
      (Path.ofHandler ((historyInterface ω s hs d).answer (extractionHistory s stmt tr)) code)
  rw [eq]
  exact ⟨terminal, nz, visits⟩

variable {F : Type} [Field F] [DecidableEq F] {n k l : ℕ} (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)

private theorem readBudget_le_of_visits {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    {code : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F))}
    (x : RunInput F n k l WitOut)
    (visits : ∀ r : Request n s d, Sum.inl r ∈ Path.positions code
      (Path.ofHandler ((interface ω s hs d WitOut).answer x) code)) :
    readBudget n s d ≤ ((interface ω s hs d WitOut).runWithCost code x).2 := by
  rw [Extractor.Access.runWithCost_eq, ← sum_readCost]
  let : Fintype (access ω s d WitOut).ops.A := inferInstanceAs (Fintype (Request n s d))
  exact (access ω s d WitOut).sum_le_charge_of_visits (compute ω s hs d)
    (interface ω s hs d WitOut).cost visits

/-- One accepting run pays at least the entire read budget in its recorded charge. -/
theorem exists_accepting_readBudget_le {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    (inh : ∀ tr, Nonempty (WitOut tr))
    {θ δ : ℝ} {code : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F))}
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (interface ω s hs d WitOut) code) :
    ∃ x : RunInput F n k l WitOut,
      (oracleVerifier (fri ω s hs d l)).validAcceptance x.stmt x.tr Set.univ ∧
      readBudget n s d ≤ ((interface ω s hs d WitOut).runWithCost code x).2 := by
  obtain ⟨x, acc, _, _, visits⟩ := exists_accepting_forall_mem_positions ω s hs d inh h
  exact ⟨x, acc, readBudget_le_of_visits ω s hs d x visits⟩

/-- Any nonnegative price per address gives a bound on the program's input reads. -/
theorem price_program_le
    {C : Type*} [AddCommMonoid C] [Preorder C] [CanonicallyOrderedAdd C]
    (price : Request n s d → C) :
    WorstCaseCostBound (spec := (historyInterface ω s hs d).ops.B)
      (program ω s hs d) (Sum.elim price (fun _ => 0)) (∑ r, price r) := by
  intro path
  obtain ⟨p, eq⟩ := (historyAccess ω s d (PointAt.direct ω)).exists_charge_postprocess_reads
    (compute ω s hs d) (readInput ω s d (PointAt.direct ω)) price path
  refine eq.trans_le ?_
  erw [charge_readInput_eq ω s d price]
  dsimp only
  split
  · exact le_rfl
  · exact Finset.single_le_sum_of_canonicallyOrdered (f := price) (Finset.mem_univ _)

/-- Give each address an arbitrary nonnegative price and give local operations price zero.
A budget suffices exactly when it pays for one visit to each address. For the original
coordinates use `fun r => readCost r.kind` and `sum_readCost`. The explicit program
additionally meets the arithmetic bounds of `costAtMost_program`. -/
theorem readBudget_iff {WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    (inh : ∀ tr, Nonempty (WitOut tr)) (θ δ : ℝ)
    {C : Type*} [AddCommMonoid C] [Preorder C] [CanonicallyOrderedAdd C]
    (price : Request n s d → C) (B : C) :
    (∃ code : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F)),
      (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
        (interface ω s hs d WitOut) code ∧
      WorstCaseCostBound (spec := (interface ω s hs d WitOut).ops.B)
        code (Sum.elim price (fun _ => 0)) B) ↔
    ∑ r, price r ≤ B := by
  constructor
  · rintro ⟨code, h, bound⟩
    obtain ⟨x, _, _, _, visits⟩ := exists_accepting_forall_mem_positions ω s hs d inh h
    let : Fintype (access ω s d WitOut).ops.A := inferInstanceAs (Fintype (Request n s d))
    exact ((access ω s d WitOut).sum_le_charge_of_visits (compute ω s hs d)
      (Sum.elim price (fun _ => 0)) visits).trans (bound _)
  · intro h
    refine ⟨program ω s hs d,
      friStraightLineExtractor_uniformlyRealizedBy ω s hs d WitOut θ δ, ?_⟩
    exact fun p => (price_program_le ω s hs d price p).trans h

open OracleSpec
open scoped ENNReal

/-- Fix the guarded extractor and its read interface. Reprice the program by a monotone
additive map that charges nothing for local arithmetic. At any error, a single program
meets the measured knowledge contract exactly when the game with this extractor meets
that error and one read of each address fits the budget.

Agreement on all transcripts forces the price, independently of the game, decoder
and error. The measured programs in the statement specialize one fixed code tree.
Letting the code depend on the statement or transcript would invalidate the lower bound. -/
theorem knowledgeSoundnessWithReadBudget_iff (θ δ : ℝ)
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type} {DecodedWit : Type}
    (inh : ∀ tr, Nonempty (WitOut tr))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (friProtocolSpec F n k l)))
    (outputRelation :
      Set (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle)
      DecodedWit)
    (ε : ℝ≥0∞) {C : Type} [AddMonoid C] [Preorder C] (φ : Cost →+ C)
    (monoφ : Monotone φ) (free : ∀ c, φ (arithmeticCounts c) = 0) (B : C) :
    (∃ code : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F)),
      (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithResources
        oracle {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
        (friStraightLineExtractor ω s hs d l θ δ) ε
        (fun x tr => ((interface ω s hs d WitOut).oracleProgram code x tr).mapCost φ)
        (fun _ _ => B)) ↔
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWith
      oracle {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
      (friStraightLineExtractor ω s hs d l θ δ) ε ∧ φ (readBudget n s d) ≤ B := by
  constructor
  · rintro ⟨code, h⟩
    refine ⟨h.1, ?_⟩
    obtain ⟨x, _, paid⟩ := exists_accepting_readBudget_le ω s hs d inh
      (θ := θ) (δ := δ) (code := code) h.2.1
    refine (monoφ paid).trans ?_
    rw [Extractor.Access.runWithCost_eq]
    let A := interface ω s hs d WitOut
    exact (Path.charge_map_addMonoidHom φ (c := A.cost) code
      (Path.ofHandler (A.answer x) code)).symm.trans_le (h.2.2 x.stmt x.tr x _)
  · rintro ⟨game, enough⟩
    have h : (oracleVerifier (fri ω s hs d l)).nonAdaptiveKnowledgeSoundnessWithUniformResources
        oracle {z | proximityRelation ω s d δ z.1 z.2} outputRelation D
        (friStraightLineExtractor ω s hs d l θ δ) ε
        (interface ω s hs d WitOut) (program ω s hs d) (budget n s d) :=
      ⟨game, friStraightLineExtractor_uniformlyRealizedBy ω s hs d WitOut θ δ,
        costAtMost_program ω s hs d⟩
    refine ⟨program ω s hs d, (h.toMeasured.mapCost φ monoφ).mono le_rfl (fun _ _ => ?_)⟩
    rwa [budget, map_add, free, add_zero]

/-- The extraction game can return a nonzero polynomial on an input where the program
reads every address. As in the deterministic lower bound, each transcript must admit a
decoded witness. For each candidate decision, supply terminal values on every transcript.
The reader only has to decode them when the verifier actually returns that decision.

For each correct implementation, a prover that sends the messages of one fixed transcript
has positive probability of acceptance and of matching the program's result on this input.

The input and prover may depend on the code. The game does not record costs. The
charge is that of running the code on the very input passed to the extractor. -/
theorem exists_prEvent_readBudget_le [SampleableType F] {θ δ : ℝ}
    {ProverOut WitOut : OracleTranscript (friProtocolSpec F n k l) → Type}
    (inh : ∀ tr, Nonempty (WitOut tr))
    (out : OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle →
      ∀ tr, ProverOut tr)
    (reader : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output (FinalStatement F k)
        (historySlot F k).bundle))
    (decodes : ∀ stmt tr y, (oracleVerifier (fri ω s hs d l)).decisionOn stmt tr = some y →
      (reader ⟨tr, out y tr, some y⟩ y rfl).isSome)
    {code : FreeM (interface ω s hs d WitOut).ops (Option (CPolynomial F))}
    (h : (friStraightLineExtractor ω s hs d l θ δ).UniformlyRealizedBy
      (interface ω s hs d WitOut) code) :
    ∃ x : RunInput F n k l WitOut, ∃ y, ∃ p : CPolynomial F,
      reader ⟨x.tr, out y x.tr, some y⟩ y rfl = some x.out ∧
      p ≠ 0 ∧ ((interface ω s hs d WitOut).runWithCost code x).1 = some p ∧
      (∀ r : Request n s d, Sum.inl r ∈ Path.positions code
        (Path.ofHandler ((interface ω s hs d WitOut).answer x) code)) ∧
      readBudget n s d ≤ ((interface ω s hs d WitOut).runWithCost code x).2 ∧
      0 < Pr{let z ←
        ((StatefulOracle.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩).experiment
        ((oracleVerifier (fri ω s hs d l)).extractionGame reader
          (friStraightLineExtractor ω s hs d l θ δ) x.stmt
          (OracleProverStrategy.ofTranscript _ x.tr (out y))))}[
          z = (⟨x.tr, out y x.tr, some y⟩, some p)] := by
  obtain ⟨⟨stmt, tr, _⟩, ⟨y, accepted, _⟩, _, nz, visits⟩ :=
    exists_accepting_forall_mem_positions ω s hs d inh h
  change (oracleVerifier (fri ω s hs d l)).decisionOn stmt tr = some y at accepted
  obtain ⟨w, read⟩ := Option.isSome_iff_exists.mp (decodes stmt tr y accepted)
  let x : RunInput F n k l WitOut := ⟨stmt, tr, w⟩
  refine ⟨x, y, _, read, nz, ?_, visits, readBudget_le_of_visits ω s hs d x visits,
    (prEvent_pos_iff _ _).mpr ⟨_, ?_, rfl⟩⟩
  · rw [Extractor.Access.runWithCost_eq]
    exact (uniformlyRealizedBy_iff_run_history inh).mp h (extractionHistory s stmt tr)
  have run := (oracleVerifier (fri ω s hs d l)).mem_support_run_ofTranscript stmt tr (out y)
  rw [support_experiment_uniformDraw, accepted] at run
  rw [support_experiment_uniformDraw, OracleVerifier.extractionGame, mem_support_bind_iff]
  refine ⟨_, run, ?_⟩
  simp only [x, read, Option.elim_some, friStraightLineExtractor_run, liftComp_pure,
    LawfulApplicative.map_pure, mem_support_pure_iff]

end Fri.Extraction
