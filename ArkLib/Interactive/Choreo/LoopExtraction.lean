/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Choreo.Knowledge

/-!
# Extracting from the tail of an oracle loop

In some protocols, including FRI, every round of a loop carries the extracted witness
back unchanged. Then the straight-line extractor only needs the statement, oracle data and
transcript of the tail. `repeatUpTail` recovers them even on a rejected run.
When the rounds have no checks, `eval_repeatUp_of_no_checks` reduces verification to
evaluation of the same tail.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction PFunctor FreeM

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type}
  {p : ℕ → OracleProtocolSpec} {Out : OracleBundle} {R StmtOut Wit WitOut : Type}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- The input claim and transcript of the tail of `repeatUp`. At each round the next claim is
the one that the round computes, irrespective of whether its checks pass. -/
def repeatUpTail : (n : ℕ) → {q : OracleProtocolSpec} →
    ((i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    T 0 × (B 0).Data → OracleTranscript (repeatProtocolSpec p n q) →
    (T n × (B n).Data) × OracleTranscript q
  | 0, _, _, x, tr => (x, tr)
  | n + 1, q, body, x, tr =>
    let (y, t) := repeatUpTail n (q := (p n).append fun _ => q) (fun i => body i.castSucc) x tr
    let u := Generic.Transcript.split (p n) (fun _ => q) t
    ((oracleAccepts (body (Fin.last n))).claim y u.1, u.2)

/-- When each round can produce every next claim, every claim and transcript of the
tail occur together for some input and transcript of the loop. -/
theorem exists_repeatUpTail (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (onto : ∀ (i : Fin n) (y : T (i.val + 1) × (B (i.val + 1)).Data),
      ∃ x t, (oracleAccepts (body i)).claim x t = y)
    (y : T n × (B n).Data) (tail : OracleTranscript q) :
    ∃ x t, repeatUpTail n body x t = (y, tail) := by
  induction n generalizing q with
  | zero => exact ⟨y, tail, rfl⟩
  | succ n ih =>
    obtain ⟨v, t, step⟩ := onto (Fin.last n) y
    obtain ⟨x, tr, h⟩ := ih (q := (p n).append fun _ => q) (fun i => body i.castSucc)
      (fun i => onto i.castSucc) v (Generic.Transcript.append (p n) (fun _ => q) t tail)
    refine ⟨x, tr, ?_⟩
    erw [repeatUpTail, h]
    simp only [Generic.Transcript.split_append, step]

/-- When the loop body makes no checks, the tail at the recovered claim and transcript
accounts for the entire evaluation, including its list of checks. -/
theorem eval_repeatUp_of_no_checks (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (silent : ∀ i a d t, ((body i a).eval d t).1 = [])
    (x : T 0 × (B 0).Data) (tr : OracleTranscript (repeatProtocolSpec p n q)) :
    (repeatUp n body tail x.1).eval x.2 tr =
      (tail (repeatUpTail n body x tr).1.1).eval
        (repeatUpTail n body x tr).1.2 (repeatUpTail n body x tr).2 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [repeatUp_succ, repeatUpTail]
    erw [ih (q := (p n).append fun _ => q) _ _ (fun i => silent i.castSucc)]
    generalize repeatUpTail (T := T) (B := B) (W := W) (p := p) n
      (q := (p n).append fun _ => q) (fun i => body i.castSucc) x tr = u
    rcases u with ⟨v, t⟩
    rw [← Generic.Transcript.append_split (p n) (fun _ => q) t]
    simp only [Generic.Transcript.split_append, oracleAccepts_claim]
    erw [eval_bind]
    simp only [silent, List.nil_append]

/-- If every round extracts the incoming witness unchanged, the composed extractor returns
the result of the tail on the data recovered by `repeatUpTail`. -/
theorem repeatUpKnowledgeStateFunction_extractAlong_of_identity (n : ℕ)
    {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → T i × (B i).Data → Wit → Prop)
    (Fbody : ∀ i : Fin n, (oracleVerifier (body i)).KnowledgeStateFunction
      (W := fun _ _ => Wit) (rel i) (fun _ _ => rel (i + 1)))
    (Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel n)
      (fun _ _ => relOut))
    (hid : ∀ i x t w, (Fbody i).extractAlong x t w = some w)
    (x : T 0 × (B 0).Data) (tr : OracleTranscript (repeatProtocolSpec p n q)) (w : WitOut) :
    (repeatUpKnowledgeStateFunction (Wit := fun _ => Wit) n body tail rel Fbody Ftail).extractAlong
      x tr w =
      Ftail.extractAlong (repeatUpTail n body x tr).1 (repeatUpTail n body x tr).2 w := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [repeatUpKnowledgeStateFunction]
    erw [ih (q := (p n).append fun _ => q) _ _ _ _ (fun i => hid i.castSucc),
      bindKnowledgeStateFunction_extractAlong_split]
    simp only [hid]
    exact Option.bind_fun_some _

end Interactive.Choreo
