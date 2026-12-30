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
