/- Chapter 2, Section 2.17: lemmas for Proposition 236 (language of the full signature): the cylinders of
the terms, the decomposition of a text and the substitution of a term into an argument position. -/
import LTIntRelease.Chapter02.Section17.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01R Finset
noncomputable section

section FullSignature
variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- A term of `𝒯_M` has positive mass: its cylinder contains the cylinder of the text `t ?_s`. -/
theorem cylP_term_pos {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M) :
    0 < cylP (muSig S M) (textSig S M) (t.map Sum.inl) := by
  have hle := cylP_mono (textSig S M) (muSig_nonneg S M) (t.map Sum.inl) [quesL S q none]
  rw [cylP_ques S hp none] at hle
  have h1 := termFin_card_pos S hp
  have h2 : (0 : ℝ) < Fintype.card (Option (C q)) := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) := by
    positivity
  linarith

omit [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)] in
/-- The decomposition of a text into the term, the question, the answer and `EOS` is unique. -/
theorem decomp_unique {q q' : Q} {t t' : List (TSym S)} {s : Option (C q)} {s' : Option (C q')}
    {y y' : Bool}
    (h : t.map Sum.inl ++ [quesL S q s, ansL S y, eosL S] =
      t'.map Sum.inl ++ [quesL S q' s', ansL S y', eosL S]) :
    (⟨q, t, s, y⟩ : Σ q : Q, List (TSym S) × Option (C q) × Bool) = ⟨q', t', s', y'⟩ := by
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  have ht : t = t' := (List.map_injective_iff.mpr Sum.inl_injective) h1
  simp only [List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, and_true] at h2
  obtain ⟨⟨hq, hs⟩, hy⟩ := h2
  subst ht
  subst hq
  subst hy
  cases eq_of_heq hs
  rfl

omit [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)] in
/-- A term of the type of an argument position may stand in that position: the enclosing string is
a term of the type of the output of the constructor. -/
def subst_term {q' : Q} (f' : S.Op q') (i : Fin (S.arity f')) (u : List (TSym S))
    (du : TD S (S.arg f' i) u) (ts : Fin (S.arity f') → List (TSym S))
    (ds : ∀ j, j ≠ i → TD S (S.arg f' j) (ts j)) :
    TD S q' ((List.ofFn (Function.update ts i u)).flatten ++ [Sum.inr ⟨q', f'⟩]) :=
  TD.op q' f' (Function.update ts i u) (fun j => by
    by_cases h : j = i
    · subst h
      rw [Function.update_self]
      exact du
    · rw [Function.update_of_ne h]
      exact ds j h)

end FullSignature

end

end LTIntRelease.LTInt.Ch2
