/- Chapter 2, Section 2.17 of the paper: "Probabilistic Witnesses".
Definition 235. The statement (Proposition 236) is in `Section17.lean`.

The alphabet, the terms with their parse trees, the strict totalization and the value of a term of
Definition 235 are the existing objects of `Chapter02/Revised/WitnessSig.lean` and
`Chapter02/Revised/Postfix.lean`. Here the texts of the language are given as a finite
probabilistic language in the sense of Definition 159. -/
import LTIntRelease.Chapter02.Revised.WitnessSig
import LTIntRelease.Chapter02.Section09.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01R Finset
noncomputable section

/-! ### Definition 235. Language of the full signature -/

/- Definition 235, items 1-3: the typed partial algebra is a signature `S : P01.Signature Q C` (the
constructors are partial operations, `none` means "undefined"); the alphabet is `P01R.LSym S`: the
names `n_a` and the symbols `σ_f` (`P01R.TSym`), the question symbols `?_s` for `s ∈ C_q ∪ {⊥_q}`
(`P01R.quesL`, `none` is `⊥_q`), the answers (`P01R.ansL`, `true` is "yes") and `EOS` (`P01R.eosL`);
the terms of type `q` and their parse trees are `P01R.TD S q`; the value of a term under the strict
totalization is `P01R.TD.val`, and `P01R.valP` for a term string; the set `𝒯_M` of terms of length at
most `M` is `P01R.termFin S M`. -/

section FullSignature
variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)

/-- Definition 235, item 4. The length bound `M ≥ 1 + max_{f ∈ F} ar(f)` of the terms of the texts
(`1 ≤ M` is the case of an empty set `F`). The algebra must have a term: a name exists if some carrier
is nonempty, and a constructor without arguments is a term of length 1 even if all carriers are empty;
otherwise `𝒯_M` is empty and a term cannot be chosen equiprobably. -/
structure FullSignatureBound where
  /-- the bound `M` on the length of a term. -/
  M : ℕ
  /-- `M ≥ 1`. -/
  one_le_M : 1 ≤ M
  /-- `M ≥ 1 + ar(f)` for every constructor `f`. -/
  arity_add_one_le : ∀ {q : Q} (f : S.Op q), S.arity f + 1 ≤ M
  /-- there is a term: some carrier is nonempty or some constructor has no arguments. -/
  nonempty_terms : (∃ q, Nonempty (C q)) ∨ ∃ (q : Q) (f : S.Op q), S.arity f = 0

variable [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

omit [DecidableEq Q] [∀ q, DecidableEq (C q)] [∀ q, DecidableEq (S.Op q)] in
theorem termFin_nonempty (Pm : FullSignatureBound S) : (termFin S Pm.M).Nonempty := by
  rcases Pm.nonempty_terms with ⟨q, ⟨a⟩⟩ | ⟨q, f, hf⟩
  · exact ⟨(q, [Sum.inl ⟨q, a⟩]),
      (mem_termFin S).mpr ⟨⟨TD.name q a⟩, by simpa using Pm.one_le_M⟩⟩
  · have hflat : (List.ofFn fun _ : Fin (S.arity f) => ([] : List (TSym S))).flatten = [] := by
      simp [List.ofFn_const]
    refine ⟨(q, (List.ofFn fun _ : Fin (S.arity f) => ([] : List (TSym S))).flatten ++
      [Sum.inr ⟨q, f⟩]), (mem_termFin S).mpr ⟨⟨TD.op q f (fun _ => [])
        (fun i => absurd i.2 (by omega))⟩, ?_⟩⟩
    rw [hflat]
    simpa using Pm.one_le_M

omit [DecidableEq Q] [∀ q, DecidableEq (S.Op q)] in
theorem muSig_pos (Pm : FullSignatureBound S) (ω : RealSig S Pm.M) : 0 < muSig S Pm.M ω := by
  have h1 : (0 : ℝ) < 1 / (termFin S Pm.M).card := by
    have := termFin_card_pos S ω.1.2
    positivity
  have h2 : (0 : ℝ) < 1 / Fintype.card (Option (C ω.1.1.1)) := by
    have : (0 : ℝ) < Fintype.card (Option (C ω.1.1.1)) := by exact_mod_cast Fintype.card_pos
    positivity
  unfold muSig ansProb
  split_ifs <;> positivity

omit [DecidableEq Q] [∀ q, DecidableEq (S.Op q)] in
theorem muSig_sum (Pm : FullSignatureBound S) : ∑ ω : RealSig S Pm.M, muSig S Pm.M ω = 1 := by
  have hpos : (0 : ℝ) < (termFin S Pm.M).card := by
    exact_mod_cast Finset.card_pos.mpr (termFin_nonempty S Pm)
  rw [Fintype.sum_sigma]
  have h1 : ∀ p : ↥(termFin S Pm.M),
      ∑ y : Option (C p.1.1) × Bool, muSig S Pm.M ⟨p, y⟩ = 1 / (termFin S Pm.M).card := by
    intro p
    rw [Fintype.sum_prod_type]
    have h2 : (0 : ℝ) < Fintype.card (Option (C p.1.1)) := by exact_mod_cast Fintype.card_pos
    have h3 : ∀ s : Option (C p.1.1), ∑ y : Bool, muSig S Pm.M ⟨p, (s, y)⟩ =
        1 / (termFin S Pm.M).card * (1 / Fintype.card (Option (C p.1.1))) := by
      intro s
      simp only [muSig]
      rw [← Finset.mul_sum, Fintype.sum_bool, ansProb_sum, mul_one]
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

variable {S}

/-- Definition 235, item 4. The texts of the language `t ?_s y EOS`, as a finite probabilistic
language in the sense of Definition 159 over the alphabet `P01R.LSym S` with the end symbol `EOS` and
the length bound `M + 3`. The realizations are the triples (term of `𝒯_M`, question, answer)
(`P01R.RealSig`); the term `t ∈ 𝒯_M` is chosen equiprobably, `s` equiprobably in `C_q ∪ {⊥_q}`, and
the answer "yes" has the probability `3/4` if `val(t) = s` and `1/4` otherwise (`P01R.muSig`). The
manifestation of a realization is its text (`P01R.textSig`). The structured content of a realization
is the type `q`, the term, the question and the answer; the language needs no pattern, so the
pattern types and the fillings are trivial. -/
def FullSignatureBound.language (Pm : FullSignatureBound S) :
    FiniteLanguage.{0, 0, 0} (LSym S) (eosL S) (Pm.M + 3)
      (Σ q : Q, List (TSym S) × Option (C q) × Bool) PUnit (fun _ => PUnit) where
  one_le := by omega
  Ω := RealSig S Pm.M
  μ := muSig S Pm.M
  μ_pos := muSig_pos S Pm
  μ_sum := muSig_sum S Pm
  Y ω := ⟨textSig S Pm.M ω, by
    have hlen := ((mem_termFin S).mp ω.1.2).2
    refine ⟨?_, ?_, ?_⟩
    · simp [textSig]
    · simp only [textSig, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega
    · simp [textSig, List.dropLast_append_of_ne_nil]⟩
  cfg ω := ⟨ω.1.1.1, ω.1.1.2, ω.2.1, ω.2.2⟩
  ptype _ := PUnit.unit
  fill _ := PUnit.unit

end FullSignature

end

end LTIntRelease.LTInt.Ch2
