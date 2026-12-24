/- Chapter 2, Section 2.13: Prefix Probabilities and the Semantic Hierarchy.
Contains: Definition 194, Lemma 195, Definition 196, Lemma 198, Definition 199, Lemma 200, Lemma 201,
Definition 202. The definitions are in `Section13/Definitions.lean`, the helper lemmas in
`Section13/Lemmas.lean`. -/
import LTIntRelease.Chapter02.Section13.Definitions
import LTIntRelease.Chapter02.Section13.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset
noncomputable section
universe u v w

/- Definition 194: `FiniteLanguage.P` in `Section09/Definitions.lean` (the probability of a prefix,
Definition 161). -/

/-- Lemma 195. Additivity of probabilities of prefixes: for a prefix `x` without `EOS` the mass of the
cylinder is the sum over the next symbols, a continuation does not increase it, and a partition of the
cylinder into cylinders of continuations splits it additively. (The paper assumes `P(x) > 0`; the
statement does not need it, so the paper's case is an immediate instance.) -/
theorem prefix_probability_additivity {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym}
    {N : ℕ} {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (x : List Sym) (hxe : eos ∉ x) :
    -- 1. `P(x) = ∑_a P(xa)`.
    L.P x = ∑ a, L.P (x ++ [a]) ∧
    -- 2. `P(xw) ≤ P(x)` for every continuation `w`.
    (∀ w : List Sym, L.P (x ++ w) ≤ L.P x) ∧
    -- 3. A finite family `w₁, …, wₙ` of continuations whose cylinders `Ω_{x w_i}` are pairwise disjoint
    -- and cover `Ω_x` splits the mass: `P(x) = ∑ᵢ P(x wᵢ)`.
    (∀ (n : ℕ) (w : Fin n → List Sym),
      (∀ ω ∈ L.cyl x, ∃ i, ω ∈ L.cyl (x ++ w i)) →
      (∀ i j, i ≠ j → Disjoint (L.cyl (x ++ w i)) (L.cyl (x ++ w j))) →
      L.P x = ∑ i, L.P (x ++ w i)) := by
  refine ⟨?_, fun w => P01R.cylP_mono L.str L.μ_nonneg x w, ?_⟩
  · exact P01R.cylP_sum_next L.μ L.str eos (fun ω => L.str_ends ω) x hxe
  · intro n w hcov hdisj
    exact L.P_eq_sum_partition x w hcov hdisj

/- Definition 196: semantic hierarchy, accumulated unit, mass and embedding multiplicity:
`SemanticHierarchy` (the term graph is a map of the configuration, `graph (L.cfg ω)`),
`SemanticHierarchy.accUnit`, `SemanticHierarchy.mass`, `SemanticHierarchy.multiplicity` and the
conditional language on an event of positive mass `FiniteLanguage.restrict` in
`Section13/Definitions.lean`. -/

/-- Lemma 198. Addition over embedding: the mass of a unit of level `k < L` is the sum of the masses of
its upper refinements, it is at least the mass of each of them, and if all upper refinements of
positive mass have one and the same mass `c` then it is `K_k(τ) · c`. -/
theorem addition_over_embedding {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C}
    {A0 : ∀ q, Set (C q)} {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill} {T : Type*} [Fintype T] [DecidableEq T]
    {lev : ℕ} (H : SemanticHierarchy S A0 L T lev) (k : ℕ) (hk : k < lev) (τ : Fin k → T) :
    -- 1. `m_k(τ) = ∑_t m_{k+1}(τ, t)`.
    H.mass k hk.le τ = ∑ t, H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) ∧
    -- 2. `m_k(τ) ≥ m_{k+1}(τ, t)` for each `t`.
    (∀ t, H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) ≤ H.mass k hk.le τ) ∧
    -- 3. If all upper refinements of positive mass have the equal mass `c`, then
    -- `m_k(τ) = K_k(τ) · c`.
    (∀ c : ℝ, (∀ t, 0 < H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) →
        H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) = c) →
      H.mass k hk.le τ = H.multiplicity k hk τ * c) :=
  ⟨H.mass_succ_sum k hk τ, fun t => H.mass_succ_le k hk τ t,
    fun c h => H.mass_eq_multiplicity_mul k hk τ c h⟩

/- Definition 199: variants of a level of the hierarchy: `SemanticHierarchy.variants`,
`SemanticHierarchy.variantSupport`, `SemanticHierarchy.ExactlyRecognized`,
`SemanticHierarchy.RecognizedWithReliability` (and the conditional probability
`SemanticHierarchy.condOnUnit`) in `Section13/Definitions.lean`. -/

/-- Lemma 200. Narrowing of variants: lengthening the text narrows the support of the variants of each
level and updates them by Bayes' formula; passing to a higher level refines the variants multiplicatively;
an exactly recognized lower unit has at most `K_k(τ)` upper variants, all refining it. In item 1 the sum
in the denominator is over all units `τ'` (the summands of zero mass are zero, as the paper agrees). -/
theorem narrowing_of_variants {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C}
    {A0 : ∀ q, Set (C q)} {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill} {T : Type*} [Fintype T] [DecidableEq T]
    {lev : ℕ} (H : SemanticHierarchy S A0 L T lev) (x y : List Sym) (hx : 0 < L.P x)
    (hxy : 0 < L.P (x ++ y)) :
    -- 1. Narrowing by the text: for each level `k`, `Π_k(xy) ⊆ Π_k(x)` and
    -- `r^k_{xy}(τ) = r^k_x(τ) μ(Ω_{xy} | Ω_x, E_k = τ) / ∑_{τ'} r^k_x(τ') μ(Ω_{xy} | Ω_x, E_k = τ')`.
    (∀ (k : ℕ) (hk : k ≤ lev),
      H.variantSupport k hk (x ++ y) ⊆ H.variantSupport k hk x ∧
      ∀ τ : Fin k → T, H.variants k hk (x ++ y) τ =
        H.variants k hk x τ * H.condOnUnit k hk x τ (L.cyl (x ++ y)) /
          ∑ τ' : Fin k → T, H.variants k hk x τ' * H.condOnUnit k hk x τ' (L.cyl (x ++ y))) ∧
    -- 2. Narrowing by the hierarchy: for each `k < L`,
    -- `r^{k+1}_x(τ, t) = r^k_x(τ) μ(T_{k+1} = t | Ω_x, E_k = τ)` and `∑_t r^{k+1}_x(τ, t) = r^k_x(τ)`.
    (∀ (k : ℕ) (hk : k < lev) (τ : Fin k → T),
      (∀ t, H.variants (k + 1) hk x (Fin.snoc (α := fun _ => T) τ t) =
        H.variants k hk.le x τ * H.condOnUnit k hk.le x τ (H.typeEvent k hk t)) ∧
      ∑ t, H.variants (k + 1) hk x (Fin.snoc (α := fun _ => T) τ t) = H.variants k hk.le x τ) ∧
    -- 3. If the unit `τ` of level `k < L` is exactly recognized at `x`, then
    -- `Π_{k+1}(x) ⊆ {(τ, t) : m_{k+1}(τ, t) > 0}` and `|Π_{k+1}(x)| ≤ K_k(τ)`.
    (∀ (k : ℕ) (hk : k < lev) (τ : Fin k → T), H.ExactlyRecognized k hk.le x τ →
      (∀ σ ∈ H.variantSupport (k + 1) hk x, ∃ t,
        σ = Fin.snoc (α := fun _ => T) τ t ∧ 0 < H.mass (k + 1) hk σ) ∧
      (H.variantSupport (k + 1) hk x).card ≤ H.multiplicity k hk τ) := by
  refine ⟨fun k hk => ⟨H.variantSupport_mono k hk x y hx hxy, H.variants_narrow k hk x y hxy⟩,
    fun k hk τ => ⟨fun t => H.variants_succ k hk x τ t, H.variants_succ_sum k hk x τ⟩,
    fun k hk τ h => H.exactly_recognized_refines k hk x hx τ h⟩

/-- Lemma 201. The next symbol as a mixture over units: for a prefix `x` of positive mass the law of the
next symbol `p_x(a) = P(xa) / P(x)` equals `∑_τ r^k_x(τ) μ(Ω_{xa} | Ω_x, E_k = τ)` over the units
`τ ∈ Π_k(x)`, for every level `k` and every symbol `a`. (The identity does not use that `x` is free of
`EOS`, so the statement is the paper's without this condition.) -/
theorem next_symbol_mixture {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C}
    {A0 : ∀ q, Set (C q)} {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill} {T : Type*} [Fintype T] [DecidableEq T]
    {lev : ℕ} (H : SemanticHierarchy S A0 L T lev) (x : List Sym) (hx : 0 < L.P x) (k : ℕ)
    (hk : k ≤ lev) (a : Sym) :
    -- `p_x(a) = ∑_{τ ∈ Π_k(x)} r^k_x(τ) μ(Ω_{xa} | Ω_x, E_k = τ)`.
    L.P (x ++ [a]) / L.P x =
      ∑ τ ∈ H.variantSupport k hk x,
        H.variants k hk x τ * H.condOnUnit k hk x τ (L.cyl (x ++ [a])) :=
  H.next_symbol_mixture_aux k hk x hx a

/- Definition 202: the augmented terminal set and complete continuations, the interpretation
`κ_k(· | y)` of a complete string and the variants of a probability on complete continuations:
`AugmentedTerminal`, `IsCompleteContinuation`, `completeContinuations` (the finite set of the complete
continuations of a prefix, with `mem_completeContinuations`), `CompletionLaw` (a probability on it),
`SemanticHierarchy.interp` and `SemanticHierarchy.variantsOfLaw` in `Section13/Definitions.lean`. The
properties of the interpretation (a probability at every level, consistency with the truncation of units
and with `⊥`) are `SemanticHierarchy.interpretation_properties`, and the fact that for the continuation
law of the language the variants of a law of complete continuations are the variants of Definition 199 is
`SemanticHierarchy.variants_of_language_law`. The law `P_x` of the language is a value of the law `Q`:
`FiniteLanguage.completionLaw` builds from a prefix `x` of positive mass the `CompletionLaw`
`w ↦ P(x w) / P(x)` (`FiniteLanguage.sum_cont_completeContinuations` is its normalization), and
`SemanticHierarchy.variantsOfLaw_completionLaw` says that its variants of every level are the variants
`r^k_x` of Definition 199, with the value `0` at `⊥`. These results are in `Section13/Lemmas.lean`. -/

end

end LTIntRelease.LTInt.Ch2
