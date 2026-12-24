/- Definitions of Section 2.13 of the paper: "Prefix Probabilities and the Semantic Hierarchy".
Definitions 194, 196, 199, 202. The statements (Lemmas 195, 198, 200, 201) are in `Section13.lean`.

The probability of a prefix is `FiniteLanguage.P` of `Section09/Definitions.lean` (Definition 161), and
the term graph is `TermGraph` of `Section04/Definitions.lean`; the probabilities of types given a
prefix are the existing `P01R.typeMass`, `P01R.postType` and `P01R.condLaw`. -/
import LTIntRelease.Chapter02.Section09.Definitions
import LTIntRelease.Chapter02.Section04.Definitions
import LTIntRelease.Chapter02.Revised.Ladder

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-- Equality of realizations is decidable (classically); this instance is used in the finite sums over
subsets of `Ω`. -/
instance instDecidableEqΩ : DecidableEq L.Ω := Classical.decEq _

/-- The law of language of a string, `P(y) = μ{Y = y}`, the mass of the realizations whose text is `y`
(Definition 159). -/
def textMass (y : List Sym) : ℝ := ∑ ω ∈ univ.filter (fun ω => L.str ω = y), L.μ ω

/-- Definition 196 (the conditional language). The language `L` conditioned on an event `B` of positive
mass: the realizations of the event with the masses divided by the mass of the event, and the same
texts and structured contents. -/
def restrict (B : Finset L.Ω) (hB : 0 < ∑ ω ∈ B, L.μ ω) :
    FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill where
  one_le := L.one_le
  Ω := {ω // ω ∈ B}
  fintypeΩ := inferInstance
  μ ω := L.μ ω.1 / ∑ ω' ∈ B, L.μ ω'
  μ_pos ω := div_pos (L.μ_pos ω.1) hB
  μ_sum := by
    rw [← Finset.sum_div, Finset.sum_coe_sort B L.μ]
    exact div_self hB.ne'
  Y ω := L.Y ω.1
  cfg ω := L.cfg ω.1
  ptype ω := L.ptype ω.1
  fill ω := L.fill ω.1

end FiniteLanguage

/-! ### Definition 194. Probability of a prefix -/

/- Definition 194: `FiniteLanguage.P` in `Section09/Definitions.lean`, the mass `μ(Ω_x)` of the cylinder
of the prefix `x` (Definition 161); the prefix is a string without `EOS` (the empty prefix is
admitted). -/

/-! ### Definition 196. Semantic hierarchy and embedding multiplicity -/

/-- Definition 196 (the chain). In each realization `ω` a chain of occurrences
`v₁(ω) ≺ ⋯ ≺ v_L(ω)` of the term graph of the realization, in which each preceding occurrence is a
constituent of the next one, directly or through intermediate nodes (a nonempty path of edges); `lev`
is the number `L` of levels. `typeOf` assigns to an occurrence its type `T`, including, if necessary,
the class of content, from a set `T` of types; the level `k` of the paper is the position `k - 1`. The
term graph of a realization is determined by its configuration: the map `graph` assigns a term graph to
each configuration, and the graph of the realization `ω` is `graph (L.cfg ω)`. -/
structure SemanticHierarchy {Q : Type*} {C : Q → Type*} (S : P01.Signature Q C)
    (A0 : ∀ q, Set (C q)) {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (T : Type*) (lev : ℕ) where
  /-- the term graph of each configuration. -/
  graph : Cfg → TermGraph S A0
  /-- the occurrence `v_k(ω)` of each level, in the graph of the configuration of `ω`. -/
  occ : ∀ ω, Fin lev → Σ q, (graph (L.cfg ω)).V q
  /-- each occurrence is a constituent of the occurrence of the next level. -/
  constituent : ∀ ω (i j : Fin lev), i.val + 1 = j.val →
    Relation.TransGen (graph (L.cfg ω)).edge (occ ω i) (occ ω j)
  /-- the type of an occurrence. -/
  typeOf : ∀ ω, (Σ q, (graph (L.cfg ω)).V q) → T

namespace SemanticHierarchy
variable {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C} {A0 : ∀ q, Set (C q)}
  {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill}
  {T : Type*} {lev : ℕ} (H : SemanticHierarchy S A0 L T lev)

/-- Definition 196. The type `T_k` of the occurrence of a level in the realization `ω`. -/
def typeAt (ω : L.Ω) (i : Fin lev) : T := H.typeOf ω (H.occ ω i)

/-- Definition 196. The accumulated unit `E_k = (T₁, …, T_k)` of level `k ≤ L`. -/
def accUnit (k : ℕ) (hk : k ≤ lev) (ω : L.Ω) : Fin k → T :=
  fun i => H.typeAt ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Definition 196. The mass `m_k(τ) = μ{E_k = τ}` of the unit `τ`. -/
def mass [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (τ : Fin k → T) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => H.accUnit k hk ω = τ), L.μ ω

/-- Definition 196. The embedding multiplicity `K_k(τ) = #{t : m_{k+1}(τ, t) > 0}` of the unit `τ`
(`k < L`), where `(τ, t)` is the upper refinement of `τ` by the type `t` (`Fin.snoc τ t`). -/
def multiplicity [Fintype T] [DecidableEq T] (k : ℕ) (hk : k < lev) (τ : Fin k → T) : ℕ :=
  (univ.filter (fun t : T => 0 < H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t))).card

/-- Definition 196. The event `{T_{k+1} = t}` that the occurrence of level `k + 1` has the type `t`. -/
def typeEvent [DecidableEq T] (k : ℕ) (hk : k < lev) (t : T) : Finset L.Ω :=
  univ.filter (fun ω => H.typeAt ω ⟨k, hk⟩ = t)

/-! ### Definition 199. Variants of a level of the hierarchy -/

/-- Definition 199. The probability `r^k_x(τ) = μ(E_k = τ | Ω_x)` of the unit `τ` at the prefix `x`
(the paper takes `P(x) > 0`). -/
def variants [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (x : List Sym) (τ : Fin k → T) : ℝ :=
  P01R.postType L.μ L.str (H.accUnit k hk) x τ

/-- Definition 199. The support `Π_k(x) = {τ : r^k_x(τ) > 0}` of the variants of level `k`. -/
def variantSupport [Fintype T] [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (x : List Sym) :
    Finset (Fin k → T) :=
  univ.filter (fun τ => 0 < H.variants k hk x τ)

/-- Definition 199. The unit `τ` is exactly recognized at the prefix `x` if `Π_k(x) = {τ}`. -/
def ExactlyRecognized [Fintype T] [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (x : List Sym)
    (τ : Fin k → T) : Prop :=
  H.variantSupport k hk x = {τ}

/-- Definition 199. The unit `τ` is recognized with reliability `1 - ε` at the prefix `x` if
`r^k_x(τ) ≥ 1 - ε`. -/
def RecognizedWithReliability [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (x : List Sym)
    (τ : Fin k → T) (ε : ℝ) : Prop :=
  1 - ε ≤ H.variants k hk x τ

/-- The conditional probability `μ(E | Ω_x, E_k = τ)` of an event `E` given the prefix `x` and the unit
`τ` (zero if `r^k_x(τ) = 0`, as in the convention of Lemma 200). -/
def condOnUnit [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (x : List Sym) (τ : Fin k → T)
    (E : Finset L.Ω) : ℝ :=
  P01R.condLaw L.μ L.str (H.accUnit k hk) x τ E

/-! ### Definition 202. Interpretation of a complete string -/

end SemanticHierarchy

/-- Definition 202. The augmented terminal set `𝒯† = 𝒯 ∪ {y ∈ Σ^N : y does not contain EOS}`: the texts
of the language and the strings of length `N` without `EOS` (a stop at the horizon). -/
def AugmentedTerminal {Sym : Type u} (eos : Sym) (N : ℕ) : Set (List Sym) :=
  {y | IsText eos N y ∨ (y.length = N ∧ eos ∉ y)}

/-- Definition 202. A complete continuation `w` of a prefix `x`: `x w ∈ 𝒯†`. -/
def IsCompleteContinuation {Sym : Type u} (eos : Sym) (N : ℕ) (x w : List Sym) : Prop :=
  x ++ w ∈ AugmentedTerminal eos N

namespace SemanticHierarchy
variable {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C} {A0 : ∀ q, Set (C q)}
  {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill}
  {T : Type*} {lev : ℕ} (H : SemanticHierarchy S A0 L T lev)

/-- Definition 202. The interpretation `κ_k(· | y)` of a complete string `y` at level `k`: a probability
on the units of level `k` augmented by the value `⊥ = none` ("outside the language"). For `P(y) > 0` it
is `κ_k(τ | y) = μ(E_k = τ | Y = y)` and `κ_k(⊥ | y) = 0`; for `P(y) = 0` it is `κ_k(⊥ | y) = 1` and
`κ_k(τ | y) = 0`. -/
def interp [DecidableEq T] (k : ℕ) (hk : k ≤ lev) (y : List Sym) (s : Option (Fin k → T)) : ℝ :=
  if L.textMass y = 0 then (if s = none then 1 else 0)
  else (∑ ω ∈ univ.filter (fun ω => L.str ω = y ∧ some (H.accUnit k hk ω) = s), L.μ ω) /
    L.textMass y

end SemanticHierarchy

/-- Definition 202. The finite set of complete continuations of a prefix `x`: the strings `w` with
`x w ∈ 𝒯†`; their length does not exceed `N`, and the alphabet is finite. -/
def completeContinuations {Sym : Type u} [Fintype Sym] (eos : Sym) (N : ℕ) (x : List Sym) :
    Finset (List Sym) := by
  classical
  exact (List.finite_length_le Sym N).toFinset.filter (fun w => IsCompleteContinuation eos N x w)

/-- A string is a complete continuation of `x` if and only if it belongs to the finite set
`completeContinuations`. -/
theorem mem_completeContinuations {Sym : Type u} [Fintype Sym] {eos : Sym} {N : ℕ} {x w : List Sym} :
    w ∈ completeContinuations eos N x ↔ IsCompleteContinuation eos N x w := by
  classical
  unfold completeContinuations
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hl : (x ++ w).length ≤ N := by
      rcases h with h | h
      · exact h.2.1
      · exact h.1.le
    rw [List.length_append] at hl
    omega

/-- Definition 202. A probability `Q` on the finite set of complete continuations of a prefix `x`. -/
structure CompletionLaw {Sym : Type u} [Fintype Sym] (eos : Sym) (N : ℕ) (x : List Sym) where
  /-- the mass of a complete continuation. -/
  law : List Sym → ℝ
  /-- the masses are nonnegative. -/
  nonneg : ∀ w, 0 ≤ law w
  /-- `Q` is a probability on the complete continuations. -/
  sum_one : ∑ w ∈ completeContinuations eos N x, law w = 1

namespace SemanticHierarchy
variable {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C} {A0 : ∀ q, Set (C q)}
  {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill}
  {T : Type*} {lev : ℕ} (H : SemanticHierarchy S A0 L T lev)

/-- Definition 202. The variants of level `k` of a probability `Q` on the complete continuations of a
prefix `x`, given by the same interpretation:
`r_x^{Q,k}(s) = ∑_w Q(w) κ_k(s | x w)`, with `s` ranging over the units and `⊥`. -/
def variantsOfLaw [DecidableEq T] {x : List Sym} (Q : CompletionLaw eos N x) (k : ℕ)
    (hk : k ≤ lev) (s : Option (Fin k → T)) : ℝ :=
  ∑ w ∈ completeContinuations eos N x, Q.law w * H.interp k hk (x ++ w) s

end SemanticHierarchy

end

end LTIntRelease.LTInt.Ch2
