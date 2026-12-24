/- Definitions of Section 2.9 of the paper: "The Law of Language and Partial Observation".
Definitions 159, 161, 163 and 165. The statement (Proposition 167) is in `Section09.lean`.

The cylinder, the continuation law and the pushforward are the existing `P01R.cyl`, `P01R.cylP`,
`P01R.contP` and `P01R.push` (`Chapter02/Revised/Law.lean`); here they are attached to the
finite probabilistic language of Definition 159. -/
import LTIntRelease.Chapter02.Revised.Law
import Mathlib

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

/-! ### Definition 159. Finite probabilistic language -/

/-- Definition 159. A text is a string `y₁ ⋯ yₙ` with `n ≤ N` in which `yₙ = EOS` and the symbol
`EOS` does not occur earlier (`n ≥ 1` follows from `yₙ = EOS`). -/
def IsText {Sym : Type u} (eos : Sym) (N : ℕ) (y : List Sym) : Prop :=
  y.getLast? = some eos ∧ y.length ≤ N ∧ eos ∉ y.dropLast

/-- Definition 159. The set `𝒯` of texts over the alphabet `Sym` with the end symbol `eos` and the
length bound `N`. -/
def Text (Sym : Type u) (eos : Sym) (N : ℕ) : Type u := {y : List Sym // IsText eos N y}

/-- Definition 159. A finite probabilistic language `(Ω, μ, Y, 𝐬)` over a finite alphabet `Sym` with the
end symbol `eos` and the length bound `N ≥ 1`.
* `Ω` is a finite set of complete labeled realizations;
* `μ` is a probability on `Ω` with `μ(ω) > 0` for all `ω`;
* `Y : Ω → 𝒯` is the manifestation, the text of a realization;
* the structured content `𝐬(ω)` consists of a configuration of Part I with a declared term graph and,
  if necessary, a world (`cfg ω`, an element of the set `Cfg` of such configurations), the type `p(ω)`
  of a distinguished occurrence of a pattern (`ptype ω`, an element of the set `PT` of types) and the
  assignment of its roles `a(ω)` (`fill ω`, an element of the set `Fill (ptype ω)` of fillings of
  this type). A language that needs no pattern takes `PT` and `Fill` trivial. -/
structure FiniteLanguage (Sym : Type u) [Fintype Sym] [DecidableEq Sym] (eos : Sym) (N : ℕ)
    (Cfg : Type w) (PT : Type w) (Fill : PT → Type w) where
  /-- the length bound is positive. -/
  one_le : 1 ≤ N
  /-- the finite set of realizations. -/
  Ω : Type v
  /-- finiteness of `Ω`. -/
  [fintypeΩ : Fintype Ω]
  /-- the probability `μ` on `Ω`. -/
  μ : Ω → ℝ
  /-- `μ(ω) > 0` for all `ω`. -/
  μ_pos : ∀ ω, 0 < μ ω
  /-- `μ` is a probability. -/
  μ_sum : ∑ ω, μ ω = 1
  /-- the manifestation `Y : Ω → 𝒯`. -/
  Y : Ω → Text Sym eos N
  /-- the configuration (with its term graph and world) of the structured content. -/
  cfg : Ω → Cfg
  /-- the type `p(ω)` of the distinguished occurrence of a pattern. -/
  ptype : Ω → PT
  /-- the assignment of roles `a(ω) ∈ 𝒜_{p(ω)}`. -/
  fill : ∀ ω, Fill (ptype ω)

attribute [instance] FiniteLanguage.fintypeΩ

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-- The text of a realization as a string. -/
def str (ω : L.Ω) : List Sym := (L.Y ω).1

/-- The structured content `𝐬(ω)` of a realization: the configuration, the type of the distinguished
occurrence and the assignment of its roles. -/
def content (ω : L.Ω) : Cfg × (Σ p : PT, Fill p) := (L.cfg ω, ⟨L.ptype ω, L.fill ω⟩)

/-- The type and the roles of the distinguished occurrence, `(p(ω), a(ω))`. -/
def occ (ω : L.Ω) : Σ p : PT, Fill p := ⟨L.ptype ω, L.fill ω⟩

/-! ### Definition 161. Cylinder, continuation law, and text context -/

/-- Definition 161. The cylinder `Ω_x`: the realizations whose text begins with the string `x`.
(The paper takes `x` without `EOS`; for a complete text `y` the cylinder is `{Y = y}`, and the
notations agree, so the cylinder is defined for every string.) -/
def cyl (x : List Sym) : Finset L.Ω := P01R.cyl L.str x

/-- Definition 161. The mass `P(x) = μ(Ω_x)` of the cylinder of the string `x`. For a complete text
this is the law of language `P(y) = μ{Y = y}` of Definition 159. -/
def P (x : List Sym) : ℝ := P01R.cylP L.μ L.str x

/-- Definition 161. The continuation law of the prefix `x`, `P_x(w) = P(xw) / P(x)`; it is defined by
the paper for `P(x) > 0`. -/
def cont (x w : List Sym) : ℝ := P01R.contP L.μ L.str x w

/-- Definition 161. A text context for a set of prefixes `X`: a string `c` with `P(xc) > 0` for all
`x ∈ X`. -/
def IsTextContext (X : Set (List Sym)) (c : List Sym) : Prop := ∀ x ∈ X, 0 < L.P (x ++ c)

/-- Definition 161. The contextual continuation law `p^c_x = P_{xc}`. -/
def ctxLaw (x c : List Sym) : List Sym → ℝ := L.cont (x ++ c)

/-- Definition 161. A family `𝒞` of text contexts is admissible for `X` if each of its elements is a text
context for `X`. -/
def IsAdmissibleFamily (X : Set (List Sym)) (𝒞 : Set (List Sym)) : Prop :=
  ∀ c ∈ 𝒞, L.IsTextContext X c

end FiniteLanguage

/-! ### Definition 163. Hierarchy of continuation observations -/

/-- Definition 163. A hierarchy of observations `C_j : 𝒲 → 𝒪_j`, `j = 0, …, k`, of a finite set `𝒲` of
continuations: `C₀` is constant, `C_k` is injective, and `C_{j-1} = g_j ∘ C_j` for some maps `g_j`
(the index `j` of the paper is `j.succ` in `Fin (k+1)`, the maps `g` are indexed by `j : Fin k`). The
paper takes for `𝒲` a set of complete continuations; the definition needs only that `𝒲` is finite. -/
structure ObsHierarchy {Sym : Type u} (W : Finset (List Sym)) (k : ℕ) where
  /-- the sets `𝒪_j` of values of the observation of level `j`. -/
  O : Fin (k + 1) → Type v
  /-- the observation `C_j` of level `j`. -/
  C : ∀ j, W → O j
  /-- the coarsening maps `g_j : 𝒪_j → 𝒪_{j-1}`. -/
  g : ∀ j : Fin k, O j.succ → O j.castSucc
  /-- `C₀` is constant. -/
  const_zero : ∀ w w', C 0 w = C 0 w'
  /-- `C_k` is injective: it observes the continuation completely. -/
  inj_last : Function.Injective (C (Fin.last k))
  /-- `C_{j-1} = g_j ∘ C_j`: each coarser observation is determined by a more detailed one. -/
  coarser : ∀ j : Fin k, C j.castSucc = g j ∘ C j.succ

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-- Definition 163. The law of level `j` of a prefix `x`: the image `(C_j)_# P_x` of the continuation law
under the observation of level `j`. -/
def levelLaw {W : Finset (List Sym)} {k : ℕ} (H : ObsHierarchy.{u, v} W k)
    [∀ j, DecidableEq (H.O j)] (x : List Sym) (j : Fin (k + 1)) : H.O j → ℝ :=
  P01R.push (H.C j) (fun w : W => L.cont x w.1)

/-! ### Definition 165. Joint distribution -/

/-- Definition 165. The mass `M_x(s) = μ(Ω_x ∩ {S = s})` of the configuration `s` at the prefix `x`, where
the joint configuration `S = F ∘ 𝐬 : Ω → 𝒮₁ × ⋯ × 𝒮_k` is determined by the content `𝐬(ω)` through
the map `F`. -/
def jointMass {k : ℕ} {J : Fin k → Type v} [∀ i, DecidableEq (J i)]
    (F : Cfg × (Σ p : PT, Fill p) → ∀ i, J i) (x : List Sym) (s : ∀ i, J i) : ℝ :=
  ∑ ω ∈ (L.cyl x).filter (fun ω => F (L.content ω) = s), L.μ ω

/-- Definition 165. The joint distribution of the prefix `x`, `R(x) = M_x / P(x)`; it is defined by the paper
for `P(x) > 0`. -/
def jointDist {k : ℕ} {J : Fin k → Type v} [∀ i, DecidableEq (J i)]
    (F : Cfg × (Σ p : PT, Fill p) → ∀ i, J i) (x : List Sym) (s : ∀ i, J i) : ℝ :=
  L.jointMass F x s / L.P x

end FiniteLanguage

/-- Definition 167 (auxiliary). A law on strings, as used for the states of a generating process: it is given by
the masses of cylinders, so `P(ε) = 1`, `P ≥ 0` and `P(xw) ≤ P(x)`. -/
def IsPrefixLaw {Sym : Type u} (P : List Sym → ℝ) : Prop :=
  P [] = 1 ∧ (∀ w, 0 ≤ P w) ∧ ∀ x w, P (x ++ w) ≤ P x

end

end LTIntRelease.LTInt.Ch2
