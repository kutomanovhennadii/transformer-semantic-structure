/- Definitions of Section 2.15 of the paper: "New Content of a Composition and Conditional
Relevance". Definitions 204, 207, 209 and 211. The statements (Propositions 206, 210, 212) are in
`Section15.lean`.

The inner product, the centered functions, the spaces `V_U`, `V_V` (as predicates `InVU`, `InVV`), the
Hoeffding--Efron--Stein decomposition and the interaction degree (`IsHES`, `IsDegree`) are the existing
declarations of `Chapter02/Revised/Contrasts.lean`; the conditional mutual information is
`P01R.cmi` of `Chapter02/Revised/Demand.lean`. Here they are assembled into the spaces of the paper. -/
import LTIntRelease.Chapter02.Section09.Definitions
import LTIntRelease.Chapter02.Section06.Definitions
import LTIntRelease.Chapter02.Section04.Definitions
import LTIntRelease.Chapter02.Revised.Contrasts
import LTIntRelease.Chapter02.Revised.Demand

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w
set_option linter.unusedSectionVars false

/-! ### Definition 204. Factor of the first constructor and the space of joint contrasts -/

/-- Definition 204 (the data). `U × V` is the finite product of the sets of values of two independently
varied groups of roles of the first constructor `f₁`, with a probability `mass` of positive masses;
`Ctx` is a finite family of contexts of the second constructor with a probability `ctxMass` of positive
masses; `factor : U × V → Cls` is the factor of the first constructor `S(u, v) = [f₁(u, v)]`, where
`Cls` is the set of the classes of the results (Theorem 137) or of the predictive factors
(Definition 182); `second : Cls → Ctx → Res` is the second constructor `F(S, c)`. The statements about
the spaces below use only `mass` and `factor`, so any map `factor` is allowed, which contains the
factor of the paper; the factor of the paper, built from the first constructor `f₁` through the classes
of Theorem 137, is `constructorFactor` below, and `FactorSetting.IsConstructorFactor` says that the
factor of a setting is this one. -/
structure FactorSetting (U V Cls Ctx Res : Type*) [Fintype U] [Fintype V] [Fintype Ctx] where
  /-- the probability `μ` on `X = U × V`. -/
  mass : U × V → ℝ
  /-- the masses are positive. -/
  mass_pos : ∀ x, 0 < mass x
  /-- `μ` is a probability. -/
  mass_sum : ∑ x, mass x = 1
  /-- the probability `ν` on the contexts. -/
  ctxMass : Ctx → ℝ
  /-- `ν(c) > 0`. -/
  ctxMass_pos : ∀ c, 0 < ctxMass c
  /-- `ν` is a probability. -/
  ctxMass_sum : ∑ c, ctxMass c = 1
  /-- the factor of the first constructor `S : X → 𝒮`. -/
  factor : U × V → Cls
  /-- the second constructor `F(S, c)` on the rectangle `𝒮 × 𝒞`. -/
  second : Cls → Ctx → Res

section Spaces
variable {U V : Type*} [Fintype U] [Fintype V]

theorem centered_zero (μ : U × V → ℝ) : Centered μ 0 := by
  simp [Centered]

theorem centered_add {μ : U × V → ℝ} {g h : U × V → ℝ} (hg : Centered μ g)
    (hh : Centered μ h) : Centered μ (g + h) := by
  unfold Centered at *
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hg, hh, add_zero]

theorem centered_smul {μ : U × V → ℝ} (c : ℝ) {g : U × V → ℝ} (hg : Centered μ g) :
    Centered μ (c • g) := by
  unfold Centered at *
  have e : ∀ x, μ x * (c • g) x = c * (μ x * g x) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [e, ← Finset.mul_sum, hg, mul_zero]

theorem ip_add_left (μ : U × V → ℝ) (a b g : U × V → ℝ) :
    ip μ (a + b) g = ip μ a g + ip μ b g := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by simp only [Pi.add_apply]; ring)

theorem ip_smul_left (μ : U × V → ℝ) (c : ℝ) (a g : U × V → ℝ) :
    ip μ (c • a) g = c * ip μ a g := by
  unfold ip
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem ip_comm (μ : U × V → ℝ) (g h : U × V → ℝ) : ip μ g h = ip μ h g := by
  unfold ip
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Definition 204. The space `L²₀(μ) = {g : X → ℝ : E_μ g = 0}` of centered functions. -/
def centeredSpace (μ : U × V → ℝ) : Submodule ℝ (U × V → ℝ) where
  carrier := {g | Centered μ g}
  add_mem' := fun {_ _} ha hb => centered_add ha hb
  zero_mem' := centered_zero μ
  smul_mem' := fun c {_} hg => centered_smul c hg

/-- Definition 204. The space `V_U` of centered functions of the first group of roles. -/
def firstRolesSpace (μ : U × V → ℝ) : Submodule ℝ (U × V → ℝ) where
  carrier := {g | InVU μ g}
  add_mem' := by
    rintro a b ⟨ha, a1, ha1⟩ ⟨hb, b1, hb1⟩
    exact ⟨centered_add ha hb, fun u => a1 u + b1 u, fun x => by simp [ha1 x, hb1 x]⟩
  zero_mem' := ⟨centered_zero μ, fun _ => 0, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha, a1, ha1⟩
    exact ⟨centered_smul c ha, fun u => c * a1 u, fun x => by simp [ha1 x]⟩

/-- Definition 204. The space `V_V` of centered functions of the second group of roles. -/
def secondRolesSpace (μ : U × V → ℝ) : Submodule ℝ (U × V → ℝ) where
  carrier := {g | InVV μ g}
  add_mem' := by
    rintro a b ⟨ha, a1, ha1⟩ ⟨hb, b1, hb1⟩
    exact ⟨centered_add ha hb, fun v => a1 v + b1 v, fun x => by simp [ha1 x, hb1 x]⟩
  zero_mem' := ⟨centered_zero μ, fun _ => 0, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha, a1, ha1⟩
    exact ⟨centered_smul c ha, fun v => c * a1 v, fun x => by simp [ha1 x]⟩

/-- The orthogonal complement of a subspace `W` for the pairing `⟨g, h⟩ = E_μ[g h]`. -/
def orthComp (μ : U × V → ℝ) (W : Submodule ℝ (U × V → ℝ)) : Submodule ℝ (U × V → ℝ) where
  carrier := {ξ | ∀ g ∈ W, ip μ ξ g = 0}
  add_mem' := by
    intro a b ha hb g hg
    rw [ip_add_left, ha g hg, hb g hg, add_zero]
  zero_mem' := by
    intro g _
    simp [ip]
  smul_mem' := by
    intro c a ha g hg
    rw [ip_smul_left, ha g hg, mul_zero]

/-- Definition 204. The space of joint contrasts `H₀ = L²₀(μ) ∩ (V_U + V_V)^⊥`. -/
def jointContrastSpace (μ : U × V → ℝ) : Submodule ℝ (U × V → ℝ) :=
  centeredSpace μ ⊓ orthComp μ (firstRolesSpace μ ⊔ secondRolesSpace μ)

/-- Definition 204. An independent contrast space is a subspace `H ⊆ L²₀(μ)` declared by the law of
language. -/
def IsContrastSpace (μ : U × V → ℝ) (H : Submodule ℝ (U × V → ℝ)) : Prop :=
  H ≤ centeredSpace μ

/-- Definition 204. The orthogonality of a subspace `H` to the functions of individual roles: `H ⊆ H₀`. -/
def OrthogonalToIndividualRoles (μ : U × V → ℝ) (H : Submodule ℝ (U × V → ℝ)) : Prop :=
  H ≤ jointContrastSpace μ

/- Definition 204 (the Hoeffding--Efron--Stein decomposition and the degree of interaction): the
decomposition `g = ∑_I g_I`, where `g_I` depends only on the roles with indices in `I` and
`E[g_I | x_J] = 0` for each `J` not containing `I`, is `P01R.IsHES`; the degree of interaction, the
largest `|I|` with `g_I ≠ 0`, is `P01R.IsDegree` (both in `Chapter02/Revised/Contrasts.lean`, with the
observation `obs I` of the roles indexed by `I`). The existence and uniqueness of the decomposition for
independent roles with a product measure is a standard fact (Hoeffding 1948; Efron and Stein 1981) and is
not proved here. -/


/-! ### Definition 207. Correlation immunity -/

/-- Definition 207. The space `L²₀(S) = {φ ∘ S : φ : 𝒮 → ℝ, E_μ[φ(S)] = 0}` of the centered functions of
the class `S(u, v)`. -/
def factorCenteredSpace {Cls : Type*} (μ : U × V → ℝ) (S : U × V → Cls) :
    Submodule ℝ (U × V → ℝ) where
  carrier := {g | ∃ φ : Cls → ℝ, (∀ x, g x = φ (S x)) ∧ ∑ x, μ x * φ (S x) = 0}
  add_mem' := by
    rintro a b ⟨φ, hφ, hs⟩ ⟨ψ, hψ, ht⟩
    refine ⟨fun s => φ s + ψ s, fun x => by simp [hφ x, hψ x], ?_⟩
    simp only [mul_add, Finset.sum_add_distrib, hs, ht, add_zero]
  zero_mem' := ⟨fun _ => 0, fun _ => rfl, by simp⟩
  smul_mem' := by
    rintro c a ⟨φ, hφ, hs⟩
    refine ⟨fun s => c * φ s, fun x => by simp [hφ x], ?_⟩
    have e : ∀ x, μ x * (c * φ (S x)) = c * (μ x * φ (S x)) := fun x => by ring
    simp only [e, ← Finset.mul_sum, hs, mul_zero]

/-- Definition 207. The factor `S` is a correlation-immune composition with respect to the two groups
of roles and the measure `μ` if `L²₀(S) ⊆ H₀`. -/
def FactorSetting.CorrelationImmune {U V Cls Ctx Res : Type*} [Fintype U] [Fintype V] [Fintype Ctx]
    (D : FactorSetting U V Cls Ctx Res) : Prop :=
  factorCenteredSpace D.mass D.factor ≤ jointContrastSpace D.mass

end Spaces

section FirstConstructor
variable {Q : Type*} {C : Q → Type*} {Y : Q → Type*}

/-- Definition 204. The factor of the first constructor `S(u, v) = [f₁(u, v)]`: the map that assigns to a
pair of roles the class of the result of the constructor `f₁` (Theorem 137). The roles of the pair `(u, v)`
give the tuple of arguments `roles (u, v)` of `f₁`, and `hdef` says that the result is defined on every
pair. -/
def constructorFactor {U V : Type*} (S : P01.Signature Q C) (O : ∀ q, C q → Y q) {q : Q}
    (f₁ : S.Op q) (roles : U × V → ∀ i, C (S.arg f₁ i)) (hdef : ∀ x, (S.run f₁ (roles x)).isSome) :
    U × V → Quotient (P01.contextEquiv_setoid S O q) :=
  fun x => classOf S O q ((S.run f₁ (roles x)).get (hdef x))

/-- Definition 204. The factor of a setting is the factor of the first constructor `f₁`. -/
def FactorSetting.IsConstructorFactor {U V Ctx Res : Type*} [Fintype U] [Fintype V] [Fintype Ctx]
    (S : P01.Signature Q C) (O : ∀ q, C q → Y q) {q : Q}
    (D : FactorSetting U V (Quotient (P01.contextEquiv_setoid S O q)) Ctx Res) (f₁ : S.Op q)
    (roles : U × V → ∀ i, C (S.arg f₁ i)) (hdef : ∀ x, (S.run f₁ (roles x)).isSome) : Prop :=
  D.factor = constructorFactor S O f₁ roles hdef

end FirstConstructor

/-! ### Definition 209. Conditional relevance of a pattern -/

/-- Definition 209 (the data). A probability on pairs consisting of a prefix and a text context,
`mass`, together with the contextual continuation law `cont x c` on the finite set `Out` of the
continuations `Y` after the prefix `x` and the context `c`; the continuation law is a law at each pair of
positive mass. The text context `C`, the continuation `Y` are the second and third coordinates of a triple
`(x, c, y)` with the weight `mass x c * cont x c y`; the patterns `S` and the observations `N` are
functions of the prefix and the context. -/
structure PrefixContextLaw (Pre Ctx Out : Type*) [Fintype Pre] [Fintype Ctx] [Fintype Out] where
  /-- the probability of a pair (prefix, context). -/
  mass : Pre → Ctx → ℝ
  /-- the masses are nonnegative. -/
  mass_nonneg : ∀ x c, 0 ≤ mass x c
  /-- `mass` is a probability. -/
  mass_sum : ∑ x, ∑ c, mass x c = 1
  /-- the contextual continuation law of the prefix `x` in the context `c`. -/
  cont : Pre → Ctx → Out → ℝ
  /-- the continuation law is nonnegative. -/
  cont_nonneg : ∀ x c y, 0 ≤ cont x c y
  /-- the continuation law is a probability at each pair of positive mass. -/
  cont_sum : ∀ x c, 0 < mass x c → ∑ y, cont x c y = 1

/-- The strings of length at most `N` form a finite set (the alphabet is finite). -/
instance instFiniteBoundedList {Sym : Type u} [Finite Sym] (N : ℕ) :
    Finite {w : List Sym // w.length ≤ N} :=
  (List.finite_length_le Sym N).to_subtype

/-- The strings of length at most `N` as a finite type (the set of the continuations of Definition 209). -/
noncomputable instance instFintypeBoundedList {Sym : Type u} [Finite Sym] (N : ℕ) :
    Fintype {w : List Sym // w.length ≤ N} :=
  Fintype.ofFinite _

/-- The joint law of `(prefix, context, continuation)`. -/
def PrefixContextLaw.joint {Pre Ctx Out : Type*} [Fintype Pre] [Fintype Ctx] [Fintype Out]
    (L : PrefixContextLaw Pre Ctx Out) : Pre × Ctx × Out → ℝ :=
  fun t => L.mass t.1 t.2.1 * L.cont t.1 t.2.1 t.2.2

/-- Definition 209. The conditional relevance `K_S = I(S; Y | N, C)` of a pattern `S` given the known
observations `N`: the conditional mutual information of the pattern and the continuation given the
observations and the context. -/
def PrefixContextLaw.relevance {Pre Ctx Out Sg Nn : Type*} [Fintype Pre] [Fintype Ctx]
    [Fintype Out] [Fintype Sg] [Fintype Nn] [DecidableEq Ctx] [DecidableEq Out] [DecidableEq Sg]
    [DecidableEq Nn] (L : PrefixContextLaw Pre Ctx Out) (S : Pre → Ctx → Sg)
    (N : Pre → Ctx → Nn) : ℝ :=
  cmi L.joint (fun t => S t.1 t.2.1) (fun t => t.2.2) (fun t => (N t.1 t.2.1, t.2.1))

section LanguageLaw
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w}

/-- A text that is a prefix of a text is equal to it (the symbol `EOS` occurs only at the end). -/
theorem IsText.eq_of_prefix {a b : List Sym} (ha : IsText eos N a) (hb : IsText eos N b)
    (hab : a <+: b) : a = b := by
  obtain ⟨t, rfl⟩ := hab
  cases t with
  | nil => simp
  | cons s t =>
    exfalso
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp ha.1
    have hmem : eos ∈ a := by rw [hys]; simp
    have hne : (s :: t) ≠ [] := List.cons_ne_nil s t
    apply hb.2.2
    rw [List.dropLast_append_of_ne_nil hne]
    exact List.mem_append_left _ hmem

/-- The part of the text of a realization after the prefix `y`, as a string of length at most `N`. -/
def FiniteLanguage.tailAfter (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (y : List Sym)
    (ω : L.Ω) : {w : List Sym // w.length ≤ N} :=
  ⟨(L.str ω).drop y.length, by
    have := (L.Y ω).2.2.1
    simp only [FiniteLanguage.str, List.length_drop]
    omega⟩

open scoped Classical in
/-- The mass of the realizations whose text begins with `y` and continues with the string `w` after it
is the mass of the cylinder of `y ++ w` if `y ++ w` is a text, and zero otherwise. -/
theorem FiniteLanguage.sum_fiber_cont (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)
    (y : List Sym) (w : {w : List Sym // w.length ≤ N}) :
    ∑ ω ∈ (L.cyl y).filter (fun ω => L.tailAfter y ω = w), L.μ ω =
      if IsText eos N (y ++ w.1) then L.P (y ++ w.1) else 0 := by
  by_cases hT : IsText eos N (y ++ w.1)
  · rw [if_pos hT]
    unfold FiniteLanguage.P P01R.cylP
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, FiniteLanguage.cyl, P01R.cyl, Finset.mem_univ, true_and,
      FiniteLanguage.tailAfter, Subtype.ext_iff]
    constructor
    · rintro ⟨hy, hw⟩
      have hs : y ++ (L.str ω).drop y.length = L.str ω := List.prefix_iff_eq_append.mp hy
      rw [hw] at hs
      exact ⟨[], by rw [List.append_nil]; exact hs⟩
    · intro hp
      have hy : y <+: L.str ω := (List.prefix_append y w.1).trans hp
      refine ⟨hy, ?_⟩
      have heq : y ++ w.1 = L.str ω := IsText.eq_of_prefix hT (L.Y ω).2 hp
      rw [← heq]
      exact List.drop_left' rfl
  · rw [if_neg hT]
    apply Finset.sum_eq_zero
    intro ω hω
    exfalso
    simp only [Finset.mem_filter, FiniteLanguage.cyl, P01R.cyl, Finset.mem_univ, true_and,
      FiniteLanguage.tailAfter, Subtype.ext_iff] at hω
    obtain ⟨hy, hw⟩ := hω
    have hs : y ++ (L.str ω).drop y.length = L.str ω := List.prefix_iff_eq_append.mp hy
    rw [hw] at hs
    exact hT (by rw [hs]; exact (L.Y ω).2)

open scoped Classical in
/-- The sum of the masses of the cylinders of the texts `y ++ w` over all continuations `w` of length at
most `N` is the mass of the cylinder of `y`. -/
theorem FiniteLanguage.sum_cont_texts (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)
    [Fintype {w : List Sym // w.length ≤ N}] (y : List Sym) :
    ∑ w : {w : List Sym // w.length ≤ N}, (if IsText eos N (y ++ w.1) then L.P (y ++ w.1) else 0) =
      L.P y := by
  classical
  have h := Finset.sum_fiberwise (L.cyl y) (L.tailAfter y) L.μ
  have hP : L.P y = ∑ ω ∈ L.cyl y, L.μ ω := rfl
  rw [hP, ← h]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← FiniteLanguage.sum_fiber_cont L y w]

open scoped Classical in
/-- Definition 209. The probability `ρ` on pairs `(x, c)` of a prefix of the finite set `X` and a text
context of the finite set `𝒞`, together with the continuation law of the language `L` after `x c`
(the continuations are the strings of length at most `N` for which `x c w` is a text), form a law
on prefixes, contexts and continuations. It is declared by `ρ`, and the pairs of positive mass `ρ` are
required to have positive mass `P(x c)` in the language. -/
def FiniteLanguage.prefixContextLaw (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)
    (X 𝒞 : Finset (List Sym)) (ρ : X → 𝒞 → ℝ) (h0 : ∀ x c, 0 ≤ ρ x c)
    (h1 : ∑ x, ∑ c, ρ x c = 1) (hpos : ∀ x c, 0 < ρ x c → 0 < L.P (x.1 ++ c.1)) :
    PrefixContextLaw X 𝒞 {w : List Sym // w.length ≤ N} where
  mass := ρ
  mass_nonneg := h0
  mass_sum := h1
  cont x c w := if IsText eos N (x.1 ++ c.1 ++ w.1) then L.ctxLaw x.1 c.1 w.1 else 0
  cont_nonneg x c w := by
    split_ifs
    · exact div_nonneg (cylP_nonneg L.str (fun ω => (L.μ_pos ω).le) _) (cylP_nonneg L.str (fun ω => (L.μ_pos ω).le) _)
    · exact le_rfl
  cont_sum x c hxc := by
    have hP := hpos x c hxc
    have h := FiniteLanguage.sum_cont_texts L (x.1 ++ c.1)
    have e : ∀ w : {w : List Sym // w.length ≤ N},
        (if IsText eos N (x.1 ++ c.1 ++ w.1) then L.ctxLaw x.1 c.1 w.1 else 0) =
          (if IsText eos N (x.1 ++ c.1 ++ w.1) then L.P (x.1 ++ c.1 ++ w.1) else 0) /
            L.P (x.1 ++ c.1) := by
      intro w
      split_ifs
      · rfl
      · simp
    simp only [e]
    rw [← Finset.sum_div, h, div_self hP.ne']

end LanguageLaw

/-! ### Definition 211. Functionally complete language -/

section Complete
variable {Q : Type*} {C : Q → Type*} {Y : Q → Type*} {A0 : ∀ q, Set (C q)} {Sym : Type u}
  [Fintype Sym] [DecidableEq Sym]
  {eos : Sym} {N : ℕ} {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}

/-- The profile of the contextual continuation laws of a string `u`: for each context `c` of positive
mass for `u` the law `p^c_u`, and `none` for the other contexts. Two strings have the same profile if
they have the same contexts of positive mass and the same continuation laws in them. -/
def FiniteLanguage.ctxProfile (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (u : List Sym) :
    List Sym → Option (List Sym → ℝ) :=
  fun c => if 0 < L.P (u ++ c) then some (L.ctxLaw u c) else none

/-- A fragment of a text of the language: a contiguous piece of the text of some realization (a text of the
language is its own fragment). -/
def FiniteLanguage.IsFragment (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (x : List Sym) :
    Prop :=
  ∃ ω : L.Ω, List.IsInfix x (L.str ω)

/-- Definition 211 (the data). A finite probabilistic language `L` realizes the objects of the
algebra with the constructors `S` (and the initial family `A0` of the term graphs): `graph` is the term
graph of a configuration (the term graph of the structured content of Definition 159, as in
Definition 196); `man q a` is the set of manifestations of the object `a` of type `q`, each a nonempty
text or a nonempty contiguous fragment of a text of the language whose term graph contains an
occurrence with the value `a` (`man_ne_nil`, `man_value`); `declared f` is the set of the declared
uses of the constructor `f`, that is, of the type-admissible tuples declared in the language;
`use f a` is the set of the declared uses of `f` on the tuple `a`, each a nonempty contiguous fragment
of a text of the language (`use_occurs`). A use contains a manifestation of each argument
(`use_args`), and a use with a defined result is a fragment of a text whose term graph contains an
occurrence formed by `f` from occurrences with the values `a i` (`use_formed`); `result f a` is the
set of the manifestations of the result in these uses (`result_in_use`: each lies inside a use);
`undefinedDeclared` says that the preservation of undefinedness is declared, so that `⊥` is a class
of results. -/
structure TextRealization {Q : Type*} {C : Q → Type*} (S : P01.Signature Q C)
    (A0 : ∀ q, Set (C q)) {Sym : Type u}
    [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w} {PT : Type w}
    {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) where
  /-- the manifestations of the objects. -/
  man : ∀ q, C q → Set (List Sym)
  /-- each object has manifestations. -/
  man_nonempty : ∀ q a, (man q a).Nonempty
  /-- a manifestation is a nonempty string. -/
  man_ne_nil : ∀ q a x, x ∈ man q a → x ≠ []
  /-- the term graph of a configuration. -/
  graph : Cfg → TermGraph S A0
  /-- a manifestation of `a` is a fragment of a text whose term graph contains an occurrence with
  the value `a`. -/
  man_value : ∀ q a x, x ∈ man q a → ∃ ω : L.Ω, List.IsInfix x (L.str ω) ∧
    ∃ v : (graph (L.cfg ω)).V q, (graph (L.cfg ω)).value v = a
  /-- the declared tuples of each constructor. -/
  declared : ∀ {q : Q} (f : S.Op q), Set (∀ i, C (S.arg f i))
  /-- the declared uses of a constructor on a tuple. -/
  use : ∀ {q : Q} (f : S.Op q), (∀ i, C (S.arg f i)) → Set (List Sym)
  /-- a use of `f` on `a` contains a manifestation of each argument. -/
  use_args : ∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (u : List Sym), u ∈ use f a →
    ∀ i, ∃ x ∈ man (S.arg f i) (a i), List.IsInfix x u
  /-- a use is a nonempty contiguous fragment of a text of the language. -/
  use_occurs : ∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (u : List Sym), u ∈ use f a →
    u ≠ [] ∧ L.IsFragment u
  /-- a use of `f` on `a` with a defined result is a fragment of a text whose term graph contains
  an occurrence formed by `f` from occurrences with the values `a i`. -/
  use_formed : ∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (u : List Sym), u ∈ use f a →
    (S.run f a).isSome → ∃ ω : L.Ω, List.IsInfix u (L.str ω) ∧
      ∃ (v : (graph (L.cfg ω)).V q) (p : ∀ i, (graph (L.cfg ω)).V (S.arg f i)),
        (graph (L.cfg ω)).formation v = some ⟨f, p⟩ ∧
          ∀ i, (graph (L.cfg ω)).value (p i) = a i
  /-- the manifestations of the result in the uses. -/
  result : ∀ {q : Q} (f : S.Op q), (∀ i, C (S.arg f i)) → Set (List Sym)
  /-- a manifestation of the result occurs in a use. -/
  result_in_use : ∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (y : List Sym), y ∈ result f a →
    ∃ u ∈ use f a, List.IsInfix y u
  /-- the preservation of undefinedness is declared. -/
  undefinedDeclared : Prop

/-- The class of the result `[f⁺(a)]` of a constructor on a tuple; `none` is the class `⊥`. -/
def resultClass (S : P01.Signature Q C) (O : ∀ q, C q → Y q) {q : Q} (f : S.Op q)
    (a : ∀ i, C (S.arg f i)) : Option (Quotient (P01.contextEquiv_setoid S O q)) :=
  (S.run f a).map (classOf S O q)

/-- The manifestations of a class `κ` of type `q`: the manifestations of the objects of the class. -/
def TextRealization.manClass {S : P01.Signature Q C}
    {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill} (R : TextRealization S A0 L)
    (O : ∀ q, C q → Y q) (q : Q) (κ : Quotient (P01.contextEquiv_setoid S O q)) :
    Set (List Sym) :=
  {x | ∃ a, classOf S O q a = κ ∧ x ∈ R.man q a}

/-- Definition 211. The language is functionally complete for the algebra if for each constructor `f`
and each declared tuple `a`:
1. there is a use of `f` of positive mass that is a fragment of a text of the language and contains a
   manifestation of each argument;
2. the class of the result `[f⁺(a)]`, including `⊥` if the preservation of undefinedness is declared,
   is determined by the continuation laws of the use in the text contexts of positive mass: two
   declared tuples whose uses of positive mass have the same profile of contextual laws have the same
   class of the result;
3. if the result `f⁺(a) = b` is defined, there are manifestations of the result, and all of them are
   manifestations of the object `b` of the same type. -/
def TextRealization.FunctionallyComplete {S : P01.Signature Q C}
    {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill} (R : TextRealization S A0 L)
    (O : ∀ q, C q → Y q) : Prop :=
  ∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)), a ∈ R.declared f →
    (∃ u ∈ R.use f a, 0 < L.P u ∧ L.IsFragment u ∧
      ∀ i, ∃ x ∈ R.man (S.arg f i) (a i), List.IsInfix x u) ∧
    (((S.run f a).isSome ∨ R.undefinedDeclared) →
      ∀ a' ∈ R.declared f, ((S.run f a').isSome ∨ R.undefinedDeclared) →
      ∀ u ∈ R.use f a, ∀ u' ∈ R.use f a', 0 < L.P u → 0 < L.P u' →
        L.ctxProfile u = L.ctxProfile u' → resultClass S O f a = resultClass S O f a') ∧
    (∀ b, S.run f a = some b → (R.result f a).Nonempty ∧ R.result f a ⊆ R.man q b)

/-- Definition 211. The structure is demanded by the language if for each pair of distinct classes of
one type there exist their manifestations `x_a`, `x_b` and a text context `c` of positive mass (for
both) with `p^c_{x_a} ≠ p^c_{x_b}`. -/
def TextRealization.DemandedBy {S : P01.Signature Q C}
    {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill} (R : TextRealization S A0 L)
    (O : ∀ q, C q → Y q) : Prop :=
  ∀ (q : Q) (κ κ' : Quotient (P01.contextEquiv_setoid S O q)), κ ≠ κ' →
    ∃ x ∈ R.manClass O q κ, ∃ x' ∈ R.manClass O q κ', ∃ c : List Sym,
      L.IsTextContext {x, x'} c ∧ L.ctxLaw x c ≠ L.ctxLaw x' c

end Complete

end

end LTIntRelease.LTInt.Ch2
