/- Definitions of Section 1.3 "Consistent Transformations and Symmetries" of the paper.
Numbered definitions: 22, 24, 25, 26, 27, 29, 31, 34, 40, 41, 43.
The statements are in `Section03.lean`. -/
import Mathlib
import LTIntRelease.Chapter01.Section01.Definitions
import LTIntRelease.Chapter01.Section02.Definitions
import LTIntRelease.Support.LTabs.A01.Spaces
import LTIntRelease.Support.LTabs.A01.Algebra
import LTIntRelease.Support.LTabs.A02.Coordinates
import LTIntRelease.Support.LTabs.A02.Reparam
import LTIntRelease.Support.LTabs.A02.Norms
import LTIntRelease.Support.LTabs.A08.Core
import LTIntRelease.Support.LTabs.A08.Fiber

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
open scoped Topology Manifold
noncomputable section

/-! ### Definition 22. Consistent change of internal coordinates -/

section ConsistentChange
variable {Θ : Type*} {X X' : ℕ → Type*}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]
  [∀ l, AddCommGroup (X' l)] [∀ l, Module ℝ (X' l)]

/-- Definition 22. The transformed computation step
`F'_ℓ(x'; θ) = C_{ℓ+1} F_ℓ(C_ℓ⁻¹ x'; θ)`. The linear isomorphisms `C_ℓ : X_ℓ → X'_ℓ` are the
data of the change of coordinates; they do not depend on the state or on the parameters. -/
def changedStep (C : ∀ l, X l ≃ₗ[ℝ] X' l) (F : A01.ParamStep X Θ) : A01.ParamStep X' Θ :=
  fun l z => C (l + 1) (F l ((C l).symm z.1, z.2))

/-- Definition 22. The transformed domain of admissible pairs
`U'_ℓ = {(C_ℓ x, θ) : (x, θ) ∈ U_ℓ}`. -/
def changedDomain (C : ∀ l, X l ≃ₗ[ℝ] X' l) (U : ∀ l, Set (X l × Θ)) : ∀ l, Set (X' l × Θ) :=
  fun l => (fun z => (C l z.1, z.2)) '' U l

end ConsistentChange

/-! ### Definition 24. Two-sided causal change of coordinates -/

/- Definition 24: `A02.BiCausal` (a map and its inverse are causal for the full prefix
dependence) and `A02.PrefixCompatible` (the equality `R' C_{ℓ,n} = C_{ℓ,m} R` for
`1 ≤ m ≤ n ≤ C_σ`) in `Support/LTabs/A02/Coordinates.lean`. -/

/-! ### Definition 25. Continuous reparameterization -/

section Reparameterization
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']
variable {X X' : ℕ → Type*}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]
  [∀ l, AddCommGroup (X' l)] [∀ l, Module ℝ (X' l)]

/- Definition 25: `A02.Reparam P P'` in `Support/LTabs/A02/Reparam.lean` is a `C¹`-diffeomorphism
`g = forward : V → V'` between the open domains `V = source` and `V' = target`, with the inverse
`backward`. -/

/-- Definition 25. The joint transformation of the state and the parameters:
`F'_ℓ(x'; θ') = C_{ℓ+1} F_ℓ(C_ℓ⁻¹ x'; g⁻¹(θ'))`. The same `g` is applied to all steps. -/
def reparamStep (C : ∀ l, X l ≃ₗ[ℝ] X' l) (r : A02.Reparam P P') (F : A01.ParamStep X P) :
    A01.ParamStep X' P' :=
  fun l z => C (l + 1) (F l ((C l).symm z.1, r.backward z.2))

/-- Definition 25. The transported domain of the step `U'_ℓ = (C_ℓ × g)(U_ℓ)`. -/
def reparamDomain (C : ∀ l, X l ≃ₗ[ℝ] X' l) (r : A02.Reparam P P')
    (U : ∀ l, Set (X l × P)) : ∀ l, Set (X' l × P') :=
  fun l => (fun z => (C l z.1, r.forward z.2)) '' U l

/-- Definition 25. The domains of the steps lie over the original admissible domain of
parameters: `U_ℓ ⊆ X_ℓ × V`, where `V = r.source`. -/
def DomainOver (V : Set P) (U : ∀ l, Set (X l × P)) : Prop :=
  ∀ l, ∀ z ∈ U l, z.2 ∈ V

end Reparameterization

/-! ### Definition 26. Transported norm and distance -/

section Transported
variable {X X' P P' : Type*}

/-- Definition 26. The transported norm `‖x'‖_{X',C} = ‖C⁻¹ x'‖_X` for an isomorphism `C : X → X'`
and a given norm on `X`. -/
def transportedNormFn [Norm X] (C : X ≃ X') (x' : X') : ℝ := ‖C.symm x'‖

/-- Definition 26. The transported distance `d_{X',C}(u', v') = d_X(C⁻¹ u', C⁻¹ v')` for an
arbitrary metric `d_X` on `X`, given as a function of two arguments. -/
def transportedDistance (d : X → X → ℝ) (C : X ≃ X') (u' v' : X') : ℝ :=
  d (C.symm u') (C.symm v')

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- Definition 26. The metric `d_V` on the domain of parameters `V` transported to `V'` by the
reparameterization `g`: `d_{V'}(ψ, φ) = d_V(g⁻¹(ψ), g⁻¹(φ))`. -/
def reparamDistance (d : P → P → ℝ) (r : A02.Reparam P P') (ψ φ : P') : ℝ :=
  d (r.backward ψ) (r.backward φ)

end Transported

/-! ### Definition 27. Observation and symmetry -/

section ObservationSymmetry
variable {Inp Θ : Type*} {Y : Inp → Type*}

/-- Definition 27. The observation `F(θ) = (f_x(θ))_{x ∈ 𝒳}` of the family `f_x : Θ → Y_x` over
the declared domain of inputs `𝒳`. -/
def observation (f : ∀ x : Inp, Θ → Y x) : Θ → ∀ x, Y x := fun θ x => f x θ

/-- Definition 27. A symmetry with respect to `F`: a bijection `g : Θ → Θ` with
`F(gθ) = F(θ)`. Admissibility of `g` (preservation of the profile, the types, the shared
parameters, the fixed components and the domain of comparison) is expressed by taking the type `Θ`
to be the set of admissible parameters of the fixed profile. -/
def IsSymmetry (f : ∀ x : Inp, Θ → Y x) (g : Θ ≃ Θ) : Prop :=
  A08.Preserves (observation f) g

/-- Definition 27. A group action of `G` on `Θ` (`MulAction`: `eθ = θ`, `(gh)θ = g(hθ)`) *preserves*
the observation `F` if each `g ∈ G` acts as a symmetry with respect to `F`. -/
def ActionPreserves (G : Type*) [Group G] [MulAction G Θ] (f : ∀ x : Inp, Θ → Y x) : Prop :=
  ∀ g : G, IsSymmetry f (MulAction.toPermHom G Θ g)

end ObservationSymmetry

/-! ### Definition 29. Orbit, stabilizer, and fiber of the observation -/

section OrbitFiber
variable {Inp Θ : Type*} {Y : Inp → Type*} (G : Type*) [Group G] [MulAction G Θ]

/-- Definition 29. The orbit `𝒪_θ = {gθ : g ∈ G}`. -/
def orbitSet (θ : Θ) : Set Θ := {η | ∃ g : G, g • θ = η}

/-- Definition 29. The stabilizer `G_θ = {g ∈ G : gθ = θ}`. -/
def stabilizerSet (θ : Θ) : Set G := {g | g • θ = θ}

/-- Definition 29. The fiber of the observation `𝓕_θ = {η ∈ Θ : F(η) = F(θ)}`. -/
def fiberSet (f : ∀ x : Inp, Θ → Y x) (θ : Θ) : Set Θ :=
  {η | observation f η = observation f θ}

end OrbitFiber

/-! ### Definition 31. Neutral and orbital directions -/

section NeutralOrbital
variable {Inp : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Inp → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, NormedSpace ℝ (Y x)]

/-- Definition 31. The space of neutral directions at `θ`:
`K_θ = ⋂_{x ∈ 𝒳} ker Df_x(θ)`. The parameter space is the real normed space `E` (the paper's
`ℝ^m` is a particular case), `f x` is differentiable at `θ`. -/
def neutralDirections (f : ∀ x : Inp, E → Y x) (θ : E) : Submodule ℝ E :=
  A08.jointKernel (fun x => (fderiv ℝ (f x) θ).toLinearMap)

variable {Θ : Set E} (G : Type*) [Group G] [MulAction G Θ]

/-- Definition 31. The orbit map `g ↦ gθ` of a group acting on the open set `Θ ⊆ E` of
parameters, with values in `E`. -/
def orbitMap (θ : Θ) : G → E := fun g => ((g • θ : Θ) : E)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  (I : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]

/-- Definition 31. The space of orbital directions of a group `G` with a differentiable
structure `I` (in the paper a finite-dimensional Lie group with a `C¹` action):
`L_θ = im D_e(g ↦ gθ)`, where `D_e` is the derivative at the identity of the group. -/
def orbitalDirections (θ : Θ) : Submodule ℝ E :=
  LinearMap.range (mfderiv I 𝓘(ℝ, E) (orbitMap G θ) (1 : G)).toLinearMap

/-- Definition 31. A declared differentiable curve of the orbit through `θ`: a curve `γ` with
`γ(0) = θ` whose points near `0` lie in the orbit `𝒪_θ` and which is differentiable at `0`. -/
def IsOrbitCurve (θ : Θ) (γ : ℝ → E) : Prop :=
  γ 0 = (θ : E) ∧ (∀ᶠ t in 𝓝 (0 : ℝ), ∃ g : G, γ t = ((g • θ : Θ) : E)) ∧
    DifferentiableAt ℝ γ 0

/-- Definition 31. Without a smooth group: the space of orbital directions is the linear span of
the velocities `γ'(0)` of the declared differentiable curves `γ ∈ 𝒞` of the orbit. -/
def curveDirections (𝒞 : Set (ℝ → E)) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ γ ∈ 𝒞, v = deriv γ 0}

end NeutralOrbital

/-! ### Definition 34. Three kinds of agreement of computations

The spaces of the boundaries are families `X l`, `X' l` indexed by all natural numbers, and the changes
of coordinates `C l` are given for all `l`. Only the boundaries `l ≤ L` (and, in the causal relations,
the lengths `0 < n ≤ C_σ`) belong to the computations. The spaces with other indices are fillers without
meaning: they are chosen isomorphic to each other, for example equal to the spaces of the boundary
`L` in both computations, as `Division.StateSpace` of Definition 3 does. -/

section Agreement
variable {A Z : Type*}

/-- Definition 34, the observation of a computation: the value of the output readout
`H` at the output boundary `L` of the run from the input `a` with the parameters `p`;
`E` is the input map. -/
def computationOutput {X : ℕ → Type*} {P : Type*} (L : ℕ) (F : A01.ParamStep X P)
    (E : A → P → X 0) (H : X L × P → Z) (p : P) (a : A) : Z :=
  H (A01.runOn F L (E a p, p))

section Coordinate
variable {P P' : Type*} {X X' : ℕ → Type*}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]
  [∀ l, AddCommGroup (X' l)] [∀ l, Module ℝ (X' l)]

/-- Definition 34, coordinate agreement of individual instances: the changes of coordinates `C`
and a fixed pair of parameters `(p, p')` make the steps, the input map and the output readout
agree on the declared domains. The steps are `F` with the domain `U` and `F'` with the domain `U'`,
the input maps `E`, `E'` and the readouts `H`, `H'` with the declared domains `UH`, `UH'` of the
output boundary; `S` is the declared set of external inputs and `L` the number of steps. The
domains correspond to each other, and the readouts agree on the whole declared domain. -/
def CoordinateAgreementInstances {Z : Type*} (L : ℕ) (S : Set A) (C : ∀ l, X l ≃ₗ[ℝ] X' l)
    (p : P) (p' : P') (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (F' : A01.ParamStep X' P') (U' : ∀ l, Set (X' l × P'))
    (E : A → P → X 0) (E' : A → P' → X' 0) (H : X L × P → Z) (H' : X' L × P' → Z)
    (UH : Set (X L × P)) (UH' : Set (X' L × P')) : Prop :=
  (∀ l < L, ∀ x, (C l x, p') ∈ U' l ↔ (x, p) ∈ U l) ∧
  (∀ l < L, ∀ x, (x, p) ∈ U l → F' l (C l x, p') = C (l + 1) (F l (x, p))) ∧
  (∀ a ∈ S, E' a p' = C 0 (E a p)) ∧
  (∀ x, (C L x, p') ∈ UH' ↔ (x, p) ∈ UH) ∧
  (∀ x, (x, p) ∈ UH → H' (C L x, p') = H (x, p))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- Definition 34, coordinate agreement of parameterized families: changes of coordinates `C` and a
reparameterization `r` (Definition 25) such that the domain and the step of the second computation
are the transported ones, `U'_ℓ = (C_ℓ × g)(U_ℓ)` and `F'_ℓ = C_{ℓ+1} F_ℓ (C_ℓ⁻¹, g⁻¹)`, the
input map of the second computation is the transported one, and the readouts agree on the declared
domains: the domain `UH'` of the readout of the second computation is the transported domain `UH`
of the first one, `UH' = (C_L × g)(UH)`, and `H'(C_L x, g p) = H(x, p)` on `UH`. -/
def CoordinateAgreementFamilies {Z : Type*} (L : ℕ) (S : Set A) (C : ∀ l, X l ≃ₗ[ℝ] X' l)
    (r : A02.Reparam P P') (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (F' : A01.ParamStep X' P') (U' : ∀ l, Set (X' l × P'))
    (E : A → P → X 0) (E' : A → P' → X' 0) (H : X L × P → Z) (H' : X' L × P' → Z)
    (UH : Set (X L × P)) (UH' : Set (X' L × P')) : Prop :=
  (∀ l < L, ∀ z ∈ U l, z.2 ∈ r.source) ∧
  (∀ l < L, U' l = reparamDomain C r U l) ∧
  (∀ l < L, ∀ z ∈ U' l, F' l z = reparamStep C r F l z) ∧
  (∀ a ∈ S, ∀ p ∈ r.source, E' a (r.forward p) = C 0 (E a p)) ∧
  (∀ z ∈ UH, z.2 ∈ r.source) ∧
  (UH' = (fun z => (C L z.1, r.forward z.2)) '' UH) ∧
  (∀ z ∈ UH, H' (C L z.1, r.forward z.2) = H z)

/-- Definition 34, the relation of coordinate agreement of parameterized families: there exist
changes of coordinates `C` and a reparameterization `r` that make the two computations agree. -/
def CoordinatesAgreeFamilies {Z : Type*} (L : ℕ) (S : Set A)
    (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (F' : A01.ParamStep X' P') (U' : ∀ l, Set (X' l × P'))
    (E : A → P → X 0) (E' : A → P' → X' 0) (H : X L × P → Z) (H' : X' L × P' → Z)
    (UH : Set (X L × P)) (UH' : Set (X' L × P')) : Prop :=
  ∃ (C : ∀ l, X l ≃ₗ[ℝ] X' l) (r : A02.Reparam P P'),
    CoordinateAgreementFamilies L S C r F U F' U' E E' H H' UH UH'

end Coordinate

section CoordinateInstances
variable {P P' : Type*} {X X' : ℕ → Type*}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]
  [∀ l, AddCommGroup (X' l)] [∀ l, Module ℝ (X' l)]

/-- Definition 34, the relation of coordinate agreement of individual instances with the fixed
parameters `(p, p')`: there exist changes of coordinates `C` that make the two instances agree. -/
def CoordinatesAgreeInstances {Z : Type*} (L : ℕ) (S : Set A) (p : P) (p' : P')
    (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (F' : A01.ParamStep X' P') (U' : ∀ l, Set (X' l × P'))
    (E : A → P → X 0) (E' : A → P' → X' 0) (H : X L × P → Z) (H' : X' L × P' → Z)
    (UH : Set (X L × P)) (UH' : Set (X' L × P')) : Prop :=
  ∃ C : ∀ l, X l ≃ₗ[ℝ] X' l, CoordinateAgreementInstances L S C p p' F U F' U' E E' H H' UH UH'

end CoordinateInstances

section Causal
variable {P P' : Type*}
variable {Ex Ex' : ℕ → ℕ → Type*}
  [∀ l i, AddCommGroup (Ex l i)] [∀ l i, Module ℝ (Ex l i)]
  [∀ l i, AddCommGroup (Ex' l i)] [∀ l i, Module ℝ (Ex' l i)]

/-- Definition 34, causal agreement of individual instances with the fixed parameters `(p, p')`:
a coordinate agreement of the instances for every length `0 < n ≤ C_σ` (here `cap`), whose changes
of coordinates `C_{ℓ,n}`, `ℓ ≤ L`, also satisfy the conditions of Definition 24: they are two-sided
causal and prefix consistent. -/
def CausalAgreementInstances {Z : Type*} (cap L : ℕ) (S : ℕ → Set A)
    (C : ∀ l n, A01.FamilyState (Ex l) n ≃ₗ[ℝ] A01.FamilyState (Ex' l) n)
    (p : P) (p' : P')
    (F : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex l) n) P)
    (U : ∀ n l, Set (A01.FamilyState (Ex l) n × P))
    (F' : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex' l) n) P')
    (U' : ∀ n l, Set (A01.FamilyState (Ex' l) n × P'))
    (E : ∀ n, A → P → A01.FamilyState (Ex 0) n) (E' : ∀ n, A → P' → A01.FamilyState (Ex' 0) n)
    (H : ∀ n, A01.FamilyState (Ex L) n × P → Z) (H' : ∀ n, A01.FamilyState (Ex' L) n × P' → Z)
    (UH : ∀ n, Set (A01.FamilyState (Ex L) n × P))
    (UH' : ∀ n, Set (A01.FamilyState (Ex' L) n × P')) : Prop :=
  (∀ n, 0 < n → n ≤ cap →
    CoordinateAgreementInstances L (S n) (fun l => C l n) p p' (F n) (U n) (F' n) (U' n)
      (E n) (E' n) (H n) (H' n) (UH n) (UH' n)) ∧
  (∀ l ≤ L, ∀ n, 0 < n → n ≤ cap → A02.BiCausal (C l n).toEquiv) ∧
  (∀ l ≤ L, A02.PrefixCompatible cap (fun n => (C l n).toEquiv))

/-- Definition 34, the relation of causal agreement of individual instances: there exist changes of
coordinates `C_{ℓ,n}` that give a causal agreement of the instances. -/
def CausallyAgreeInstances {Z : Type*} (cap L : ℕ) (S : ℕ → Set A) (p : P) (p' : P')
    (F : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex l) n) P)
    (U : ∀ n l, Set (A01.FamilyState (Ex l) n × P))
    (F' : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex' l) n) P')
    (U' : ∀ n l, Set (A01.FamilyState (Ex' l) n × P'))
    (E : ∀ n, A → P → A01.FamilyState (Ex 0) n) (E' : ∀ n, A → P' → A01.FamilyState (Ex' 0) n)
    (H : ∀ n, A01.FamilyState (Ex L) n × P → Z) (H' : ∀ n, A01.FamilyState (Ex' L) n × P' → Z)
    (UH : ∀ n, Set (A01.FamilyState (Ex L) n × P))
    (UH' : ∀ n, Set (A01.FamilyState (Ex' L) n × P')) : Prop :=
  ∃ C : ∀ l n, A01.FamilyState (Ex l) n ≃ₗ[ℝ] A01.FamilyState (Ex' l) n,
    CausalAgreementInstances cap L S C p p' F U F' U' E E' H H' UH UH'

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- Definition 34, causal agreement of parameterized families: a coordinate agreement of the
families for every length `0 < n ≤ C_σ` (here `cap`), whose changes of coordinates `C_{ℓ,n}`,
`ℓ ≤ L`, also satisfy the conditions of Definition 24: they are two-sided causal and prefix
consistent. Only the boundaries `ℓ ≤ L` and the lengths `n ≤ cap` of the computation are
constrained. -/
def CausalAgreement {Z : Type*} (cap L : ℕ) (S : ℕ → Set A)
    (C : ∀ l n, A01.FamilyState (Ex l) n ≃ₗ[ℝ] A01.FamilyState (Ex' l) n)
    (r : A02.Reparam P P')
    (F : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex l) n) P)
    (U : ∀ n l, Set (A01.FamilyState (Ex l) n × P))
    (F' : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex' l) n) P')
    (U' : ∀ n l, Set (A01.FamilyState (Ex' l) n × P'))
    (E : ∀ n, A → P → A01.FamilyState (Ex 0) n) (E' : ∀ n, A → P' → A01.FamilyState (Ex' 0) n)
    (H : ∀ n, A01.FamilyState (Ex L) n × P → Z) (H' : ∀ n, A01.FamilyState (Ex' L) n × P' → Z)
    (UH : ∀ n, Set (A01.FamilyState (Ex L) n × P))
    (UH' : ∀ n, Set (A01.FamilyState (Ex' L) n × P')) : Prop :=
  (∀ n, 0 < n → n ≤ cap →
    CoordinateAgreementFamilies L (S n) (fun l => C l n) r (F n) (U n) (F' n) (U' n)
      (E n) (E' n) (H n) (H' n) (UH n) (UH' n)) ∧
  (∀ l ≤ L, ∀ n, 0 < n → n ≤ cap → A02.BiCausal (C l n).toEquiv) ∧
  (∀ l ≤ L, A02.PrefixCompatible cap (fun n => (C l n).toEquiv))

/-- Definition 34, the relation of causal agreement of parameterized families: there exist changes
of coordinates `C_{ℓ,n}` and a reparameterization `r` that give a causal agreement. -/
def CausallyAgreeFamilies {Z : Type*} (cap L : ℕ) (S : ℕ → Set A)
    (F : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex l) n) P)
    (U : ∀ n l, Set (A01.FamilyState (Ex l) n × P))
    (F' : ∀ n, A01.ParamStep (fun l => A01.FamilyState (Ex' l) n) P')
    (U' : ∀ n l, Set (A01.FamilyState (Ex' l) n × P'))
    (E : ∀ n, A → P → A01.FamilyState (Ex 0) n) (E' : ∀ n, A → P' → A01.FamilyState (Ex' 0) n)
    (H : ∀ n, A01.FamilyState (Ex L) n × P → Z) (H' : ∀ n, A01.FamilyState (Ex' L) n × P' → Z)
    (UH : ∀ n, Set (A01.FamilyState (Ex L) n × P))
    (UH' : ∀ n, Set (A01.FamilyState (Ex' L) n × P')) : Prop :=
  ∃ (C : ∀ l n, A01.FamilyState (Ex l) n ≃ₗ[ℝ] A01.FamilyState (Ex' l) n)
    (r : A02.Reparam P P'), CausalAgreement cap L S C r F U F' U' E E' H H' UH UH'

end Causal

section Realizable
variable {P : Type*} {X : ℕ → Type*}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]

/-- Definition 34, a realizable parameter symmetry of a fixed profile: a bijection `g` (with the
inverse `h`) of the set `D` of admissible parameters that preserves the explicitly declared
observation `computationOutput` (Definition 27) on all admissible inputs. An input `a ∈ S` is
admissible for `p` if the run from `E a p` stays in the domains `U` and its last state lies in the
declared domain `UH` of the output readout; the symmetry preserves the admissibility of the inputs
(the domain of comparison) and the observation on them. The values of `H` outside `UH` play no
part. -/
def RealizableSymmetry {Z : Type*} (L : ℕ) (S : Set A) (D : Set P) (g h : P → P)
    (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P)) (E : A → P → X 0) (H : X L × P → Z)
    (UH : Set (X L × P)) : Prop :=
  Set.MapsTo g D D ∧ Set.MapsTo h D D ∧ Set.LeftInvOn h g D ∧ Set.RightInvOn h g D ∧
  ∀ p ∈ D, ∀ a ∈ S,
    (((E a (g p), g p) ∈ A01.runDomain F U L ∧ A01.runOn F L (E a (g p), g p) ∈ UH) ↔
      ((E a p, p) ∈ A01.runDomain F U L ∧ A01.runOn F L (E a p, p) ∈ UH)) ∧
    ((E a p, p) ∈ A01.runDomain F U L → A01.runOn F L (E a p, p) ∈ UH →
      computationOutput L F E H (g p) a = computationOutput L F E H p a)

/-- Definition 34, architecturally realized coordinate agreement: a realizable parameter symmetry
`g` (with the inverse `h`) of the admissible parameters `D` of a fixed profile, which induces
consistent changes of the internal coordinates `C`: for each admissible `p` the instances `p` and
`g p` of the same computation (with the readout domain `UH`) agree in coordinates. -/
def ArchitecturallyRealized {Z : Type*} (L : ℕ) (S : Set A) (D : Set P)
    (C : ∀ l, X l ≃ₗ[ℝ] X l) (g h : P → P) (F : A01.ParamStep X P) (U : ∀ l, Set (X l × P))
    (E : A → P → X 0) (H : X L × P → Z) (UH : Set (X L × P)) : Prop :=
  RealizableSymmetry L S D g h F U E H UH ∧
  ∀ p ∈ D, CoordinateAgreementInstances L S C p (g p) F U F U E E H H UH UH

end Realizable

/-- Definition 34, functional equivalence of families: for each explicitly matched pair of
parameters `(p, p') ∈ pairs` the observations `obs p` and `obs' p'` are equal on the common
declared domain `S` of external inputs, with no claim about the internal representations. For
individual instances take `pairs` to be a single pair. -/
def FunctionalEquivalence {P P' : Type*} (S : Set A) (pairs : Set (P × P'))
    (obs : P → A → Z) (obs' : P' → A → Z) : Prop :=
  ∀ q ∈ pairs, A02.FunctionalAgreement S (obs q.1) (obs' q.2)

end Agreement

/-! ### Definition 40. Trajectory -/

section Trajectory
variable {X : ℕ → Type*} {Θ : Type*}

/-- Definition 40. The member `x_ℓ` of the trajectory of the computation from the initial state
`x₀` with the fixed parameters `θ`: `x_{ℓ+1} = F_ℓ(x_ℓ; θ)`. -/
def trajectory (F : A01.ParamStep X Θ) (θ : Θ) (x₀ : X 0) (l : ℕ) : X l :=
  (A01.runOn F l (x₀, θ)).1

/-- Definition 40. The trajectory from `x₀` is admissible up to the boundary `L`: all pairs
`(x_ℓ, θ)`, `ℓ < L`, are admissible. The members of an admissible trajectory are the *attained
states* (see `IsAttained`). -/
def IsAdmissibleTrajectory (F : A01.ParamStep X Θ) (U : ∀ l, Set (X l × Θ)) (θ : Θ) (x₀ : X 0)
    (L : ℕ) : Prop :=
  ∀ l < L, (trajectory F θ x₀ l, θ) ∈ U l

/-- Definition 40. The state `x` at the boundary `l` is an attained state of the trajectory from the
initial state `x₀` with the parameters `θ`, with the boundaries `0, …, L`: the trajectory is
admissible up to `L` and `x` is its member `x_l`, `l ≤ L`. -/
def IsAttained (F : A01.ParamStep X Θ) (U : ∀ l, Set (X l × Θ)) (θ : Θ) (x₀ : X 0)
    (L l : ℕ) (x : X l) : Prop :=
  l ≤ L ∧ IsAdmissibleTrajectory F U θ x₀ L ∧ x = trajectory F θ x₀ l

end Trajectory

/-! ### Definition 41. Causal map -/

/- Definition 41: `A01.CausalBridgeOn U C` in `Support/LTabs/A01/Algebra.lean`: a prefix-causal map
between states on the same positions, defined on the stated domain `U`, with no invertibility or
norm condition. -/

/-! ### Definition 43. Commutativity defect -/

/- Definition 43: `A01.diagramDefect f g c c' x = g (c x) - c' (f x)` in
`Support/LTabs/A01/Algebra.lean`: the defect `δ_ℓ(x) = G_ℓ(C_ℓ^br x) - C_{ℓ+1}^br F_ℓ(x)`;
`A01.aligned_step_defect` identifies it with the local output deviation for `y = C_ℓ^br x`.
The common admissible domain on which the defect is defined is `defectDomain` below. -/

section Defect
variable {X Y : ℕ → Type*} {Θ Θ' : Type*}

/-- Definition 43. The common admissible domain of the commutativity defect at the boundary `ℓ`:
the states `x` such that all the maps of the formula are defined: `C_ℓ^br` at `x` (the causal maps
of Definition 41 are given on the domains `Vbr`), the step `F_ℓ` at `(x, θ)` (domain `UF`),
`C_{ℓ+1}^br` at `F_ℓ(x)`, and the step `G_ℓ` at `(C_ℓ^br x, θ')` (domain `UG`). The defect
`A01.diagramDefect` is meaningful on this set only. -/
def defectDomain (F : A01.ParamStep X Θ) (UF : ∀ l, Set (X l × Θ)) (UG : ∀ l, Set (Y l × Θ'))
    (Vbr : ∀ l, Set (X l)) (Cbr : ∀ l, X l → Y l) (θ : Θ) (θ' : Θ') (l : ℕ) : Set (X l) :=
  {x | x ∈ Vbr l ∧ (x, θ) ∈ UF l ∧ F l (x, θ) ∈ Vbr (l + 1) ∧ (Cbr l x, θ') ∈ UG l}

end Defect

/-! ### Auxiliary notions of other sections that the statements of this section need

These are not numbered definitions of Section 1.3. They formalize, in the form needed by
Theorem 35, Propositions 37, 38 and Lemma 39, notions that the paper introduces in Definitions 1
and 19 (Sections 1.1 and 1.2). -/

section AuxGraph
universe u

/-- Auxiliary (Definition 1, Section 1.1): the skeleton of a finite acyclic computation graph. The
vertices `V` are operators, the edges `Ed` are the values passed between them. A vertex reads the
edges `ins v` and produces the edges `outs v`; each edge is produced by at most one vertex. The
graph is acyclic, as in `ComputationGraph`: no vertex is reached from itself by a chain of vertices
in which each one receives a value produced by the previous one. -/
structure CompGraph (V Ed : Type u) where
  /-- the edges read by the vertex, `in(v)` -/
  ins : V → Finset Ed
  /-- the edges produced by the vertex, `out(v)` -/
  outs : V → Finset Ed
  /-- each edge is produced by at most one vertex -/
  producer_unique : ∀ v w e, e ∈ outs v → e ∈ outs w → v = w
  /-- the graph is acyclic: `u` precedes `w` if `w` reads an edge produced by `u` -/
  acyclic : ∀ v, ¬ Relation.TransGen (fun u w => ∃ e, e ∈ outs u ∧ e ∈ ins w) v v

/-- Auxiliary: the vertex `w` receives a value produced by the vertex `u`. -/
def CompGraph.Edge {V Ed : Type u} (G : CompGraph V Ed) (u w : V) : Prop :=
  ∃ e, e ∈ G.outs u ∧ e ∈ G.ins w

/-- Auxiliary (Definition 1, Section 1.1): the computation of one fixed length on a graph. The edge
`e` carries states in `space e`; the vertex `v` uses the parameters `sel v θ` out of the shared
parameters `θ ∈ Θ`; its operator `op v` maps the states on the edges `in(v)` and the used
parameters to the states on the edges `out(v)`; `dom v` is the domain of admissible pairs of the
arguments and the shared parameters. -/
structure GraphComputation (V Ed Θ : Type u) where
  /-- the graph -/
  graph : CompGraph V Ed
  /-- the space of the state on the edge -/
  space : Ed → Type u
  /-- the space of the parameters used by the vertex, `θ_v` -/
  par : V → Type u
  /-- the parameters used by the vertex, `θ ↦ θ_v` -/
  sel : ∀ v, Θ → par v
  /-- the operator `M_v` of the vertex -/
  op : ∀ v, (∀ e : graph.ins v, space e) → par v → ∀ e : graph.outs v, space e
  /-- the domain of admissible arguments of the vertex -/
  dom : ∀ v, Set ((∀ e : graph.ins v, space e) × Θ)

variable {V Ed Θ : Type u}

/-- Auxiliary: a state `s` on all edges is a *run* of the computation with the parameters `θ` if at
every vertex the arguments are admissible and the states on the produced edges are the values of
the operator on the states on the read edges. -/
def GraphComputation.IsRun (K : GraphComputation V Ed Θ) (θ : Θ) (s : ∀ e, K.space e) : Prop :=
  ∀ v, ((fun e : K.graph.ins v => s e), θ) ∈ K.dom v ∧
    (fun e : K.graph.outs v => s e) = K.op v (fun e : K.graph.ins v => s e) (K.sel v θ)

/-- Auxiliary: the edges that no vertex produces, that is the input boundary of the graph. -/
def GraphComputation.inputEdges (K : GraphComputation V Ed Θ) : Set Ed :=
  {e | ∀ v, e ∉ K.graph.outs v}

/-- Auxiliary: the computation with the parameters `θ` and the input `x` (read on the input
edges) observes the output `y` (read on the observed edges `O`): some run has these values. -/
def GraphComputation.Observes (K : GraphComputation V Ed Θ) (O : Set Ed) (θ : Θ)
    (x y : ∀ e, K.space e) : Prop :=
  ∃ s, K.IsRun θ s ∧ (∀ e ∈ K.inputEdges, s e = x e) ∧ ∀ e ∈ O, s e = y e

end AuxGraph

/-! ### The computation of Definition 1 as a graph computation

The computation of an architecture profile `σ` (Definition 1, `Section01/Definitions.lean`) on a
text of length `n` is the graph computation `σ.graphComputation n`. The vertices are the vertices of
the graph of `σ`. The edge `inl u` carries the values of the vertex `u` at all positions; the edge
`inr ()` carries the text. A vertex `v` produces the edge `inl v` and reads the edges `inl u` with
`σ.graph.edge u v` and, if it reads the text, the edge `inr ()`. The shared parameters are
`(θ, e)` with `θ ∈ Θ_σ` and the external data `e`; the vertex `v` uses the coordinates `paramUse v`
of `θ` and `e`. The operator of the vertex is the formula `inputType` or `opType` applied at every
position to the arguments read under the mask, and its domain is the domain of this formula at all
positions. The bridge lemma `ArchitectureProfile.graphComputation_isRun_iff`
(`Section03/Lemmas/Profile.lean`) says that the states that carry a text `a` and are runs of this
computation are exactly the admissible computations of `σ` with the values `σ.value`. -/

section AuxProfile

/-- Auxiliary (Definition 1): the vertex `v` reads the edge `e` of the graph computation of a
profile: `inl u` for the vertices `u` that pass their values to `v`, and `inr ()` (the text) if `v`
is an input vertex. -/
def ArchitectureProfile.readsEdge (σ : ArchitectureProfile) (v : σ.graph.Vertex) :
    σ.graph.Vertex ⊕ Unit → Prop
  | Sum.inl u => σ.graph.edge u v
  | Sum.inr _ => σ.graph.IsInput v

open scoped Classical in
/-- Auxiliary (Definition 1): the skeleton of the graph computation of a profile. It is acyclic
because the graph of the profile is acyclic. -/
def ArchitectureProfile.compGraph (σ : ArchitectureProfile) :
    CompGraph σ.graph.Vertex (σ.graph.Vertex ⊕ Unit) where
  ins v := Finset.univ.filter (σ.readsEdge v)
  outs v := {Sum.inl v}
  producer_unique v w e hv hw := by
    simp only [Finset.mem_singleton] at hv hw
    exact Sum.inl_injective (hv.symm.trans hw)
  acyclic v h := by
    refine σ.graph.acyclic v (Relation.TransGen.mono ?_ h)
    rintro u w ⟨e, he, he'⟩
    simp only [Finset.mem_singleton] at he
    subst he
    simpa [ArchitectureProfile.readsEdge] using he'

theorem ArchitectureProfile.inl_mem_ins (σ : ArchitectureProfile) {u v : σ.graph.Vertex}
    (h : σ.graph.edge u v) : (Sum.inl u : σ.graph.Vertex ⊕ Unit) ∈ σ.compGraph.ins v := by
  classical
  simp [ArchitectureProfile.compGraph, ArchitectureProfile.readsEdge, h]

theorem ArchitectureProfile.inr_mem_ins (σ : ArchitectureProfile) {v : σ.graph.Vertex}
    (h : σ.graph.IsInput v) : (Sum.inr () : σ.graph.Vertex ⊕ Unit) ∈ σ.compGraph.ins v := by
  classical
  simp [ArchitectureProfile.compGraph, ArchitectureProfile.readsEdge, h]

/-- Auxiliary (Definition 1): the space of the state on an edge: the values of a vertex at all
`n` positions, or the text of length `n`. -/
def ArchitectureProfile.edgeSpace (σ : ArchitectureProfile) (n : ℕ) :
    σ.graph.Vertex ⊕ Unit → Type
  | Sum.inl u => Fin n → σ.graph.OutSpace u
  | Sum.inr _ => Fin n → σ.Token

/-- Auxiliary (Definition 1): the parameters used by the vertex `v` and the external data, taken out
of the shared parameters `(θ, e)`, `θ ∈ Θ_σ`. -/
def ArchitectureProfile.selParams (σ : ArchitectureProfile) (v : σ.graph.Vertex)
    (z : ↥σ.Theta × σ.Ext) : (↥(σ.paramUse v) → ℝ) × σ.Ext :=
  (σ.vertexParams v z.1.1, z.2)

/-- Auxiliary (Definition 1): the parameters of Definition 1 for the shared parameters
`(θ, e)`, `θ ∈ Θ_σ`. -/
def ArchitectureProfile.paramPair (σ : ArchitectureProfile) (z : ↥σ.Theta × σ.Ext) :
    σ.ParamSpace × σ.Ext :=
  (z.1.1, z.2)

/-- Auxiliary (Definition 1): the text that an input vertex reads out of the states on the edges
that it reads. -/
def ArchitectureProfile.textArg (σ : ArchitectureProfile) (n : ℕ) (v : σ.graph.Vertex)
    (h : σ.graph.IsInput v) (x : ∀ e : σ.compGraph.ins v, σ.edgeSpace n e) : Fin n → σ.Token :=
  x ⟨Sum.inr (), σ.inr_mem_ins h⟩

/-- Auxiliary (Definition 1): the arguments that a vertex receives from the other vertices, out of
the states on the edges that it reads. -/
def ArchitectureProfile.valueArg (σ : ArchitectureProfile) (n : ℕ) (v : σ.graph.Vertex)
    (x : ∀ e : σ.compGraph.ins v, σ.edgeSpace n e) : Fin n → σ.graph.InSpace v :=
  fun j u => x ⟨Sum.inl u.1, σ.inl_mem_ins u.2⟩ j

open scoped Classical in
/-- Auxiliary (Definition 1): the operator of the vertex `v` in the graph computation: the formula
`inputType` or `opType` of the vertex applied at every position to the arguments read under the
mask. -/
def ArchitectureProfile.vertexOp (σ : ArchitectureProfile) (n : ℕ) (v : σ.graph.Vertex)
    (x : ∀ e : σ.compGraph.ins v, σ.edgeSpace n e) (p : (↥(σ.paramUse v) → ℝ) × σ.Ext) :
    Fin n → σ.graph.OutSpace v :=
  if h : σ.graph.IsInput v then
    fun i => (σ.inputType v h).map (σ.reads v (σ.textArg n v h x) i).1
      (σ.reads v (σ.textArg n v h x) i).2 p.1 p.2
  else
    fun i => (σ.opType v h).map (σ.reads v (σ.valueArg n v x) i).1
      (σ.reads v (σ.valueArg n v x) i).2 p.1 p.2

/-- Definition 1, the computation of the profile `σ` on a text of length `n` as a graph computation.
The shared parameters are `(θ, e)` with `θ ∈ Θ_σ` and the external data `e`. The domain of the
vertex `v` consists of the arguments and shared parameters for which the arguments read at every
position are in the domain of the operator type of `v`. -/
def ArchitectureProfile.graphComputation (σ : ArchitectureProfile) (n : ℕ) :
    GraphComputation σ.graph.Vertex (σ.graph.Vertex ⊕ Unit) (↥σ.Theta × σ.Ext) where
  graph := σ.compGraph
  space := σ.edgeSpace n
  par v := (↥(σ.paramUse v) → ℝ) × σ.Ext
  sel := σ.selParams
  op v x p e :=
    Eq.rec (motive := fun e' _ => σ.edgeSpace n e') (σ.vertexOp n v x p)
      (Finset.mem_singleton.1 e.2).symm
  dom v :=
    {w | (∀ h : σ.graph.IsInput v, ∀ i,
        ((σ.reads v (σ.textArg n v h w.1) i).1, (σ.reads v (σ.textArg n v h w.1) i).2,
          (σ.selParams v w.2).1, (σ.selParams v w.2).2) ∈ (σ.inputType v h).dom) ∧
      (∀ h : ¬ σ.graph.IsInput v, ∀ i,
        ((σ.reads v (σ.valueArg n v w.1) i).1, (σ.reads v (σ.valueArg n v w.1) i).2,
          (σ.selParams v w.2).1, (σ.selParams v w.2).2) ∈ (σ.opType v h).dom)}

end AuxProfile

section AuxNormalization

/-- Auxiliary (Proposition 38): `E = im P_d`, the vectors of `ℝ^d` with zero mean; `P_d` is the
centering `centering` of Definition 19 (`Section02/Definitions.lean`). -/
def centeredSpace (d : ℕ) : Set (Fin d → ℝ) := Set.range (centering d)

/-- Auxiliary (Proposition 38): `L = ker P_d`, the vectors of `ℝ^d` with equal coordinates. -/
def meanSpace (d : ℕ) : Set (Fin d → ℝ) := {x | centering d x = 0}

end AuxNormalization

end

end LTIntRelease.LTInt.Ch1
