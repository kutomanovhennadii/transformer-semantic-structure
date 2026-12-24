/- Definitions of Section 3.5 "Regularity and the limits of classification" of the paper (Chapter 3).
Numbered definition: 287. The statements are in `Section05.lean`; the lemmas are in `Section05/Lemmas/`.

The prefix computations of Section 3.5 are maps on the full real space. The statements of the section
use only the properties that the paper assumes of them (continuity, surjectivity, the quotient
property, smoothness), so they are stated for general maps of real spaces, and the prefix computation
of Definition 238 on the full state space (`Division.prefixSteps` of `Section01/Definitions.lean`) is
an instance. The file also contains the auxiliary definitions that the statements use: the assumption
of Brouwer's theorem (Proposition 279), the spaces of the functions of a prefix computation
(Theorem 283 and Proposition 284), the prefix tree of Lemma 282 and the local flow of Theorem 291. -/
import Mathlib

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open scoped ContDiff

universe u v

/-! ### Auxiliary for Propositions 279 and 281. Brouwer's fixed point theorem -/

/-- Auxiliary for Propositions 279 and 281. Brouwer's fixed point theorem (L. E. J. Brouwer, Math.
Ann. 71 (1911)): every continuous map of a closed ball of the Euclidean space `ℝ^D` into itself has a
fixed point. Mathlib of this version does not contain it, and the paper cites it as a known theorem
(proof of Proposition 279, Item 1), so it enters the statements as a hypothesis with this name. -/
def BrouwerFixedPointTheorem (D : ℕ) : Prop :=
  ∀ (c : EuclideanSpace ℝ (Fin D)) (r : ℝ) (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)),
    Continuous f → Set.MapsTo f (Metric.closedBall c r) (Metric.closedBall c r) →
      ∃ x ∈ Metric.closedBall c r, f x = x

/-! ### Auxiliary for Lemma 282. The prefix tree and the types of its vertices -/

/-- Auxiliary for Lemma 282. The data of the lemma for fixed input labels `X n` and output labels
`Y n` of the length `n`: the full admissible states `Z n` of the length `n`, which form a prefix tree
(the parent of a state of length `n + 1` is its restriction to the length `n`) with a unique root,
the formation of the state `P n : X n → Z n` and the full declared reading `R n : Z n → Y n`. -/
structure PrefixFormation (X Y : ℕ → Type u) where
  /-- the full admissible states of the length `n`. -/
  Z : ℕ → Type u
  /-- the parent of a vertex: the restriction of a state to the length `n`. -/
  parent : ∀ n, Z (n + 1) → Z n
  /-- the root of the tree is unique. -/
  root : Unique (Z 0)
  /-- the formation of the state `P_n : X_n → Z_n`. -/
  P : ∀ n, X n → Z n
  /-- the full declared reading `R_n : Z_n → Y_n`. -/
  R : ∀ n, Z n → Y n

namespace PrefixFormation
variable {X Y : ℕ → Type u} (T : PrefixFormation X Y)

/-- Auxiliary for Lemma 282. The label values of vertices: the length `n` together with the pair
`a(z) = (P_n^{-1}(z), R_n(z))`. -/
abbrev Label (X Y : ℕ → Type u) : Type u := Σ n : ℕ, Set (X n) × Y n

/-- Auxiliary for Lemma 282. The label `a(z) = (P_n^{-1}(z), R_n(z))` of a vertex `z` of the
length `n`: the set of inputs whose state is `z` and the value of the reading. -/
def label (n : ℕ) (z : T.Z n) : Label X Y := ⟨n, (T.P n ⁻¹' {z}, T.R n z)⟩

/-- The root of the tree. -/
def rootVertex : T.Z 0 := T.root.default

end PrefixFormation

/-- Auxiliary for Lemma 282. The values of the types of vertices of height `k`: the type of a vertex
of height `0` is its label, and the type of a vertex of height `k + 1` is its label together with a
cardinal multiplicity for every type of a child (a function from the types of height `k` to cardinals). -/
def VType (Lab : Type u) : ℕ → Type (u + 1)
  | 0 => ULift.{u + 1} Lab
  | k + 1 => ULift.{u + 1} Lab × (VType Lab k → Cardinal.{u})

namespace PrefixFormation
variable {X Y : ℕ → Type u} (T : PrefixFormation X Y)

/-- Auxiliary for Lemma 282. The type `t(z)` of a vertex `z` of the length `n` for the remaining
height `k`, defined recursively from the leaves to the root: the label `a(z)` together with the
function that sends a type `u` of a child to the number (a cardinal) of the children `w` of `z` of
the type `u`. The type of a vertex of the tree of depth `N` is `T.vtype (N - n) n z`. -/
def vtype : (k n : ℕ) → T.Z n → VType (Label X Y) k
  | 0, n, z => ⟨T.label n z⟩
  | k + 1, n, z =>
    (⟨T.label n z⟩, fun u => Cardinal.mk {w : T.Z (n + 1) // T.parent n w = z ∧ vtype k (n + 1) w = u})

end PrefixFormation

/-! ### Auxiliary for Theorem 283 and Proposition 284. The functions of a prefix computation -/

/-- Auxiliary for Theorem 283. The space `𝒜_r(P) = {h ∘ P : h has regularity r}` of the functions of
the prefix computation `P : O → ℝ^m`. The regularity `r : WithTop ℕ∞` is `0` (continuous), a natural
number `k` (class `C^k`), `∞` (class `C^∞`) or `ω` (real analytic), as in `ContDiff`. -/
def regularReadings {O : Type u} {m : ℕ} (r : WithTop ℕ∞) (P : O → Fin m → ℝ) : Set (O → ℝ) :=
  {f | ∃ h : (Fin m → ℝ) → ℝ, ContDiff ℝ r h ∧ f = h ∘ P}

/-- Auxiliary for Proposition 284. The space `𝒜^{≤p}(P) = {h ∘ P : h a polynomial of degree at most p}`
of the polynomial functions of the prefix computation `P : O → ℝ^m`. -/
def polynomialReadings {O : Type u} {m : ℕ} (p : ℕ) (P : O → Fin m → ℝ) : Set (O → ℝ) :=
  {f | ∃ h : MvPolynomial (Fin m) ℝ, h.totalDegree ≤ p ∧ f = fun a => MvPolynomial.eval (P a) h}

/-! ### Definition 287. Ideal of equality of states -/

section FiberIdeal
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Definition 287, the ring. The ring `𝓑 = C^∞(ℝ^D × ℝ^D)` of the smooth real functions on the pairs of
inputs: the subalgebra of all functions `E × E → ℝ` of class `C^∞`. -/
def smoothPairs : Subalgebra ℝ (E × E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {_ _} (ha : ContDiff ℝ ∞ _) (hb : ContDiff ℝ ∞ _) => ContDiff.mul ha hb
  add_mem' := fun {_ _} (ha : ContDiff ℝ ∞ _) (hb : ContDiff ℝ ∞ _) => ContDiff.add ha hb
  algebraMap_mem' := fun _ => (contDiff_const : ContDiff ℝ ∞ fun _ : E × E => _)

variable {E} {ι : Type v}

/-- Definition 287. The ideal `J` of equality of states: for a prefix computation
`P : E → (ι → ℝ)` (the state of the first `i` positions at the boundary `ℓ`; `ι` indexes the coordinates
of the finite-dimensional space `E_{ℓ,≤i}`) the ideal of the ring `𝓑` generated by the components
`P_j(x) - P_j(y)` of the difference `P(x) - P(y)`. It is meant for a smooth `P`, so that the components
are elements of `𝓑`; for a function that is not smooth the generators outside `𝓑` are absent. -/
def fiberIdeal (P : E → ι → ℝ) : Ideal (smoothPairs E) :=
  Ideal.span {g | ∃ j, (g : E × E → ℝ) = fun z => P z.1 j - P z.2 j}

/-- Auxiliary for Theorem 288. The substitution of a smooth change of the input coordinates `φ : E' → E`
into the pair of inputs: the ring homomorphism `𝓑(E) → 𝓑(E')`, `f ↦ f ∘ (φ × φ)`. -/
def pairPullback {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (φ : E' → E)
    (hφ : ContDiff ℝ ∞ φ) : smoothPairs E →+* smoothPairs E' where
  toFun f := ⟨fun z => f.1 (φ z.1, φ z.2),
    ContDiff.comp (show ContDiff ℝ ∞ f.1 from f.2)
      ((hφ.comp contDiff_fst).prodMk (hφ.comp contDiff_snd))⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

end FiberIdeal

/-! ### Auxiliary for Theorem 291. The local flow and the velocity of a prefix computation -/

/-- Auxiliary for Theorem 291. The local flow `T_t` of a vector field `v` on the space `H` of the
parameters (the links of the declared parameter space are in the field `v`): for every `θ` an open
interval `dom θ` of times that contains `0`, the curve `t ↦ T_t θ` with `T_0 θ = θ` that solves
`θ' = v(θ)` on this interval. -/
structure LocalFlow {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] (v : H → H) where
  /-- the map `(t, θ) ↦ T_t θ`. -/
  T : ℝ → H → H
  /-- the interval of the flow through `θ`. -/
  dom : H → Set ℝ
  isOpen_dom : ∀ θ, IsOpen (dom θ)
  ordConnected_dom : ∀ θ, (dom θ).OrdConnected
  zero_mem_dom : ∀ θ, (0 : ℝ) ∈ dom θ
  T_zero : ∀ θ, T 0 θ = θ
  hasDerivAt_T : ∀ θ t, t ∈ dom θ → HasDerivAt (fun s => T s θ) (v (T t θ)) t

/-- Auxiliary for Theorem 291. The velocity `V(θ, x) = D_θ P(θ, x)[v(θ)]` of the prefix computation
`P(θ, x)` along the field `v`: the derivative with respect to the parameters in the direction `v(θ)`.
The statements that use it assume that `P(·, x)` is differentiable. -/
def prefixVelocity {H O W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (P : H → O → W) (v : H → H) (θ : H) (x : O) : W :=
  fderiv ℝ (fun θ' => P θ' x) θ (v θ)

/-- Auxiliary for Theorem 291. The field `u` is locally Lipschitz in the state, locally uniformly in
the parameter: every point `(θ, z)` has a neighborhood of the form (neighborhood of `θ`) × (ball around
`z`) on which all the maps `u θ'` are Lipschitz with one constant. -/
def LocallyLipschitzInState {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (u : H → W → W) : Prop :=
  ∀ θ z, ∃ (K : NNReal) (ε : ℝ), 0 < ε ∧
    ∀ᶠ θ' in nhds θ, LipschitzOnWith K (u θ') (Metric.ball z ε)

end

end LTIntRelease.LTInt.Ch3
