/- Definitions of Section 1.2 of the paper, "Components of the Computation" (Chapter 1).
Numbered definitions: 11, 13, 17, 19. The statements are in `Section02.lean`. -/
import LTIntRelease.Support.LTabs.A01.Algebra
import LTIntRelease.Support.LTabs.A03.Position
import LTIntRelease.Support.LTabs.A04.Normalizer
import LTIntRelease.Support.LTabs.A04.Measure
import LTIntRelease.Support.LTabs.A04.Density

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open LTIntRelease.LTabs.A03 (PositionHead rowScore rowValue)
open LTIntRelease.LTabs.A04 (Normalizer atomic)
open MeasureTheory
noncomputable section

/-! ### Definition 11. Positional interface -/

/-- Definition 11. The positional interface of an attention head at length `n`. The fields of
`PositionHead` are the maps of the definition: `query i x θ` is `Q(i, x; θ)`, `key j x θ` is
`K(j, x; θ)`, `score i j q k θ` is `𝒮_{ij}(q, k; θ)`, `value i j x θ` is `V(i, j, x; θ)` and
`allowed i` is the set `𝒥(i)` of the permitted positions of the head; `V` is the aggregation space.
Further, `embed a θ` is `E(a; θ)`, the token embedding, and `absolute i θ` is `u_i(θ)`, the absolute
positional feature (possibly zero). The permitted set is nonempty and consists of positions
`j ≤ i`. -/
structure PositionalInterface (n : ℕ) (Token X Q K V Θ : Type*) extends
    PositionHead (Fin n) X Q K V Θ where
  /-- the token embedding `E`. -/
  embed : Token → Θ → X
  /-- the absolute positional feature `u_i(θ)`. -/
  absolute : Fin n → Θ → X
  /-- the set of permitted positions is nonempty for each `i`. -/
  allowed_nonempty : ∀ i, (allowed i).Nonempty
  /-- the permitted positions of position `i` are among `1, …, i`. -/
  allowed_causal : ∀ i j, j ∈ allowed i → j ≤ i

namespace PositionalInterface
variable {n : ℕ} {Token X Q K V Θ : Type*}

/-- Definition 11. The initial state `x_i^{(0)} = E(a_i; θ) + u_i(θ)` of position `i` for a text
`a`. -/
def initialState [Add X] (A : PositionalInterface n Token X Q K V Θ) (a : Fin n → Token) (θ : Θ)
    (i : Fin n) : X :=
  A.embed (a i) θ + A.absolute i θ

/-- Definition 11. The mask of the head is full causal: `𝒥(i) = {1, …, i}` for all `i`. -/
def FullCausal (A : PositionalInterface n Token X Q K V Θ) : Prop :=
  ∀ i, A.allowed i = Finset.Iic i

/-- Definition 11. The score row `(s_{ij})_{j ∈ 𝒥(i)}` of position `i` for the states `x`. -/
def scoreRow (A : PositionalInterface n Token X Q K V Θ) (x : Fin n → X) (θ : Θ) (i : Fin n) :
    A.allowed i → ℝ :=
  fun j => rowScore A.toPositionHead x θ i j

/-- Definition 11. The values `(v_{ij})_{j ∈ 𝒥(i)}` of position `i` for the states `x`. -/
def valueRow (A : PositionalInterface n Token X Q K V Θ) (x : Fin n → X) (θ : Θ) (i : Fin n) :
    A.allowed i → V :=
  fun j => rowValue A.toPositionHead x θ i j

end PositionalInterface

/-! ### Definition 13. Normalization and aggregation of attention -/

/- Definition 13: a normalizer `𝒩_J : ℝ^J → Δ_J` for a finite nonempty set `J` is
`LTIntRelease.LTabs.A04.Normalizer J` (`row` gives the weights, `nonneg` and `total` say that they lie in
the simplex), and its symmetry is `LTIntRelease.LTabs.A04.Normalizer.Symmetric`, both in
`Support/LTabs/A04/Normalizer.lean`. The weights, the aggregate, the positive branch and softmax are
defined here. -/

section Aggregation
variable {J : Type*} [Fintype J] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Definition 13. The weighted sum `∑_j a_j v_j`. -/
def weightedSum (a : J → ℝ) (v : J → V) : V :=
  ∑ j, a j • v j

/-- Definition 13. The aggregate `Z_i = ∑_{j ∈ J} a_j v_{ij}` of a head, where the weight row is
`a = 𝒩_J((s_{ij})_{j ∈ J})`. -/
def aggregate (N : Normalizer J) (s : J → ℝ) (v : J → V) : V :=
  weightedSum (N.row s) v

/-- Definition 13. The normalizer `N` belongs to the positive branch with the potentials `w`: the
potentials of the score row `s` are positive, and the weights are `a_j = w_j / W` with `W = ∑ w_j`. -/
def IsPositiveBranch (N : Normalizer J) (w : (J → ℝ) → J → ℝ) : Prop :=
  (∀ s j, 0 < w s j) ∧ ∀ s j, N.row s j = w s j / ∑ k, w s k

/-- Definition 13. The normalizer belongs to the positive branch. -/
def PositiveBranch (N : Normalizer J) : Prop :=
  ∃ w, IsPositiveBranch N w

/-- Definition 13. The aggregate of the positive branch for the potentials `w`:
`∑_j (w_j / W) v_j`. -/
def positiveAggregate (w : J → ℝ) (v : J → V) : V :=
  weightedSum (fun j => w j / ∑ k, w k) v

/-- Definition 13. Softmax: the positive branch with the potentials `w_j = exp(s_j)`. -/
def softmaxNormalizer (J : Type*) [Fintype J] [Nonempty J] : Normalizer J where
  row s j := Real.exp (s j) / ∑ k, Real.exp (s k)
  nonneg s j := div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)
  total s := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty).ne'

end Aggregation

/-- Definition 13, applied to a head: the aggregate `Z_i` of the head of the positional interface `A` at
position `i`, with the normalizer `N i` on the permitted set `𝒥(i)`. -/
def PositionalInterface.aggregate {n : ℕ} {Token X Q K V Θ : Type*} [AddCommGroup V] [Module ℝ V]
    (A : PositionalInterface n Token X Q K V Θ) (N : ∀ i, Normalizer (A.allowed i))
    (x : Fin n → X) (θ : Θ) (i : Fin n) : V :=
  _root_.LTIntRelease.LTInt.Ch1.aggregate (N i) (A.scoreRow x θ i) (A.valueRow x θ i)

/-! ### Measure representation (used in Proposition 16) -/

section Reweighting
variable {Y : Type*} [MeasurableSpace Y]

/-- The measure `ν` with the density `w / ∫ w dμ` with respect to the measure `μ`:
`dν = w dμ / ∫ w dμ`. -/
def reweighted (μ : Measure Y) (w : Y → ℝ) : Measure Y :=
  ENNReal.ofReal (∫ y, w y ∂μ)⁻¹ • μ.withDensity (fun y => ENNReal.ofReal (w y))

end Reweighting

/-! ### Definition 17. Composition of the components of the computation and shared parameters -/

section Components

/-- Definition 17, item 1. The merging of the heads: the results `Z_{ih}` of the heads `h ∈ H` at one
position are merged into the direct product `Z_i^⊕ = (Z_{ih})_h` of the aggregation spaces `V h` of the
heads, that is, into the function `h ↦ Z_{ih}`. -/
def mergeHeads {H : Type*} {V : H → Type*} (Z : ∀ h, V h) : ∀ h, V h := Z

/-- Definition 17, item 1. The output determined by the actual merging operator `M` of the profile. -/
def mergedOutput {H Y : Type*} {V : H → Type*} (M : (∀ h, V h) → Y) (Z : ∀ h, V h) : Y :=
  M (mergeHeads Z)

/-- Definition 17, item 1. The affine output projection `Y_i = O Z_i^⊕ + b`: the output for the merging
operator `z ↦ O z + b`. -/
def outputProjection {H Y : Type*} {V : H → Type*} [∀ h, AddCommGroup (V h)] [∀ h, Module ℝ (V h)]
    [AddCommGroup Y] [Module ℝ Y] (O : (∀ h, V h) →ₗ[ℝ] Y) (b : Y) (Z : ∀ h, V h) : Y :=
  mergedOutput (fun z => O z + b) Z

variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}

/-- Definition 17, item 2. The local operator that acts at each position separately by the maps
`φ i` of the state of the position and the parameters. -/
def localMap (φ : (i : Fin n) → E i → Θ → F i) : State E × Θ → State F :=
  fun z i => φ i (z.1 i) z.2

/-- Definition 17, item 2. An operator with the domain `U` is local if on this domain it acts at each
position separately, on the declared arguments of this position. -/
def IsLocalOn (U : Set (State E × Θ)) (T : State E × Θ → State F) : Prop :=
  ∃ φ : (i : Fin n) → E i → Θ → F i, Set.EqOn T (localMap φ) U

/-- Definition 17, item 2. The residual addition of an operator `T`: it acts on compatible vectors,
that is, on the vectors of one space. -/
def residual [∀ i, Add (E i)] (T : State E → State E) : State E → State E :=
  fun x i => x i + T x i

end Components

/-- Definition 17, item 3. Shared parameters of the heads `H`. Each independent parameter is stored
once, in the group of parameters of the queries, the keys or the values; the maps `gQ`, `gK`, `gV`
assign to a head number the number of the group of parameters of its queries, keys and values. -/
structure SharedParameters (H GQ GK GV PQ PK PV : Type*) where
  /-- the group of the query parameters of a head. -/
  gQ : H → GQ
  /-- the group of the key parameters of a head. -/
  gK : H → GK
  /-- the group of the value parameters of a head. -/
  gV : H → GV
  /-- the stored parameters of each group of queries. -/
  queryParams : GQ → PQ
  /-- the stored parameters of each group of keys. -/
  keyParams : GK → PK
  /-- the stored parameters of each group of values. -/
  valueParams : GV → PV

namespace SharedParameters
variable {H GQ GK GV PQ PK PV : Type*} (S : SharedParameters H GQ GK GV PQ PK PV)

end SharedParameters

/-! ### Definition 19. The normalizations RMSNorm and LayerNorm -/

section Norms
variable {d : ℕ}

/-- Definition 19. The normalizing map `n_ε(x) = x / √(‖x‖₂² / d + ε)`. For `ε > 0` it is defined on all
of `ℝ^d`; for `ε = 0` it is meaningful only for `x ≠ 0` (division by zero is `0` in Lean). -/
def normMap (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => x k / Real.sqrt ((∑ j, x j ^ 2) / d + ε)

/-- Definition 19. The centering matrix `P_d = I - 𝟏𝟏ᵀ / d`. -/
def centeringMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (1 / (d : ℝ)) • Matrix.of fun _ _ => 1

/-- Definition 19. The centering `x ↦ P_d x`. -/
def centering (d : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (centeringMatrix d).mulVec x

/-- Definition 19. RMSNorm with the scales `γ` and the biases `β`: `γ ⊙ n_ε(x) + β`. -/
def rmsNorm (ε : ℝ) (γ β : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => γ k * normMap ε x k + β k

/-- Definition 19. LayerNorm with the scales `γ` and the biases `β`: `γ ⊙ n_ε(P_d x) + β`. -/
def layerNorm (ε : ℝ) (γ β : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => γ k * normMap ε (centering d x) k + β k

end Norms

/-! ### Blocks with one head (used in Proposition 21) -/

/-- The matrices of one attention head of a block with the residual stream of dimension `d`: the
query and key matrices to `ℝ^q`, the value matrix to `ℝ^v`, the output matrix `O` and its bias `b`
(Definitions 11 and 17). -/
structure HeadMatrices (d q v : ℕ) where
  WQ : Matrix (Fin q) (Fin d) ℝ
  WK : Matrix (Fin q) (Fin d) ℝ
  WV : Matrix (Fin v) (Fin d) ℝ
  O : Matrix (Fin d) (Fin v) ℝ
  bO : Fin d → ℝ

/-- A block with RMS normalization before attention (Definitions 11, 13, 17, 19): the scales and
biases of the RMS normalization, one head, and the output `ff` of the fully connected part (a map of the
state after attention to the vector that the fully connected part adds to it). -/
structure PreNormBlock (d q v : ℕ) where
  gain : Fin d → ℝ
  bias : Fin d → ℝ
  head : HeadMatrices d q v
  ff : (Fin d → ℝ) → (Fin d → ℝ)

namespace PreNormBlock
variable {d q v : ℕ}

/-- The head of the block at length `n` as a positional head (Definition 11): the query, the key and
the value are read from the RMS-normalized state, the score is `⟨Q, K⟩ / √q`, and `allowed` are the
permitted sets (the mask). -/
def positionHead (B : PreNormBlock d q v) (ε : ℝ) (n : ℕ) (allowed : Fin n → Finset (Fin n)) :
    PositionHead (Fin n) (Fin d → ℝ) (Fin q → ℝ) (Fin q → ℝ) (Fin v → ℝ) Unit where
  allowed := allowed
  query := fun _ x _ => B.head.WQ.mulVec (rmsNorm ε B.gain B.bias x)
  key := fun _ x _ => B.head.WK.mulVec (rmsNorm ε B.gain B.bias x)
  score := fun _ _ u w _ => (u ⬝ᵥ w) / Real.sqrt q
  value := fun _ _ x _ => B.head.WV.mulVec (rmsNorm ε B.gain B.bias x)

/-- The state of position `i` after the attention sublayer with the residual connection:
`x_i + O Z_i + b`, where `Z_i` is the aggregate of the head with the normalizers `Nrm n i` on the
permitted sets `allowed n i`. -/
def afterAttention (B : PreNormBlock d q v) (ε : ℝ) (allowed : (n : ℕ) → Fin n → Finset (Fin n))
    (Nrm : (n : ℕ) → (i : Fin n) → Normalizer (allowed n i)) {n : ℕ} (x : Fin n → Fin d → ℝ)
    (i : Fin n) : Fin d → ℝ :=
  x i + (B.head.O.mulVec
    (aggregate (Nrm n i)
      (fun j => rowScore (B.positionHead ε n (allowed n)) x () i j)
      (fun j => rowValue (B.positionHead ε n (allowed n)) x () i j)) + B.head.bO)

/-- The output of the block at position `i`: the state after attention plus the output of the fully
connected part. -/
def output (B : PreNormBlock d q v) (ε : ℝ) (allowed : (n : ℕ) → Fin n → Finset (Fin n))
    (Nrm : (n : ℕ) → (i : Fin n) → Normalizer (allowed n i)) {n : ℕ} (x : Fin n → Fin d → ℝ)
    (i : Fin n) : Fin d → ℝ :=
  B.afterAttention ε allowed Nrm x i + B.ff (B.afterAttention ε allowed Nrm x i)

end PreNormBlock

end
end LTIntRelease.LTInt.Ch1
