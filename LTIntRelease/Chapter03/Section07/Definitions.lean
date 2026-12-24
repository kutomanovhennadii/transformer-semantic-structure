/- Definitions of Section 3.7 "Classifiability of the intermediate structure" of the paper (Chapter 3).
Numbered definitions: 298 (elementary residual diagram), 299 (linear recoding), 300 (stabilizer of the
normalization and its contracts). The statements are in `Section07.lean`.
A scheme (`ResidualScheme`) holds the data that is common to all diagrams of one scheme (the depth, the
width, the vertices with their blocks and dimensions, the normalization `ν`, the operations of the transport
vertices and the group `𝔖`); a diagram (`ResidualDiagram`) holds the numerical data of Definition 298. -/
import Mathlib
import LTIntRelease.Chapter03.Section04.Definitions

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

/-! ### Definition 300. Stabilizer of the normalization and its contracts -/

/-- The group `GL(d)` of invertible real `d × d` matrices. -/
abbrev ResGL (d : ℕ) : Type := Matrix.GeneralLinearGroup (Fin d) ℝ

/-- Definition 300. The stabilizer `St(ν) = {A ∈ GL(d) : ν ∘ A = A ∘ ν}` of a normalization
`ν : ℝ^d → ℝ^d`; a matrix acts on `ℝ^d` by `mulVec`. -/
def normStabilizer (d : ℕ) (ν : (Fin d → ℝ) → (Fin d → ℝ)) : Subgroup (ResGL d) where
  carrier := {A | ∀ x, ν (A.1.mulVec x) = A.1.mulVec (ν x)}
  mul_mem' := by
    intro A B hA hB x
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hA (B.1.mulVec x), hB x]
  one_mem' := by
    intro x
    simp
  inv_mem' := by
    intro A hA x
    have h1 : A.1.mulVec (A⁻¹.1.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    have h2 := hA (A⁻¹.1.mulVec x)
    rw [h1] at h2
    rw [h2, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Definition 300, the contract (N1): `ν⁻¹(0) = {0}`. -/
def NormContractN1 {d : ℕ} (ν : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ν ⁻¹' {0} = {0}

/-- Definition 300, the contract (N2): `ν ∘ A = B ∘ ν` with `A, B ∈ GL(d)` implies `B = A`. -/
def NormContractN2 {d : ℕ} (ν : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ A B : ResGL d, (∀ x, ν (A.1.mulVec x) = B.1.mulVec (ν x)) → B = A

/-- The RMS normalization `N_ε(x) = x / √(‖x‖² / d + ε)` of Proposition 303 on `ℝ^d` with the Euclidean
norm. -/
def rmsNormalization (d : ℕ) (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (Real.sqrt (x ⬝ᵥ x / d + ε))⁻¹ • x

/-! ### Definition 298. Elementary residual diagram -/

/-- The place of a marked datum of a diagram: a residual boundary, the output of a writer, or the output of
a normalization node (a vector of `ℝ^d` is acted on by the recoding map of its place). -/
inductive MarkSite (L : ℕ) (T N : Type) : Type
  | boundary : Fin (L + 1) → MarkSite L T N
  | writer : T → MarkSite L T N
  | norm : N → MarkSite L T N

/-- The data common to all elementary residual diagrams of one scheme: the depth `L = depth` and the width
`d = width`; the transport vertices, the pair vertices and the normalization nodes with the block and the
dimension `dim F_k` of each vertex and the node that each reads; the marked data with their place and kind
(`true` is a covector); the type of the scalar tables; the one normalization `ν`; the internal operations of
the transport vertices, which depend on the scalar table of the vertex and commute with all linear maps of
`F_k`; and a finite group `𝔖` of permutations of the vertices of the same type (the same block, dimension
and normalization node) within the blocks. -/
structure ResidualScheme where
  depth : ℕ
  width : ℕ
  Transport : Type
  Pair : Type
  Norm : Type
  Mark : Type
  Pos : Type
  Tab : Type
  [topTab : TopologicalSpace Tab]
  [finTransport : Fintype Transport]
  [decTransport : DecidableEq Transport]
  [finPair : Fintype Pair]
  [decPair : DecidableEq Pair]
  [finMark : Fintype Mark]
  dimT : Transport → ℕ
  dimP : Pair → ℕ
  blockT : Transport → Fin depth
  blockP : Pair → Fin depth
  boundaryN : Norm → Fin (depth + 1)
  normT : Transport → Norm
  normP : Pair → Norm
  markSite : Mark → MarkSite depth Transport Norm
  markKind : Mark → Bool
  nu : (Fin width → ℝ) → (Fin width → ℝ)
  op : (f : ℕ) → Tab → (Pos → Fin f → ℝ) → (Pos → Fin f → ℝ)
  op_comm : ∀ (f : ℕ) (t : Tab) (C : Matrix (Fin f) (Fin f) ℝ) (x : Pos → Fin f → ℝ),
    op f t (fun p => C.mulVec (x p)) = fun p => C.mulVec (op f t x p)
  symm : Subgroup (Equiv.Perm Transport × Equiv.Perm Pair)
  symm_blockT : ∀ σ ∈ symm, ∀ k, blockT (σ.1 k) = blockT k
  symm_dimT : ∀ σ ∈ symm, ∀ k, dimT (σ.1 k) = dimT k
  symm_normT : ∀ σ ∈ symm, ∀ k, normT (σ.1 k) = normT k
  symm_blockP : ∀ σ ∈ symm, ∀ k, blockP (σ.2 k) = blockP k
  symm_dimP : ∀ σ ∈ symm, ∀ k, dimP (σ.2 k) = dimP k
  symm_normP : ∀ σ ∈ symm, ∀ k, normP (σ.2 k) = normP k

attribute [instance] ResidualScheme.topTab ResidualScheme.finTransport ResidualScheme.decTransport
  ResidualScheme.finPair ResidualScheme.decPair ResidualScheme.finMark

/-- Definition 298. An elementary residual diagram of the scheme `S`: for each transport vertex `k` the
reader `R_k : ℝ^d → F_k` and the writer `W_k : F_k → ℝ^d` (`F_k = ℝ^{dim F_k}`), for each pair vertex `k`
the readers `P_k, Q_k : ℝ^d → F_k`, the marked data `v_a ∈ ℝ^d`, and the scalar tables of the vertices.
The residual boundaries, the addition arrows `x_{ℓ+1} = x_ℓ + u_ℓ`, the normalization nodes and the
operations are given by the scheme. -/
structure ResidualDiagram (S : ResidualScheme) where
  reader : (k : S.Transport) → Matrix (Fin (S.dimT k)) (Fin S.width) ℝ
  writer : (k : S.Transport) → Matrix (Fin S.width) (Fin (S.dimT k)) ℝ
  readP : (k : S.Pair) → Matrix (Fin (S.dimP k)) (Fin S.width) ℝ
  readQ : (k : S.Pair) → Matrix (Fin (S.dimP k)) (Fin S.width) ℝ
  marks : S.Mark → (Fin S.width → ℝ)
  tabT : S.Transport → S.Tab
  tabP : S.Pair → S.Tab

/-- The space of diagrams of a scheme carries the topology induced by the numerical data (the readers, the
writers, the marked data and the scalar tables). -/
instance (S : ResidualScheme) : TopologicalSpace (ResidualDiagram S) :=
  TopologicalSpace.induced
    (fun G : ResidualDiagram S => (G.reader, G.writer, G.readP, G.readQ, G.marks, G.tabT, G.tabP))
    inferInstance

/-- The diagram `σ G` for `σ ∈ 𝔖`: its vertex `k` is the vertex `σ k` of `G`. -/
def ResidualDiagram.permute {S : ResidualScheme} (G : ResidualDiagram S) (σ : S.symm) :
    ResidualDiagram S where
  reader k := Matrix.reindex (finCongr (S.symm_dimT σ.1 σ.2 k)) (Equiv.refl _) (G.reader (σ.1.1 k))
  writer k := Matrix.reindex (Equiv.refl _) (finCongr (S.symm_dimT σ.1 σ.2 k)) (G.writer (σ.1.1 k))
  readP k := Matrix.reindex (finCongr (S.symm_dimP σ.1 σ.2 k)) (Equiv.refl _) (G.readP (σ.1.2 k))
  readQ k := Matrix.reindex (finCongr (S.symm_dimP σ.1 σ.2 k)) (Equiv.refl _) (G.readQ (σ.1.2 k))
  marks := G.marks
  tabT k := G.tabT (σ.1.1 k)
  tabP k := G.tabP (σ.1.2 k)

/-! ### Definition 299. Linear recoding of an elementary residual diagram -/

/-- Definition 299. A linear recoding of the diagrams of the scheme `S`: invertible affine maps
`x ↦ A_ℓ x + b_ℓ` of the residual boundaries `ℓ = 0, …, L`, invertible linear maps of the block outputs, of
the outputs of the writers and of the outputs of the normalization nodes, the gauges `C_k ∈ GL(F_k)` of the
transport and pair vertices, and a permutation `σ` from the group `𝔖`. All maps are the same at all
positions. -/
structure Recoding (S : ResidualScheme) where
  bndLin : Fin (S.depth + 1) → ResGL S.width
  bndShift : Fin (S.depth + 1) → (Fin S.width → ℝ)
  blockOut : Fin S.depth → ResGL S.width
  writerOut : S.Transport → ResGL S.width
  normOut : S.Norm → ResGL S.width
  gaugeT : (k : S.Transport) → ResGL (S.dimT k)
  gaugeP : (k : S.Pair) → ResGL (S.dimP k)
  sigma : S.symm

namespace Recoding

variable {S : ResidualScheme}

/-- The affine map of the residual boundary `ℓ`. -/
def bnd (ρ : Recoding S) (ℓ : Fin (S.depth + 1)) (x : Fin S.width → ℝ) : Fin S.width → ℝ :=
  (ρ.bndLin ℓ).1.mulVec x + ρ.bndShift ℓ

/-- The image of the marked datum `a` under the recoding: a vector is carried by the map of its place
(an affine map for a boundary), a covector, written as a vector of `ℝ^d`, is carried contragrediently. -/
def markMap (ρ : Recoding S) (a : S.Mark) (v : Fin S.width → ℝ) : Fin S.width → ℝ :=
  match S.markSite a, S.markKind a with
  | MarkSite.boundary ℓ, false => ρ.bnd ℓ v
  | MarkSite.writer k, false => (ρ.writerOut k).1.mulVec v
  | MarkSite.norm m, false => (ρ.normOut m).1.mulVec v
  | MarkSite.boundary ℓ, true => ((ρ.bndLin ℓ)⁻¹.1ᵀ).mulVec v
  | MarkSite.writer k, true => ((ρ.writerOut k)⁻¹.1ᵀ).mulVec v
  | MarkSite.norm m, true => ((ρ.normOut m)⁻¹.1ᵀ).mulVec v

/-- Definition 299. The recoding `ρ` aligns the diagrams `G` and `G'`: after the permutation `σ`, each arrow
of `σ G'` is obtained from the corresponding arrow of `G` by conjugation with the maps of its source and
target. The arrows are the addition of a block output to a boundary, the addition of the outputs of the
writers of a block, the normalization nodes, the readers and the writers of the transport vertices, the
readers of the pair vertices (on the `Q_k` side the gauge acts contragrediently, `Q_k ↦ C_k^{-⊤} Q_k`) and
the internal operations; the marked data go to marked data and the scalar tables coincide. The internal
operations are determined by the scalar tables and commute with the gauges, so they impose no further
condition. -/
def Aligns (ρ : Recoding S) (G G' : ResidualDiagram S) : Prop :=
  let G'' := G'.permute ρ.sigma
  -- the addition arrows `(x_ℓ, u_ℓ) ↦ x_ℓ + u_ℓ`
  (∀ (ℓ : Fin S.depth) (x u : Fin S.width → ℝ),
    ρ.bnd ℓ.succ (x + u) = ρ.bnd ℓ.castSucc x + (ρ.blockOut ℓ).1.mulVec u) ∧
  -- the block output is the sum of the outputs of its writers
  (∀ (ℓ : Fin S.depth) (w : S.Transport → Fin S.width → ℝ),
    (ρ.blockOut ℓ).1.mulVec (∑ k ∈ Finset.univ.filter (fun k => S.blockT k = ℓ), w k) =
      ∑ k ∈ Finset.univ.filter (fun k => S.blockT k = ℓ), (ρ.writerOut k).1.mulVec (w k)) ∧
  -- the normalization nodes
  (∀ (m : S.Norm) (x : Fin S.width → ℝ),
    S.nu (ρ.bnd (S.boundaryN m) x) = (ρ.normOut m).1.mulVec (S.nu x)) ∧
  -- the readers and the writers of the transport vertices
  (∀ k, G''.reader k = (ρ.gaugeT k).1 * G.reader k * ((ρ.normOut (S.normT k))⁻¹).1) ∧
  (∀ k, G''.writer k = (ρ.writerOut k).1 * G.writer k * ((ρ.gaugeT k)⁻¹).1) ∧
  -- the readers of the pair vertices
  (∀ k, G''.readP k = (ρ.gaugeP k).1 * G.readP k * ((ρ.normOut (S.normP k))⁻¹).1) ∧
  (∀ k, G''.readQ k = ((ρ.gaugeP k)⁻¹.1)ᵀ * G.readQ k * ((ρ.normOut (S.normP k))⁻¹).1) ∧
  -- the marked data go to marked data
  (∀ a, G''.marks a = ρ.markMap a (G.marks a)) ∧
  -- the scalar tables coincide
  (∀ k, G''.tabT k = G.tabT k) ∧ (∀ k, G''.tabP k = G.tabP k)

end Recoding

/-- The diagrams `G` and `G'` are aligned if some linear recoding aligns them. -/
def ResidualDiagram.Aligned {S : ResidualScheme} (G G' : ResidualDiagram S) : Prop :=
  ∃ ρ : Recoding S, ρ.Aligns G G'

/-- The pairs `(X, Y)` and `(X', Y')` of matrices of order `m` are simultaneously similar: `X' = T X T⁻¹`
and `Y' = T Y T⁻¹` for one invertible `T` (the third item of Theorem 302). -/
def SimSimilar (m : ℕ) (p p' : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ T : Matrix.GeneralLinearGroup (Fin m) ℝ,
    p'.1 = T.1 * p.1 * T⁻¹.1 ∧ p'.2 = T.1 * p.2 * T⁻¹.1

/-! ### The objects of the second item of Theorem 302 -/

/-- The orthogonal projector onto a subspace `U` of `ℝ^d` with respect to the scalar product
`⟨x, y⟩ = xᵀ Γ y` (`Γ` is symmetric and positive definite), as a matrix `P`: it takes its values in `U`,
it is the identity on `U`, and `x - P x` is orthogonal to `U`. -/
def IsGammaProjector {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (U : Submodule ℝ (Fin d → ℝ))
    (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ x, P.mulVec x ∈ U) ∧ (∀ u ∈ U, P.mulVec u = u) ∧
    ∀ x, ∀ u ∈ U, u ⬝ᵥ Γ.mulVec (x - P.mulVec x) = 0

/-- The orthogonal projectors of the family `𝓕(G)` of Theorem 302 with respect to the scalar product
`Γ`: the projectors onto `ker R_k` and `im W_k` of the transport vertices and onto `ker P_k` and
`ker Q_k` of the pair vertices. -/
structure FamilyData {S : ResidualScheme} (Γ : Matrix (Fin S.width) (Fin S.width) ℝ)
    (G : ResidualDiagram S) where
  prKerR : S.Transport → Matrix (Fin S.width) (Fin S.width) ℝ
  prImW : S.Transport → Matrix (Fin S.width) (Fin S.width) ℝ
  prKerP : S.Pair → Matrix (Fin S.width) (Fin S.width) ℝ
  prKerQ : S.Pair → Matrix (Fin S.width) (Fin S.width) ℝ
  isKerR : ∀ k, IsGammaProjector Γ (LinearMap.ker (Matrix.mulVecLin (G.reader k))) (prKerR k)
  isImW : ∀ k, IsGammaProjector Γ (LinearMap.range (Matrix.mulVecLin (G.writer k))) (prImW k)
  isKerP : ∀ k, IsGammaProjector Γ (LinearMap.ker (Matrix.mulVecLin (G.readP k))) (prKerP k)
  isKerQ : ∀ k, IsGammaProjector Γ (LinearMap.ker (Matrix.mulVecLin (G.readQ k))) (prKerQ k)

/-- The index of the family `𝓕(G)`: `W_k R_k`, `pr_{ker R_k}`, `pr_{im W_k}` for the transport vertices,
`P_kᵀ Q_k`, `pr_{ker P_k}`, `pr_{ker Q_k}` for the pair vertices, and `v_a v_bᵀ` for the marked data (with
respect to the scalar product `Γ`, `v_bᵀ` is the covector `x ↦ ⟨v_b, x⟩_Γ`, so the matrix is `v_a v_bᵀ Γ`). -/
abbrev FamIdx (S : ResidualScheme) : Type :=
  S.Transport ⊕ S.Transport ⊕ S.Transport ⊕ S.Pair ⊕ S.Pair ⊕ S.Pair ⊕ (S.Mark × S.Mark)

/-- The marked datum `a` as a vector of `ℝ^d`: a vector is itself, a covector `c` is written as the
vector `Γ⁻¹ c` of the scalar product `Γ`. -/
def markVector {S : ResidualScheme} (Γ : Matrix (Fin S.width) (Fin S.width) ℝ)
    (G : ResidualDiagram S) (a : S.Mark) : Fin S.width → ℝ :=
  if S.markKind a then Γ⁻¹.mulVec (G.marks a) else G.marks a

/-- The matrices of the family `𝓕(G)` of Theorem 302; the transposition is taken with respect to the
scalar product `Γ`, so `P_kᵀ Q_k` is `Γ⁻¹ P_kᵀ Q_k` in coordinates. -/
def FamilyData.mat {S : ResidualScheme} {Γ : Matrix (Fin S.width) (Fin S.width) ℝ}
    {G : ResidualDiagram S} (D : FamilyData Γ G) : FamIdx S → Matrix (Fin S.width) (Fin S.width) ℝ
  | Sum.inl k => G.writer k * G.reader k
  | Sum.inr (Sum.inl k) => D.prKerR k
  | Sum.inr (Sum.inr (Sum.inl k)) => D.prImW k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => Γ⁻¹ * (G.readP k)ᵀ * G.readQ k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => D.prKerP k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => D.prKerQ k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ab))))) =>
      Matrix.vecMulVec (markVector Γ G ab.1) (Γ.mulVec (markVector Γ G ab.2))

/-- The point of the space of the family `𝓕(G)` and of the vectors `v_a`. -/
def FamilyData.point {S : ResidualScheme} {Γ : Matrix (Fin S.width) (Fin S.width) ℝ}
    {G : ResidualDiagram S} (D : FamilyData Γ G) :
    (FamIdx S → Matrix (Fin S.width) (Fin S.width) ℝ) × (S.Mark → Fin S.width → ℝ) :=
  (D.mat, markVector Γ G)

/-- The variables of the polynomials on the space of `ι` matrices of order `d` and `κ` vectors. -/
abbrev PointVar (ι κ : Type) (d : ℕ) : Type := (ι × Fin d × Fin d) ⊕ (κ × Fin d)

/-- The coordinates of a point. -/
def pointCoords {ι κ : Type} {d : ℕ}
    (z : (ι → Matrix (Fin d) (Fin d) ℝ) × (κ → Fin d → ℝ)) : PointVar ι κ d → ℝ
  | Sum.inl x => z.1 x.1 x.2.1 x.2.2
  | Sum.inr y => z.2 y.1 y.2

/-- The linear action of `GL(d)` on a point: the matrices are conjugated, the vectors are multiplied. -/
def pointAct {ι κ : Type} {d : ℕ} (A : ResGL d)
    (z : (ι → Matrix (Fin d) (Fin d) ℝ) × (κ → Fin d → ℝ)) :
    (ι → Matrix (Fin d) (Fin d) ℝ) × (κ → Fin d → ℝ) :=
  (fun i => A.1 * z.1 i * A⁻¹.1, fun a => A.1.mulVec (z.2 a))

/-- A polynomial on the space of points that is invariant under the group `K`. -/
def IsInvariantPoly {ι κ : Type} {d : ℕ} (K : Subgroup (ResGL d))
    (p : MvPolynomial (PointVar ι κ d) ℝ) : Prop :=
  ∀ A ∈ K, ∀ z : (ι → Matrix (Fin d) (Fin d) ℝ) × (κ → Fin d → ℝ),
    MvPolynomial.eval (pointCoords (pointAct A z)) p = MvPolynomial.eval (pointCoords z) p

/-- Theorem 302, second item, a published theorem of other authors that is used as a hypothesis: the
invariant polynomials of a compact linear group separate its orbits (see, for example, A. L. Onishchik,
E. B. Vinberg, Lie Groups and Algebraic Groups, Ch. 3, § 4; it is proved by the Stone-Weierstrass theorem and
averaging over the Haar measure). For a compact subgroup `K` of `GL(d)` acting on a finite family of
matrices (by conjugation) and of vectors, two points that take equal values on all `K`-invariant
polynomials lie on one orbit. -/
def CompactOrbitSeparation : Prop :=
  ∀ (d : ℕ) (K : Subgroup (ResGL d)), IsCompact (K : Set (ResGL d)) →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (z z' : (ι → Matrix (Fin d) (Fin d) ℝ) × (κ → Fin d → ℝ)),
      (∀ p : MvPolynomial (PointVar ι κ d) ℝ, IsInvariantPoly K p →
        MvPolynomial.eval (pointCoords z) p = MvPolynomial.eval (pointCoords z') p) →
      ∃ A ∈ K, pointAct A z' = z

/-- Theorem 302, second item, a published theorem of other authors that is used as a hypothesis (Weyl's
unitary trick, averaging over the Haar measure; see, for example, A. L. Onishchik, E. B. Vinberg, Lie
Groups and Algebraic Groups, Ch. 3, § 4): a compact subgroup `K` of `GL(d)` preserves a scalar product
(a symmetric positive definite matrix `Γ` with `Aᵀ Γ A = Γ` for `A ∈ K`). -/
def CompactInvariantScalarProduct : Prop :=
  ∀ (d : ℕ) (K : Subgroup (ResGL d)), IsCompact (K : Set (ResGL d)) →
    ∃ Γ : Matrix (Fin d) (Fin d) ℝ, Γ.PosDef ∧ ∀ A ∈ K, A.1ᵀ * Γ * A.1 = Γ

end

end LTIntRelease.LTInt.Ch3
