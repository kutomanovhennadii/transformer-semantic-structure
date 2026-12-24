/- Chapter 3, Section 3.7 of the paper: "Classifiability of the intermediate structure".
Definitions 298, 299, 300; Theorem 302; Proposition 303. The remarks 301, 304, 305 are not formalized. -/
import LTIntRelease.Chapter03.Section07.Definitions
import LTIntRelease.Chapter03.Section07.Lemmas
import LTIntRelease.Chapter03.Section07.Lemmas.Transfer
import LTIntRelease.Chapter03.Section07.Lemmas.Compact

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section
universe u

/- Definition 298: `ResidualScheme` (the depth, the width, the vertices with their blocks and dimensions,
the normalization `ν`, the operations of the transport vertices and the group `𝔖`, which are common to the
diagrams of one scheme) and `ResidualDiagram` (the readers, writers, marked data and scalar tables), in
`Section07/Definitions.lean`. -/

/- Definition 299: `Recoding` (the affine maps of the boundaries, the maps of the block outputs, of the
writer outputs and of the normalization outputs, the gauges and the permutation `σ`), `Recoding.Aligns` (the
recoding aligns two diagrams) and `ResidualDiagram.Aligned`, in `Section07/Definitions.lean`. -/

/- Definition 300: `normStabilizer` (the group `St(ν)`), `NormContractN1` and `NormContractN2` (the contracts
(N1) and (N2)), in `Section07/Definitions.lean`. -/

/-- Theorem 302. Classifiability of the intermediate structure. Let `𝒢`, `𝒢'` be elementary residual
diagrams of one scheme `S`, let the normalization `ν = S.nu` satisfy (N1) and (N2), and let the scheme
contain a normalization node. 1. Every recoding that aligns two diagrams acts on all residual boundaries,
the outputs of all writers and the outputs of all normalizations by one linear map `A ∈ St(ν)` (and the
shifts of the boundaries are zero), and every `A ∈ St(ν)` extends to a recoding. 2. If `St(ν)` is compact,
two diagrams are aligned if and only if, for some `σ ∈ 𝔖`, the scalar tables of `𝒢` and `σ𝒢'` coincide and
all `St(ν)`-invariant polynomials take equal values on the points `(𝓕(𝒢), (v_a))` and `(𝓕(σ𝒢'), (v_a))`,
the projectors and the transposition being taken with respect to a scalar product invariant under `St(ν)`
(which exists); if `St(ν) = O(d)`, they are aligned if and only if, for some `σ ∈ 𝔖`, the scalar tables
coincide and the traces of all words of length at most `L(d)` in `𝓕(𝒢)`, `𝓕(σ𝒢')` and their transposes
coincide. 3. If `St(ν) = GL(d)`, `m ≤ d` and the scheme has transport vertices `k₁, k₂` in different
blocks with `dim F_{k₁}, dim F_{k₂} ≥ m`, then the pairs of matrices of order `m` embed continuously into the
diagrams so that two diagrams of the image are aligned if and only if the pairs are simultaneously similar;
for `m ≥ 2` there is no continuous complete invariant with values in a Hausdorff space on the space of
diagrams. The theorems of other authors that the second item cites are hypotheses: `CompactOrbitSeparation`,
`CompactInvariantScalarProduct`, `OrthogonalSimilarityCriterion`, `ShitovWordLength`,
`SprungWordLengthFirst`, `SprungWordLengthSecond`. The projectors of the family are given by `FamilyData`
(they are unique). The embedding of the third item has constant scalar tables `t₀`. -/
theorem classifiability (S : ResidualScheme) (hN1 : NormContractN1 S.nu)
    (hN2 : NormContractN2 S.nu) (hnorm : Nonempty S.Norm)
    (hsep : CompactOrbitSeparation) (hip : CompactInvariantScalarProduct)
    (hJing : OrthogonalSimilarityCriterion) (hShitov : ShitovWordLength)
    (hSprung₁ : SprungWordLengthFirst) (hSprung₂ : SprungWordLengthSecond) :
    -- 1. rigidity
    ((∀ (G G' : ResidualDiagram S) (ρ : Recoding S), ρ.Aligns G G' →
        ∃ A ∈ normStabilizer S.width S.nu, (∀ ℓ, ρ.bndLin ℓ = A) ∧ (∀ ℓ, ρ.bndShift ℓ = 0) ∧
          (∀ ℓ, ρ.blockOut ℓ = A) ∧ (∀ k, ρ.writerOut k = A) ∧ (∀ m, ρ.normOut m = A)) ∧
      (∀ (G : ResidualDiagram S) (A : ResGL S.width), A ∈ normStabilizer S.width S.nu →
        ∃ (ρ : Recoding S) (G' : ResidualDiagram S), (∀ ℓ, ρ.bndLin ℓ = A) ∧
          (∀ ℓ, ρ.bndShift ℓ = 0) ∧ (∀ ℓ, ρ.blockOut ℓ = A) ∧ (∀ k, ρ.writerOut k = A) ∧
          (∀ m, ρ.normOut m = A) ∧ ρ.Aligns G G')) ∧
    -- 2. compact stabilizer
    ((IsCompact (normStabilizer S.width S.nu : Set (ResGL S.width)) →
        (∃ Γ : Matrix (Fin S.width) (Fin S.width) ℝ, Γ.PosDef ∧
          ∀ A ∈ normStabilizer S.width S.nu, A.1ᵀ * Γ * A.1 = Γ) ∧
        ∀ Γ : Matrix (Fin S.width) (Fin S.width) ℝ, Γ.PosDef →
          (∀ A ∈ normStabilizer S.width S.nu, A.1ᵀ * Γ * A.1 = Γ) →
          ∀ (G G' : ResidualDiagram S) (D : FamilyData Γ G),
            G.Aligned G' ↔ ∃ σ : S.symm,
              ((∀ k, G.tabT k = (G'.permute σ).tabT k) ∧ ∀ k, G.tabP k = (G'.permute σ).tabP k) ∧
              ∃ D' : FamilyData Γ (G'.permute σ), ∀ p : MvPolynomial (PointVar (FamIdx S) S.Mark S.width) ℝ,
                IsInvariantPoly (normStabilizer S.width S.nu) p →
                  MvPolynomial.eval (pointCoords D.point) p = MvPolynomial.eval (pointCoords D'.point) p) ∧
      ((∀ A : ResGL S.width, A ∈ normStabilizer S.width S.nu ↔ A.1 ∈ orthogonalMatrices S.width) →
        ∀ (G G' : ResidualDiagram S) (D : FamilyData (1 : Matrix (Fin S.width) (Fin S.width) ℝ) G),
          G.Aligned G' ↔ ∃ σ : S.symm,
            ((∀ k, G.tabT k = (G'.permute σ).tabT k) ∧ ∀ k, G.tabP k = (G'.permute σ).tabP k) ∧
            ∃ D' : FamilyData (1 : Matrix (Fin S.width) (Fin S.width) ℝ) (G'.permute σ),
              WordTracesAgree D.mat D'.mat (wordLengthBound S.width))) ∧
    -- 3. full linear group
    (normStabilizer S.width S.nu = ⊤ → ∀ m : ℕ, m ≤ S.width →
      ∀ k₁ k₂ : S.Transport, S.blockT k₁ ≠ S.blockT k₂ → m ≤ S.dimT k₁ → m ≤ S.dimT k₂ →
      ∀ t₀ : S.Tab,
        (∃ emb : (Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ) → ResidualDiagram S,
          Continuous emb ∧ ∀ p p', (emb p).Aligned (emb p') ↔ SimSimilar m p p') ∧
        (2 ≤ m → ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y],
          ¬ ∃ f : ResidualDiagram S → Y, Continuous f ∧
            (∀ G G' : ResidualDiagram S, G.Aligned G' → f G = f G') ∧
            (∀ G G' : ResidualDiagram S, f G = f G' → G.Aligned G'))) := by
  refine ⟨⟨fun G G' ρ h => rigidity_aux hN1 hN2 hnorm G G' ρ h, fun G A hA =>
    ⟨transferRecoding S A, transferDiagram G A, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, transfer_aligns G A hA⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · -- the compact stabilizer: the invariant polynomials separate the classes
    intro hK
    exact ⟨hip _ _ hK, fun Γ hΓ hinv G G' D =>
      compact_aligned_iff hN1 hN2 hnorm hsep hK Γ hΓ hinv G G' D⟩
  · -- the orthogonal stabilizer: the traces of the words
    intro hO G G' D
    exact orthogonal_aligned_iff hN1 hN2 hnorm hJing hShitov hSprung₁ hSprung₂ hO G G' D
  · intro hSt m hmd k₁ k₂ hk h1 h2 t₀
    exact ⟨⟨wildDiagram S m k₁ k₂ t₀, wild_continuous m k₁ k₂ t₀,
      fun p p' => wild_aligned_iff hN1 hN2 hnorm hSt hmd hk h1 h2 t₀ p p'⟩,
      fun hm Y _ _ => wild_no_invariant hN1 hN2 hnorm hSt hm hmd hk h1 h2 t₀⟩

/-- Proposition 303. Stabilizer of RMS normalization. Let `ε > 0` and `N_ε(x) = x / √(‖x‖² / d + ε)`. 1. If
`N_ε ∘ A = B ∘ N_ε` for `A, B ∈ GL(d)`, then `B = A ∈ O(d)`. 2. The normalization `N_ε` satisfies the
contracts (N1) and (N2). 3. `St(N_ε) = O(d)`. -/
theorem rms_stabilizer (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    -- 1. `N_ε ∘ A = B ∘ N_ε` implies `B = A ∈ O(d)`
    (∀ A B : ResGL d,
      (∀ x, rmsNormalization d ε (A.1.mulVec x) = B.1.mulVec (rmsNormalization d ε x)) →
        B = A ∧ A.1 ∈ orthogonalMatrices d) ∧
    -- 2. the contracts (N1) and (N2)
    NormContractN1 (rmsNormalization d ε) ∧ NormContractN2 (rmsNormalization d ε) ∧
    -- 3. the stabilizer is the orthogonal group
    (∀ A : ResGL d, A ∈ normStabilizer d (rmsNormalization d ε) ↔ A.1 ∈ orthogonalMatrices d) :=
  ⟨rms_pair d ε hε, rms_n1 d ε hε, fun A B h => (rms_pair d ε hε A B h).1, rms_stab_iff d ε hε⟩

end

end LTIntRelease.LTInt.Ch3
