/- Chapter 3, Section 3.4 of the paper: "Families of admissible transformations".
Definitions 257, 262, 265, 268, 272; Proposition 258; Lemma 263; Proposition 264;
Theorem 266; Proposition 267; Theorem 269; Corollary 270; Theorem 273; Proposition 274; Proposition 275.
The remarks and examples (259, 260, 271) are not formalized. -/
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter03.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open Matrix
noncomputable section
universe u v w

/- Definition 257: `Representation.relativeSum` (`W_i = U_i + V_i`), `Representation.RelativeSpace`
(`Q_i = W_i / U_i`) and `Representation.relativeTransition` (the transition `Q_i → Q_j`) for two
representations of one set of labeled texts, with `U_i = X₀.affineReadings i`, `V_i = X₁.affineReadings i`;
for the adjacent boundaries `ℓ - 1` and `ℓ` of Definition 238: `Boundary.pred`,
`Boundary.TextFamily.pred`, `Boundary.relativeSum`, `Boundary.RelativeSpace`, all in
`Section04/Definitions.lean`. -/

/-- Proposition 258. Relative system of prefix quotients. `(Q_i)` is invariant under independent
admissible causal affine changes of coordinates on both boundaries; the inclusions `W_i ⊆ W_j` and
`U_i ⊆ U_j` for `i ≤ j` induce the natural transitions `Q_i → Q_j`, `w + U_i ↦ w + U_j`; the
transitions need not be injective. The invariance is stated for two arbitrary representations of one
set of texts (the representations of two adjacent boundaries are an instance of it, see
`Boundary.relativeSum`); the counterexample of item 3 is a pair of representations in which the
state of the next one is computed from the state of the previous one position by position. -/
theorem relative_prefix_quotients {Ω : Type u} {n : ℕ} {E₀ E₁ : Fin n → Type v}
    [∀ j, AddCommGroup (E₀ j)] [∀ j, Module ℝ (E₀ j)]
    [∀ j, AddCommGroup (E₁ j)] [∀ j, Module ℝ (E₁ j)]
    [∀ j, FiniteDimensional ℝ (E₀ j)] [∀ j, FiniteDimensional ℝ (E₁ j)] :
    -- 1. the system `(Q_i)` (the subspaces `U_i ⊆ W_i` of `H`) is invariant
    (independentAffineRecodings Ω E₀ E₁).IsInvariant
      (fun p : Representation Ω E₀ × Representation Ω E₁ => fun i : Fin n =>
        (p.1.affineReadings (i.val + 1), p.1.relativeSum p.2 (i.val + 1))) ∧
    -- 2. the inclusions induce the natural transitions `w + U_i ↦ w + U_j`
    (∀ (X₀ : Representation Ω E₀) (X₁ : Representation Ω E₁) (i j : ℕ), i ≤ j →
      ∃ (hW : X₀.relativeSum X₁ i ≤ X₀.relativeSum X₁ j)
        (_ : X₀.affineReadings i ≤ X₀.affineReadings j),
        ∃! φ : X₀.RelativeSpace X₁ i →ₗ[ℝ] X₀.RelativeSpace X₁ j,
          ∀ w : X₀.relativeSum X₁ i,
            φ (Submodule.Quotient.mk w) = Submodule.Quotient.mk (Submodule.inclusion hW w)) ∧
    -- 3. the transitions need not be injective
    ∃ (n' : ℕ) (Ω' : Type) (_ : Fintype Ω') (X₀ X₁ : Representation Ω' (fun _ : Fin n' => ℝ))
      (F : Fin n' → ℝ → ℝ), (∀ j ω, X₁.state j ω = F j (X₀.state j ω)) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ n' ∧
        ∃ (hW : X₀.relativeSum X₁ i ≤ X₀.relativeSum X₁ j)
          (hU : X₀.affineReadings i ≤ X₀.affineReadings j),
          ¬ Function.Injective (X₀.relativeTransition X₁ i j hW hU) :=
  ⟨relativeSystem_invariant, fun X₀ X₁ i j h => relativeTransition_exists_unique X₀ X₁ i j h,
    relativeTransition_not_injective⟩

/- Proposition 261 (complete invariants of the general channel actions) is standard linear algebra, as its
proof in the paper says, and is not proved here. -/

/- Definition 262: `upperTriangularInvertible` (the group `B_n`), `vectorFlag` (the vector-valued flag
`ℒ_i(M)`) and `scalarMixing` (the action `M ↦ M T`) in `Section04/Definitions.lean`. -/

/-- Lemma 263. Completeness of the vector-valued flag: the flag `(ℒ_i(M))_{i=1}^n` is a complete
invariant of the table `M` relative to scalar causal mixing. The rows of the table are indexed by an
arbitrary type `ρ` (in the paper by the `m d` pairs (text, channel)). -/
theorem vector_flag_complete {ρ : Type u} {n : ℕ} :
    (scalarMixing ρ n).IsCompleteInvariant
      (fun M : Matrix ρ (Fin n) ℝ => fun i : Fin n => vectorFlag M (i.val + 1)) :=
  vectorFlag_completeInvariant

/-- Proposition 264. Transfer of a causal flag by an orthogonal map. Let `0 = F_0 ⊆ ⋯ ⊆ F_n = V` be
a flag and `v_a` labeled vectors in a Euclidean space `V`, and let `F'_i`, `v'_a` be the same in a
Euclidean space `V'` of the same dimension. An orthogonal map `Q : V → V'` with `Q F_i = F'_i` and
`Q v_a = v'_a` exists if and only if (1) `dim G_i = dim G'_i` for all `i` and (2) for each `i` the
Gram matrices `(⟨Π_i v_a, Π_i v_b⟩)_{a,b}` and `(⟨Π'_i v'_a, Π'_i v'_b⟩)_{a,b}` coincide, where
`G_i = F_i ∩ F_{i-1}^⊥` and `Π_i` is the orthogonal projector onto `G_i`. The labels `a` run over an
arbitrary index type. -/
theorem orthogonal_flag_transfer {V : Type u} {V' : Type v} {ι : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    (hdim : Module.finrank ℝ V = Module.finrank ℝ V') (n : ℕ)
    (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥) (hFn : F n = ⊤) (hFm : ∀ i < n, F i ≤ F (i + 1))
    (F' : ℕ → Submodule ℝ V') (hF0' : F' 0 = ⊥) (hFn' : F' n = ⊤)
    (hFm' : ∀ i < n, F' i ≤ F' (i + 1)) (v : ι → V) (v' : ι → V') :
    (∃ Q : V ≃ₗᵢ[ℝ] V', (∀ i ≤ n, (F i).map Q.toLinearEquiv.toLinearMap = F' i) ∧
        ∀ a, Q (v a) = v' a) ↔
      -- 1. `dim G_i = dim G'_i`
      ((∀ i, 1 ≤ i → i ≤ n →
        Module.finrank ℝ (gradedPiece F i) = Module.finrank ℝ (gradedPiece F' i)) ∧
      -- 2. the Gram matrices of the projected vectors coincide
      ∀ i, 1 ≤ i → i ≤ n →
        (Matrix.of fun a b => @inner ℝ V _ (gradedProjection F i (v a)) (gradedProjection F i (v b))) =
          Matrix.of fun a b =>
            @inner ℝ V' _ (gradedProjection F' i (v' a)) (gradedProjection F' i (v' b))) :=
  orthogonal_flag_transfer_iff hdim n F hF0 hFn hFm F' hF0' hFn' hFm' v v'

/- Definition 265: `jointAction` (the action `M' = (I_m ⊗ C) M T`) and `jointActionWithSupports` in
`Section04/Definitions.lean`. -/

/-- Theorem 266. Joint channel-positional classification. 1. For a set `G` of channel maps (in the
paper a group `G ⊆ GL(d)`; the statement holds for every set, with the maps taken in `G ∩ GL(d)`),
two tables are equivalent if and only if there exists a single `C ∈ G` with
`ℒ_i(M') = (I_m ⊗ C) ℒ_i(M)` for all `i`. 2. For `G = O(d)`, two tables are equivalent if and only
if the traces of all words of length at most `L(d)` in the ordered family of the blocks `P_i^{ab}`
and their transposes coincide (`P_i` is the orthogonal projector onto `ℒ_i(M)`). 3, 4. In the
presence of supports `E` the condition `C E = E'` is added in the first item, and in the second the
matrices `e_a e_bᵀ` are added to the family. The cited theorems of other authors are hypotheses:
`OrthogonalSimilarityCriterion` (Jing, Corollary 2.3, with Specht and Wiegmann) and the estimates
`ShitovWordLength`, `SprungWordLengthFirst`, `SprungWordLengthSecond` of the length of the words; the
quadratic estimate `2 d² - 1` of the minimum is proved. -/
theorem joint_classification {m d n : ℕ} (G : Set (Matrix (Fin d) (Fin d) ℝ))
    (hJing : OrthogonalSimilarityCriterion) (hShitov : ShitovWordLength)
    (hSprung₁ : SprungWordLengthFirst) (hSprung₂ : SprungWordLengthSecond) :
    -- 1. equivalence if and only if one `C ∈ G` carries all the flags
    (∀ M M' : Matrix (Fin m × Fin d) (Fin n) ℝ,
      (jointAction m d n G).Equivalent M M' ↔
        ∃ C ∈ G, IsUnit C.det ∧ ∀ i : Fin n,
          vectorFlag M' (i.val + 1) =
            (vectorFlag M (i.val + 1)).map (Matrix.mulVecLin (channelKron C))) ∧
    -- 2. for `G = O(d)`: equality of the traces of the words of length at most `L(d)`
    (∀ (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ)
        (P P' : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ),
      (∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M (i.val + 1)) (P i)) →
      (∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M' (i.val + 1)) (P' i)) →
      ((jointAction m d n (orthogonalMatrices d)).Equivalent M M' ↔
        WordTracesAgree (blockFamily P) (blockFamily P') (wordLengthBound d))) ∧
    -- 3. with supports: the condition `C E = E'` is added in the first item
    (∀ (s : ℕ) (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ) (E E' : Matrix (Fin d) (Fin s) ℝ),
      (jointActionWithSupports m d n s G).Equivalent (M, E) (M', E') ↔
        ∃ C ∈ G, IsUnit C.det ∧ C * E = E' ∧ ∀ i : Fin n,
          vectorFlag M' (i.val + 1) =
            (vectorFlag M (i.val + 1)).map (Matrix.mulVecLin (channelKron C))) ∧
    -- 4. with supports: the matrices `e_a e_bᵀ` are added to the family of the second item
    (∀ (s : ℕ) (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ) (E E' : Matrix (Fin d) (Fin s) ℝ)
        (P P' : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ),
      (∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M (i.val + 1)) (P i)) →
      (∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M' (i.val + 1)) (P' i)) →
      ((jointActionWithSupports m d n s (orthogonalMatrices d)).Equivalent (M, E) (M', E') ↔
        WordTracesAgree (blockFamilyWithSupports P E) (blockFamilyWithSupports P' E')
          (wordLengthBound d))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M M'
    exact jointAction_equivalent_iff G M M'
  · intro M M' P P' hP hP'
    exact joint_orthogonal_iff hJing hShitov hSprung₁ hSprung₂ M M' P P' hP hP'
  · intro s M M' E E'
    exact jointActionWithSupports_equivalent_iff s G M M' E E'
  · intro s M M' E E' P P' hP hP'
    exact joint_supports_iff hJing hShitov hSprung₁ hSprung₂ M M' E E' P P' hP hP'

/- Definition 268 (contract) fixes a word of the text: a condition on the operators that is declared in
advance. In Lean such a condition is a hypothesis of the theorem. -/

/-- Proposition 267. Affine rigidity of independent addition. Let three continuous invertible maps
`C_x, C_y, C_z` align addition on the full product of independent arguments:
`C_y(x + z) = C_x(x) + C_z(z)` for all `x, z`. Then (1) the maps are affine with one and the same
invertible linear part, and (2) the shift of `C_y` equals the sum of the shifts of `C_x`, `C_z`
(the shift of an affine map is determined by the map: it is the value at `0`, for any splitting into a
linear part and a shift). The spaces are real normed spaces. -/
theorem affine_rigidity {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Cx Cy Cz : E → F) (hx : Continuous Cx) (hy : Continuous Cy) (hz : Continuous Cz)
    (bx : Function.Bijective Cx) (by' : Function.Bijective Cy) (bz : Function.Bijective Cz)
    (h : ∀ x z, Cy (x + z) = Cx x + Cz z) :
    -- 1. affine with one and the same invertible linear part
    (∃ (A : E ≃ₗ[ℝ] F) (ax ay az : F),
      (∀ x, Cx x = A x + ax) ∧ (∀ y, Cy y = A y + ay) ∧ (∀ z, Cz z = A z + az)) ∧
    -- 2. the shift of `C_y` is the sum of the shifts of `C_x` and `C_z`
    (∀ (Ax Ay Az : E →ₗ[ℝ] F) (ax ay az : F),
      (∀ x, Cx x = Ax x + ax) → (∀ y, Cy y = Ay y + ay) → (∀ z, Cz z = Az z + az) →
        ay = ax + az) :=
  affineRigidity_aux Cx Cy Cz hx hy hz bx by' bz h

/-- Theorem 269. The group of causal shifts and its complete invariant. The first `k` positions are
the fixed reference positions, the late positions `i > k` admit the corrections
`p_i(x) = ∑_{j=2}^k B_{ij} (v(x_j) - v(x_1))` with free linear coefficients `B_{ij} : ℝ^r → E`, and the
admissible domain `D` of the states of the sequence is preserved (`hD`). 1. The maps
`g_B(x) = x + p_B(x)` act on `D` as the additive group of the coefficients: `g_B ∘ g_C = g_{B+C}`,
`g_B⁻¹ = g_{-B}`, each `g_B` is a bijection of `D`. 2. For the same supports (the states of the
reference positions) the late tables `(Z_i)_{i>k}` and `(Z'_i)_{i>k}` of a finite family `Ω` of labeled
texts are carried into each other by this action if and only if `Z_i Π = Z'_i Π` for all `i > k`,
where `Π` is the orthogonal projector onto `ker H_*`. The positions are numbered from `0` in Lean. The
assumptions of the paper on the declared profile (the freedom of the coefficients, the
compensating correction at the next step) are not needed for the statement about the maps and
tables, and are not assumed. -/
theorem causal_shift_group {n : ℕ} [NeZero n] {E : Type v} [AddCommGroup E] [Module ℝ E]
    {k r : ℕ} (v : E → (Fin r → ℝ)) (D : Set (Fin n → E))
    (hD : ∀ (B : ShiftCoefficients n E k r), ∀ x ∈ D, shiftMap v B x ∈ D)
    {Ω : Type u} [Fintype Ω] :
    -- 1. an action of the additive group of the coefficients on the admissible domain
    ((∀ B : ShiftCoefficients n E k r, Set.BijOn (shiftMap v B) D D) ∧
      (∀ B C : ShiftCoefficients n E k r,
        Set.EqOn (shiftMap v B ∘ shiftMap v C) (shiftMap v (B + C)) D) ∧
      (∀ B : ShiftCoefficients n E k r,
        Set.EqOn (shiftMap v (-B) ∘ shiftMap v B) id D ∧
          Set.EqOn (shiftMap v B ∘ shiftMap v (-B)) id D)) ∧
    -- 2. the late tables are carried into each other if and only if `Z_i Π = Z'_i Π`
    (∀ (X X' : Representation Ω (fun _ : Fin n => E)),
      (∀ (j : Fin n) (ω : Ω), j.val < k → X'.state j ω = X.state j ω) →
      ∀ Pr : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ),
        IsOrthogonalProjectorOnto (LinearMap.ker (X.referenceTable (k := k) v)) Pr →
        ((∃ B : ShiftCoefficients n E k r, ∀ (ω : Ω) (i : Fin n), k ≤ i.val →
            X'.state i ω = shiftMap v B (X.fullState ω) i) ↔
          ∀ i : Fin n, k ≤ i.val → (X.stateTable i).comp Pr = (X'.stateTable i).comp Pr)) :=
  ⟨shiftMaps_action v D hD, fun X X' _ Pr hPr => lateTables_iff v X X' Pr hPr⟩

/-- Corollary 270. The affine hull is not universal. Let `f(t) = v(t e)` satisfy
`f(2) - f(1) ≠ f(1) - f(0)` and let `e, u` be independent directions. Consider the texts of length
`3` with the states `t₁ e, t₂ e, t₃ e`, `t_j ∈ {0, 1, 2}` (27 texts), and the shift
`x'_3 = t₃ e + u (f(t₂) - f(t₁))` of the late position with the first two positions unchanged.
1. The affine hull has dimension `4` before the shift and `5` after it. 2. The relations `K_i` and
the algebras `A_i` are preserved. 3. The affine hulls coincide after adding the space of shifts
`ℝ (f(t₂) - f(t₁))`. 4. The class of `t₃` in the affine hull after the shift remains nonzero modulo
this space and the constants. -/
theorem affine_hull_not_universal {E : Type v} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : E → ℝ) (f : ℝ → ℝ) (e u : E) (hfv : ∀ t : ℝ, f t = v (t • e))
    (hind : LinearIndependent ℝ ![e, u]) (hf : f 2 - f 1 ≠ f 1 - f 0) :
    -- 1. the dimension of the affine hull of the prefix of length `3`
    (Module.finrank ℝ ((threePointRep e).affineReadings 3) = 4 ∧
      Module.finrank ℝ ((threePointShifted f e u).affineReadings 3) = 5) ∧
    -- 2. the relations `K_i` and the algebras `A_i` are preserved
    (∀ i : ℕ, (threePointRep e).distinguishability i = (threePointShifted f e u).distinguishability i ∧
      (threePointRep e).distinctionAlgebra i = (threePointShifted f e u).distinctionAlgebra i) ∧
    -- 3. the affine hulls coincide after adding the space of shifts
    ((threePointRep e).affineReadings 3 ⊔ threePointShiftSpace f =
      (threePointShifted f e u).affineReadings 3 ⊔ threePointShiftSpace f) ∧
    -- 4. the class of `t₃` modulo the shifts and the constants is nonzero
    ((fun ω : Fin 3 → Fin 3 => ((ω 2 : ℕ) : ℝ)) ∈ (threePointShifted f e u).affineReadings 3 ∧
      (fun ω : Fin 3 → Fin 3 => ((ω 2 : ℕ) : ℝ)) ∉
        threePointShiftSpace f ⊔ Submodule.span ℝ {(1 : (Fin 3 → Fin 3) → ℝ)}) := by
  have he : e ≠ 0 := by simpa using hind.ne_zero 0
  have hli := hullFamily_li f hf
  have hli4 : LinearIndependent ℝ (hullFamily f ∘ Fin.castSucc : Fin 4 → _) :=
    hli.comp Fin.castSucc (Fin.castSucc_injective 4)
  have hK : ∀ i : ℕ, (threePointRep e).distinguishability i =
      (threePointShifted f e u).distinguishability i := by
    intro i
    ext ⟨p, q⟩
    exact prefix_eq_iff f e u he i p q
  refine ⟨⟨?_, ?_⟩, fun i => ⟨hK i, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  -- 1. the dimensions `4` and `5`
  · rw [affine_rep_eq f e u hind, finrank_span_eq_card hli4]
    simp
  · rw [affine_shifted_eq f e u hind, finrank_span_eq_card hli]
    simp
  -- 2. the algebras `A_i` coincide, since the relations `K_i` do
  · apply Subalgebra.ext
    intro g
    show (∀ p ∈ (threePointRep e).distinguishability i, g p.1 = g p.2) ↔
      ∀ p ∈ (threePointShifted f e u).distinguishability i, g p.1 = g p.2
    rw [hK i]
  -- 3. the affine hulls coincide after adding the space of shifts
  · have hsp : threePointShiftSpace f = Submodule.span ℝ {gfun f} := rfl
    rw [affine_rep_eq f e u hind, affine_shifted_eq f e u hind, hsp]
    apply le_antisymm
    · exact sup_le_sup_right (Submodule.span_mono (Set.range_comp_subset_range _ _)) _
    · refine sup_le (Submodule.span_le.2 ?_) le_sup_right
      rintro _ ⟨k, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
      · have h4 : hullFamily f (Fin.last 4) = gfun f := hullFamily_four f
        rw [h4]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  -- 4. the class of `t₃`: it lies in the hull after the shift, and not in the shifts and constants
  · rw [affine_shifted_eq f e u hind]
    exact Submodule.subset_span ⟨3, rfl⟩
  · intro hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h0 := congrFun hxy (pt 0 0 0)
    have h1 := congrFun hxy (pt 0 0 1)
    simp [pt] at h0 h1
    linarith

/- Definition 272: `Probes` and `Representation.Reader.probeRow` in `Section04/Definitions.lean`. -/

/-- Theorem 273. Necessity of preserving the reading interface. Let the permitted one-dimensional
readers `R` of a prefix of a representation give, on `d ≥ 2` probes, the rows `e₁ᵀ` and `e₂ᵀ`, and
let `q ≥ 2` output directions be free. Then on the late tables `Z ∈ ℝ^{q × d}` the relation "there
exist one aligned one-dimensional reader and one admissible shift" (`readerShiftRelation`) may be
nontransitive: for `Z_A = e₁ e₁ᵀ`, `Z_B = 0`, `Z_C = e₂ e₂ᵀ` the tables `Z_A, Z_B` and `Z_B, Z_C`
are related and `Z_A, Z_C` are not. -/
theorem reading_interface_necessity {Ω : Type u} {n : ℕ} {E : Fin n → Type v} {X : Representation Ω E}
    {i : ℕ} {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (P : Probes Ω d)
    (R : Set (X.Reader i ℝ)) (r₁ r₂ : X.Reader i ℝ) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hr₁ : r₁.probeRow P = Pi.single ⟨0, by omega⟩ 1)
    (hr₂ : r₂.probeRow P = Pi.single ⟨1, by omega⟩ 1) :
    ∃ ZA ZB ZC : Matrix (Fin q) (Fin d) ℝ,
      ZA = Matrix.vecMulVec (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1) ∧
      ZB = 0 ∧
      ZC = Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) ∧
      readerShiftRelation q d ((fun r : X.Reader i ℝ => r.probeRow P) '' R) ZA ZB ∧
      readerShiftRelation q d ((fun r : X.Reader i ℝ => r.probeRow P) '' R) ZB ZC ∧
      ¬ readerShiftRelation q d ((fun r : X.Reader i ℝ => r.probeRow P) '' R) ZA ZC := by
  have m₁ : (Pi.single ⟨0, by omega⟩ 1 : Fin d → ℝ) ∈ (fun r : X.Reader i ℝ => r.probeRow P) '' R :=
    ⟨r₁, h₁, hr₁⟩
  have m₂ : (Pi.single ⟨1, by omega⟩ 1 : Fin d → ℝ) ∈ (fun r : X.Reader i ℝ => r.probeRow P) '' R :=
    ⟨r₂, h₂, hr₂⟩
  obtain ⟨t₁, t₂, t₃⟩ := readerShiftRelation_nontransitive hq hd _ m₁ m₂
  exact ⟨_, _, _, rfl, rfl, rfl, t₁, t₂, t₃⟩

/-- Proposition 274. Saturation under a causal linear action. Let `A ⊆ H^n` be the space of joint
shifts and `G ⊆ B` a permitted group of invertible lower triangular matrices acting on the tuples by
positions. 1. The group generated by `G` and the shifts `τ_a(m) = m + a`, `a ∈ A`, contains the
translations by the elements of `A_sat = span{B a : B ∈ G, a ∈ A}`. 2. For the full lower triangular
group `B` the space `A_sat` equals `D_1 × ⋯ × D_n`, `D_i = ∑_{j ≤ i} pr_j A`. The space `H` is any
real vector space (in the paper `H = ℝ^Ω`). -/
theorem causal_saturation {n : ℕ} {H : Type u} [AddCommGroup H] [Module ℝ H]
    (A : Submodule ℝ (Fin n → H)) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (hG : G ≤ lowerTriangularGroup n) :
    -- 1. the generated group contains the translations of `A_sat`
    (∀ t ∈ saturationSpace G A, translation t ∈ generatedShiftGroup G A) ∧
    -- 2. for the full lower triangular group `A_sat = D_1 × ⋯ × D_n`
    saturationSpace (lowerTriangularGroup n) A = Submodule.pi Set.univ (pastProjections A) :=
  ⟨translation_mem_generated G A, saturationSpace_lower A⟩

/-- Proposition 275. Shifts with nested denominators. Let `D_1 ⊆ ⋯ ⊆ D_n ⊆ H` be fixed subspaces
and let the action on the tuples be `m'_i = ∑_{j ≤ i} B_{ij} m_j + f_i` with an invertible lower
triangular scalar matrix `(B_{ij})` and `f_i ∈ D_i`. The tuples `m` and `m'` lie in one orbit if and
only if `D_i + span(m_1, …, m_i) = D_i + span(m'_1, …, m'_i)` for all `i`. -/
theorem nested_denominators {n : ℕ} {H : Type u} [AddCommGroup H] [Module ℝ H]
    (D : Fin n → Submodule ℝ H) (hD : Monotone D) (m m' : Fin n → H) :
    (∃ B : Matrix (Fin n) (Fin n) ℝ, B.BlockTriangular OrderDual.toDual ∧ IsUnit B.det ∧
        ∃ f : Fin n → H, (∀ i, f i ∈ D i) ∧
          ∀ i, m' i = ∑ j ∈ Finset.Iic i, B i j • m j + f i) ↔
      ∀ i : Fin n, D i ⊔ Submodule.span ℝ (m '' Set.Iic i) =
        D i ⊔ Submodule.span ℝ (m' '' Set.Iic i) :=
  ⟨fun ⟨B, hB, hu, f, hf, h⟩ i => nested_flags_of_exists D hD m m' B hB hu f hf h i,
    fun h => nested_exists_of_flags D hD m m' h⟩

end

end LTIntRelease.LTInt.Ch3
