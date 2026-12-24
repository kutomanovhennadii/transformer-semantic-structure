/- Chapter 1, Section 1.2 of the paper: "Components of the Computation".
Definition 11, Definition 13, Lemma 15, Proposition 16, Definition 17, Definition 19, Proposition 21. -/
import LTIntRelease.Chapter01.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open LTIntRelease.LTabs.A04 (Normalizer atomic)
open MeasureTheory
noncomputable section

/-! ### Definition 11. Positional interface -/

/- Definition 11: `PositionalInterface` (with `initialState`, `FullCausal`, `scoreRow`, `valueRow`) in
`Section02/Definitions.lean`; its head is `LTIntRelease.LTabs.A03.PositionHead` in
`Support/LTabs/A03/Position.lean`. -/

/-! ### Definition 13. Normalization and aggregation of attention -/

/- Definition 13: the normalizer `LTIntRelease.LTabs.A04.Normalizer` and its symmetry
`LTIntRelease.LTabs.A04.Normalizer.Symmetric` in `Support/LTabs/A04/Normalizer.lean`; `weightedSum`,
`aggregate`, `IsPositiveBranch`, `PositiveBranch`, `positiveAggregate`, `softmaxNormalizer` and
`PositionalInterface.aggregate` in `Section02/Definitions.lean`. -/

/-! ### Lemma 15. Properties of the aggregate -/

/-- Lemma 15. Properties of the aggregate `Z_i` of a head with the permitted set `J` (a finite set of
positions): 1. for a symmetric normalizer a constant score row gives the weights `1/|J|`; 2. the aggregate
lies in the convex hull of the values; 3. in the positive branch, with `C¹` potentials and `C¹` values (as
functions of an argument `x` on a domain `D` of a normed space), the aggregate is `C¹` on `D`; 4. if the weights and the values
depend only on the states of the positions of a set `S`, so does the aggregate (the weights and the values
are functions of the pair of a state and parameters on the admissible pairs `U`). -/
theorem aggregate_properties {ι : Type*} [DecidableEq ι] (J : Finset ι)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {E : Fin n → Type*} {Θ : Type*} :
    -- 1. a constant score row gives equal weights
    (∀ N : Normalizer J, N.Symmetric → ∀ (c : ℝ) (j : J), N.row (fun _ => c) j = 1 / (J.card : ℝ)) ∧
    -- 2. the aggregate lies in the convex hull of the values
    (∀ (N : Normalizer J) (s : J → ℝ) (v : J → V), aggregate N s v ∈ convexHull ℝ (Set.range v)) ∧
    -- 3. in the positive branch, `C¹` potentials and `C¹` values give a `C¹` aggregate
    (∀ (N : Normalizer J) (w : (J → ℝ) → J → ℝ), IsPositiveBranch N w →
      ∀ (s : X → J → ℝ) (v : X → J → V) (D : Set X),
        (∀ j, ContDiffOn ℝ 1 (fun x => w (s x) j) D) → (∀ j, ContDiffOn ℝ 1 (fun x => v x j) D) →
          ContDiffOn ℝ 1 (fun x => aggregate N (s x) (v x)) D) ∧
    -- 4. the aggregate depends only on the states on which its weights and values depend
    (∀ (U : Set (State E × Θ)) (S : Set (Fin n)) (a : State E × Θ → J → ℝ)
      (v : State E × Θ → J → V),
      (∀ z ∈ U, ∀ z' ∈ U, z.2 = z'.2 → (∀ k ∈ S, z.1 k = z'.1 k) → a z = a z') →
      (∀ z ∈ U, ∀ z' ∈ U, z.2 = z'.2 → (∀ k ∈ S, z.1 k = z'.1 k) → v z = v z') →
        ∀ z ∈ U, ∀ z' ∈ U, z.2 = z'.2 → (∀ k ∈ S, z.1 k = z'.1 k) →
          weightedSum (a z) (v z) = weightedSum (a z') (v z')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN c j
    exact constant_row J N hN c j
  · intro N s v
    exact aggregate_mem_convexHull N s v
  · intro N w hw s v D hp hv
    exact aggregate_contDiffOn_domain N w hw s v D hp hv
  · intro U S a v ha hv z hz z' hz' hθ hS
    unfold weightedSum
    rw [ha z hz z' hz' hθ hS, hv z hz z' hz' hθ hS]

/-! ### Proposition 16. Measure representation -/

/-- Proposition 16. Let `J` be a nonempty finite set of positions, `p_j = (j, f_j)` the labeled atoms, `m_j > 0`
their initial masses and `ω` a potential with `w_j = ω(p_j) > 0`. For the measure `μ = ∑ m_j δ_{p_j}` and the
reweighted measure `ν` with `dν = ω dμ / ∫ ω dμ`: 1. `ν({p_j}) = m_j w_j / ∑ m_k w_k`; 2. `∫ v dν =
∑ ν({p_j}) v(p_j)`; 3. for `m_j = 1/|J|` the integral is the aggregate of the positive branch of attention
with the potentials `w_j` and the values `v_{ij} = v(p_j)`. -/
theorem measure_representation {I Φ : Type*} [DecidableEq I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace Φ] [MeasurableSingletonClass Φ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : Finset I) (hJ : J.Nonempty) (f : I → Φ) (m : I → ℝ) (hm : ∀ j ∈ J, 0 < m j)
    (ω : I × Φ → ℝ) (hω : ∀ j ∈ J, 0 < ω (j, f j))
    (μ ν : Measure (I × Φ)) (hμ : μ = atomic J (fun j => (j, f j)) m) (hν : ν = reweighted μ ω) :
    -- 1. the mass of each atom after the reweighting
    (∀ j ∈ J, ν {(j, f j)} =
      ENNReal.ofReal (m j * ω (j, f j) / ∑ k ∈ J, m k * ω (k, f k))) ∧
    -- 2. the integral of a function on the atoms
    (∀ v : I × Φ → F, ∫ y, v y ∂ν = ∑ j ∈ J, (ν {(j, f j)}).toReal • v (j, f j)) ∧
    -- 3. the uniform initial masses give the aggregate of the positive branch
    ((∀ j ∈ J, m j = 1 / (J.card : ℝ)) → ∀ v : I × Φ → F,
      ∫ y, v y ∂ν = positiveAggregate (fun j : J => ω (j, f j)) (fun j : J => v (j, f j))) := by
  subst hμ
  have hp : Function.Injective (fun j : I => ((j, f j) : I × Φ)) :=
    LTIntRelease.LTabs.A04.marked_injective f
  have hν' : ν = atomic J (fun j => (j, f j))
      (LTIntRelease.LTabs.A04.weight J (fun j => m j * ω (j, f j))) := by
    rw [hν]
    exact reweighted_atomic J hJ (fun j => (j, f j)) m ω hm hω
  have hpos : ∀ j ∈ J, 0 < LTIntRelease.LTabs.A04.weight J (fun j => m j * ω (j, f j)) j :=
    fun j hj => LTIntRelease.LTabs.A04.weight_pos J hJ _
      (fun k hk => mul_pos (hm k hk) (hω k hk)) j hj
  have hnn : ∀ j ∈ J, 0 ≤ m j * ω (j, f j) / ∑ k ∈ J, m k * ω (k, f k) :=
    fun j hj => (hpos j hj).le
  have h1 : ∀ j ∈ J, ν {(j, f j)} =
      ENNReal.ofReal (m j * ω (j, f j) / ∑ k ∈ J, m k * ω (k, f k)) := by
    intro j hj
    rw [hν']
    exact LTIntRelease.LTabs.A04.atomic_singleton J _ _ hp j hj
  have h2 : ∀ v : I × Φ → F,
      ∫ y, v y ∂ν = ∑ j ∈ J, (ν {(j, f j)}).toReal • v (j, f j) := by
    intro v
    have hI : ∫ y, v y ∂ν = LTIntRelease.LTabs.A04.avg J
        (LTIntRelease.LTabs.A04.weight J (fun j => m j * ω (j, f j))) (fun j => v (j, f j)) := by
      rw [hν']
      exact LTIntRelease.LTabs.A04.atomic_integral J _ _ (fun j hj => (hpos j hj).le) v
    rw [hI]
    unfold LTIntRelease.LTabs.A04.avg
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h1 j hj, ENNReal.toReal_ofReal (hnn j hj)]
    rfl
  refine ⟨h1, h2, ?_⟩
  intro hmJ v
  rw [h2 v]
  have hc : (0 : ℝ) < J.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hW : 0 < ∑ k ∈ J, ω (k, f k) := Finset.sum_pos (fun k hk => hω k hk) hJ
  have e : ∀ j ∈ J, (ν {(j, f j)}).toReal = ω (j, f j) / ∑ k ∈ J, ω (k, f k) := by
    intro j hj
    rw [h1 j hj, ENNReal.toReal_ofReal (hnn j hj)]
    have hs : ∑ k ∈ J, m k * ω (k, f k) = (1 / (J.card : ℝ)) * ∑ k ∈ J, ω (k, f k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [hmJ k hk]
    rw [hs, hmJ j hj]
    field_simp
  unfold positiveAggregate weightedSum
  have hW' : ∑ k : J, ω (k, f k) = ∑ k ∈ J, ω (k, f k) :=
    Finset.sum_coe_sort J (fun k => ω (k, f k))
  simp only [hW']
  rw [Finset.sum_coe_sort J (fun j => (ω (j, f j) / ∑ k ∈ J, ω (k, f k)) • v (j, f j))]
  exact Finset.sum_congr rfl fun j hj => by rw [e j hj]

/-! ### Definition 17. Composition of the components of the computation and shared parameters -/

/- Definition 17: `mergeHeads`, `mergedOutput`, `outputProjection`, `localMap`, `IsLocalOn`, `residual` and
`SharedParameters` in `Section02/Definitions.lean`. -/

/-! ### Definition 19. The normalizations RMSNorm and LayerNorm -/

/- Definition 19: `normMap`, `centeringMatrix`, `centering`, `rmsNorm` and `layerNorm` in
`Section02/Definitions.lean`. -/

/-! ### Proposition 21. Positional signal of the start token -/

/-- Proposition 21. Positional signal of the start token. First, abstractly: if a head has a full causal
mask, equal scores, a symmetric normalizer, and its values read the indicator of the start token `bos`
(which stands exactly at the first position) as a vector `u`, then its aggregate is `(1/i) u`, `i` counted
from one, and with an output projection `O` that takes `u` to the vector `e` of the free coordinate the head
adds exactly `(1/i) e` to the state. Second, this is realized in a block with RMS normalization
(with `ε > 0`) before attention and with zero output of the fully connected part, for an arbitrary
symmetric normalizer: for the choice of token embeddings, which are unit vectors that do not use the
free coordinate `free`, and of the head matrices, the block adds exactly `1/i` to the free coordinate and
changes nothing else, for all lengths and all texts with the start token exactly at the first position. -/
theorem bos_signal {n : ℕ} {Token X Q K V Θ : Type*} [DecidableEq Token] [AddCommGroup X]
    [Module ℝ X] [AddCommGroup V] [Module ℝ V] :
    -- a single head writes the signal `1/i` into the free coordinate
    (∀ (A : PositionalInterface n Token X Q K V Θ) (N : ∀ i, Normalizer (A.allowed i)),
      (∀ i, (N i).Symmetric) → A.FullCausal →
      ∀ (a : Fin n → Token) (bos : Token) (θ : Θ) (x : Fin n → X) (u : V),
        (∀ j, a j = bos ↔ j.val = 0) →
        (∀ i, ∃ c : ℝ, ∀ j : A.allowed i, A.scoreRow x θ i j = c) →
        (∀ i (j : A.allowed i), A.valueRow x θ i j = if a j = bos then u else 0) →
        ∀ i, A.aggregate N x θ i = (1 / ((i : ℕ) + 1 : ℝ)) • u ∧
          ∀ (O : V →ₗ[ℝ] X) (e : X), O u = e →
            x i + O (A.aggregate N x θ i) = x i + (1 / ((i : ℕ) + 1 : ℝ)) • e) ∧
    -- the realization in a block with RMS normalization before attention
    (∀ (d q v : ℕ), 0 < v → ∀ {T : Type} [DecidableEq T] (coord : T → Fin d),
      Function.Injective coord → ∀ (free : Fin d), (∀ t, coord t ≠ free) → ∀ (bos : T) (ε : ℝ), 0 < ε →
      ∃ (E : T → Fin d → ℝ) (H : HeadMatrices d q v),
        (∀ t, E t = Pi.single (coord t) 1 ∧ E t free = 0) ∧
        ∀ (Nrm : (n : ℕ) → (i : Fin n) → Normalizer (Finset.Iic i)), (∀ n i, (Nrm n i).Symmetric) →
        ∀ (n : ℕ) (a : Fin n → T), (∀ j, a j = bos ↔ j.val = 0) → ∀ (i : Fin n) (c : Fin d),
          (PreNormBlock.mk (fun _ => 1) (fun _ => 0) H (fun _ => 0)).output ε
            (fun _ i => Finset.Iic i) Nrm (fun j => E (a j)) i c =
            E (a i) c + if c = free then 1 / ((i : ℕ) + 1 : ℝ) else 0) := by
  refine ⟨?_, ?_⟩
  · intro A N hN hm a bos θ x u hbos hs hv i
    have h := bos_abstract A N hN hm a bos θ x u hbos hs hv i
    refine ⟨h, fun O e he => ?_⟩
    rw [h, map_smul, he]
  · intro d q v hv T inst coord hcoord free hfree bos ε hε
    exact block_bos_output d q v hv coord hcoord free hfree bos ε hε

end
end LTIntRelease.LTInt.Ch1
