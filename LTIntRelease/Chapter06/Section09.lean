/- Chapter 6, Section 6.9 of the paper: "What Remains Unknown under an Exact Prediction".
Theorem 668 `two_signs_for_one_law`, Proposition 669 `detection_of_dependence`, Proposition 671
`exact_update_of_an_affine_reader`, Proposition 672 `accumulated_term_on_a_late_interval`. Lemma 670 is the known
Möbius inversion on the lattice of subsets and is not formalized here. -/
import LTIntRelease.Chapter06.Section09.Lemmas
import LTIntRelease.Chapter08.Section09.Lemmas

namespace LTIntRelease.LTInt.Ch6
open Finset Support
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section
universe u v

/-! ### Theorem 668. Two signs for one law -/

set_option maxHeartbeats 1000000 in
/-- Theorem 668. Two signs for one law. `P` is the finite table of natural prefixes with the weights `ω` and the laws
`q`, `T` a table of natural logits, `𝒬` the lower prefixes of one length `m` and their continuations; `H` is orthogonal
to the functions of the symbol at one position. Condition 1 (the separating code, the record of `r` coordinates, the
interpolation and the free output) is proved for the transformer of three blocks. Condition 2 is `hΔ`: the correction
`Δ` of the logits has the observed projection `Q_H Y_*` and is zero where `h(x) = 0`. The two configurations differ only
by the output matrices `Up` and `Um`; the record `Z_A` is the message of the marked position `m`. The upper computation
reads the record through one coordinate that vanishes together with `h(x)`; the other coordinates give the full rank.
The vocabulary has at least two symbols: otherwise all laws coincide. -/
theorem two_signs_for_one_law {A X C O S₀ : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype C] [Nonempty C]
    [Fintype O] [DecidableEq O] [Nontrivial O] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (𝒬 : Ch5.RowPrefixes A X C) (P : Finset (List A)) (hP : ∀ p ∈ P, Ch5.Admissible 𝒬.bos p)
    (hx : ∀ p, 𝒬.x₂ p ∈ P) (ω : List A → ℝ) (hω : ∀ p ∈ P, 0 < ω p) (q : List A → O → ℝ)
    (hq : ∀ p ∈ P, ∀ o, 0 < q p o) (hq1 : ∀ p ∈ P, ∑ o, q p o = 1) (T : List A → O → ℝ)
    (hT : ∀ p ∈ P, Ch5.softmax (T p) = q p) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {ν : C → ℝ} (hν : ∀ c, 0 < ν c)
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    (hH : ∀ (i : Fin r) (j : ℕ) (g : Option A → ℝ), ∑ x, μ x * H.h i x * g (𝒬.x₁ x)[j]? = 0)
    (K : C → (O → ℝ) →ₗ[ℝ] E) (ha : 0 < tableNorm μ ν (H.Q ν (observed K fun p => T (𝒬.x₂ p))))
    (hΔ : ∃ Δ : X × C → O → ℝ, (∀ p, (∀ i, H.h i p.1 = 0) → Δ p = 0) ∧
      H.Q ν (observed K Δ) = H.Q ν (observed K fun p => T (𝒬.x₂ p))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 3 → ℕ) (θ₁ : Theta A O d 3 w) (Up Um : O → Fin (d + 1) → ℝ),
      -- 1. common lower weights, one natural law, full rank of the record on `H`
      (∀ U ∈ ({Up, Um} : Set (O → Fin (d + 1) → ℝ)),
        (∀ p ∈ P, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p = T p) ∧
        LinearIndependent ℝ fun i : Fin r => ∑ x, (μ x * H.h i x) •
          (Ch5.transformer ε (Ch5.withOutput θ₁ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1)) ∧
      -- 2. the opposite signs of the participation
      recordParticipation (Ch5.transformer ε (Ch5.withOutput θ₁ Up)) 𝒬 H ν K =
        tableNorm μ ν (H.Q ν (observed K fun p => T (𝒬.x₂ p))) ∧
      recordParticipation (Ch5.transformer ε (Ch5.withOutput θ₁ Um)) 𝒬 H ν K =
        -tableNorm μ ν (H.Q ν (observed K fun p => T (𝒬.x₂ p))) ∧
      -- 3. both configurations are global minima of the cross-entropy
      (∀ U ∈ ({Up, Um} : Set (O → Fin (d + 1) → ℝ)),
        IsMinOn (crossEntropy ε P ω q) Set.univ (Ch5.toPar (Ch5.withOutput θ₁ U))) ∧
      -- 4. open regions of starts near them from which training attains exact solutions of the same sign
      ∃ η₀ > 0, ∃ Vp Vm : Set (Ch5.ParSpace A O d 3 w),
        (IsOpen Vp ∧ Ch5.toPar (Ch5.withOutput θ₁ Up) ∈ closure Vp ∧ ∀ θ ∈ Vp,
          Ch5.Attains (crossEntropy ε P ω q) η₀ {θ | Ch5.IsExact ε P q θ ∧
            0 < recordParticipation (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K} θ) ∧
        IsOpen Vm ∧ Ch5.toPar (Ch5.withOutput θ₁ Um) ∈ closure Vm ∧ ∀ θ ∈ Vm,
          Ch5.Attains (crossEntropy ε P ω q) η₀ {θ | Ch5.IsExact ε P q θ ∧
            recordParticipation (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K < 0} θ := by
  obtain ⟨Δ, hΔ0, hΔQ⟩ := hΔ
  have hμ' : ∀ x, 0 ≤ μ x := fun x => (hμ x).le
  have hν' : ∀ c, 0 ≤ ν c := fun c => (hν c).le
  -- the scalar code and the removal of the projection
  obtain ⟨c, hc⟩ := exists_separating_combination H.h
  obtain ⟨ξ, hξ⟩ : ∃ ξ : X → ℝ, ∀ x, ξ x = ∑ i, c i * H.h i x := ⟨_, fun _ => rfl⟩
  obtain ⟨rem, hrem⟩ : ∃ rem : (X → ℝ) → X → ℝ, ∀ g x, rem g x = g x - H.proj g x := ⟨_, fun _ _ => rfl⟩
  have hr1 : ∀ (j : ℕ) (g : Option A → ℝ) x, rem (fun x => g (𝒬.x₁ x)[j]?) x = g (𝒬.x₁ x)[j]? := by
    intro j g x
    have h1 : H.proj (fun x => g (𝒬.x₁ x)[j]?) x = 0 := sum_eq_zero fun i _ => by
      show H.h i x * ∑ y, μ y * H.h i y * g (𝒬.x₁ y)[j]? = 0
      rw [hH, mul_zero]
    rw [hrem, h1, sub_zero]
  have hr2 : ∀ a x, rem (fun x => a * ξ x) x = 0 := by
    intro a x
    have h1 : ∀ j, ∑ y, μ y * H.h j y * (a * ξ y) = a * c j := by
      intro j
      have h2 : ∀ y, μ y * H.h j y * (a * ξ y) = ∑ i, a * c i * (μ y * (H.h j y * H.h i y)) := fun y => by
        rw [hξ, mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [sum_congr rfl fun y _ => h2 y, sum_comm, sum_eq_single j]
      · rw [← mul_sum, H.orthonormal, if_pos rfl, mul_one]
      · intro i _ hi
        rw [← mul_sum, H.orthonormal, if_neg hi.symm, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    have h3 : H.proj (fun x => a * ξ x) x = a * ξ x := by
      show ∑ j, H.h j x * ∑ y, μ y * H.h j y * (a * ξ y) = a * ξ x
      rw [hξ, mul_sum]
      exact sum_congr rfl fun j _ => by rw [h1]; ring
    rw [hrem, h3, sub_self]
  obtain ⟨d, w, θ₀, θ₁, hA⟩ := Ch5.exists_acquire_rows (O := O) 𝒬 ξ H.h (fun x h => hc x ((hξ x).symm.trans h)) rem
    hr1 hr2 P hP hx hε
  -- the output matrices for the correction `s Δ`
  have hinj : Function.Injective 𝒬.x₂ := 𝒬.inj
  have key : ∀ s : ℝ, ∃ U : O → Fin (d + 1) → ℝ,
      (∀ p ∈ P, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p = T p) ∧
      ∀ p, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).responseCut 𝒬.m
        (removedMessages (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H p.1) (𝒬.x₂ p) = T (𝒬.x₂ p) - s • Δ p := by
    intro s
    obtain ⟨U, h1, h2, -, -⟩ := hA.table T (Function.extend 𝒬.x₂ (fun p => T (𝒬.x₂ p) - s • Δ p) 0)
    refine ⟨U, h1, fun p => ?_⟩
    have h3 : removedMessages (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H p.1 = fun k j i =>
        rem (fun x => (Ch5.transformer ε (Ch5.withOutput θ₁ U)).sent (𝒬.x₁ x) k j i) p.1 := by
      funext k j i
      rw [hrem]
      exact congrArg ((Ch5.transformer ε (Ch5.withOutput θ₁ U)).sent (𝒬.x₁ p.1) k j i - ·)
        (proj_coord H (fun y => (Ch5.transformer ε (Ch5.withOutput θ₁ U)).sent (𝒬.x₁ y) k j) p.1 i)
    rw [h3, h2 p, hinj.extend_apply]
    by_cases h : ξ p.1 = 0
    · rw [if_pos h, hΔ0 p (hc _ ((hξ _).symm.trans h)), smul_zero, sub_zero]
    · rw [if_neg h]
  obtain ⟨Up, hp1, hp2⟩ := key 1
  obtain ⟨Um, hm1, hm2⟩ := key (-1)
  obtain ⟨a, ha'⟩ : ∃ a, a = tableNorm μ ν (H.Q ν (observed K fun p => T (𝒬.x₂ p))) := ⟨_, rfl⟩
  rw [← ha'] at ha ⊢
  -- the participation of a configuration
  have hj : ∀ (s : ℝ) (U : O → Fin (d + 1) → ℝ),
      (∀ p ∈ P, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p = T p) →
      (∀ p, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).responseCut 𝒬.m
        (removedMessages (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H p.1) (𝒬.x₂ p) = T (𝒬.x₂ p) - s • Δ p) →
      tableInner μ ν (naturalPart (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H ν K)
        (naturalPart (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H ν K -
          neutralPart (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H ν K) = s * a ^ 2 ∧
      recordParticipation (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 H ν K = s * a := by
    intro s U h1 h2
    obtain ⟨h3, h4⟩ := participation_of_correction H (Ch5.transformer ε (Ch5.withOutput θ₁ U)) 𝒬 K hμ' hν' hΔQ
      (fun p => h1 _ (hx p)) h2
    rw [← ha'] at h4
    refine ⟨h4, ?_⟩
    rw [recordParticipation_eq, h4, h3, ← ha', show a⁻¹ * (s * a ^ 2) = s * a * (a⁻¹ * a) by ring,
      inv_mul_cancel₀ ha.ne', mul_one]
  have hexact : ∀ U : O → Fin (d + 1) → ℝ,
      (∀ p ∈ P, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p = T p) →
      Ch5.IsExact ε P q (Ch5.toPar (Ch5.withOutput θ₁ U)) := fun U hU p hp => by
    show Ch5.softmax ((Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p) = q p
    rw [hU p hp, hT p hp]
  have hCE : (crossEntropy ε P ω q : Ch5.ParSpace A O d 3 w → ℝ) = fun θ =>
      Ch5.excessRisk ε P ω q θ + ∑ p ∈ P, ω p * -∑ o, q p o * Real.log (q p o) :=
    funext fun θ => crossEntropy_eq hq1 θ
  have hnat : ∀ T' : List A → O → ℝ, ∃ U, ∀ p ∈ P, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p = T' p :=
    fun T' => by
      obtain ⟨U, h1, -⟩ := hA.table T' 0
      exact ⟨U, h1⟩
  refine ⟨d, w, θ₁, Up, Um, fun U hU => ?_, (hj 1 Up hp1 hp2).2.trans (one_mul a),
    (hj (-1) Um hm1 hm2).2.trans (neg_one_mul a), fun U hU => ?_, ?_⟩
  · -- the natural law and the rank
    refine ⟨?_, ?_⟩
    · rcases hU with rfl | hU
      · exact hp1
      · rw [Set.mem_singleton_iff.1 hU]
        exact hm1
    · obtain ⟨a₁, _, κ, ha₁, h1⟩ := hA.code
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h2 := congrFun hg (κ i)
      have h3 : ∀ k, (∑ x, (μ x * H.h k x) •
          (Ch5.transformer ε (Ch5.withOutput θ₁ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1)) (κ i) =
          a₁ * if k = i then 1 else 0 := fun k => by
        rw [Finset.sum_apply, ← H.orthonormal, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        show μ x * H.h k x * (Ch5.transformer ε (Ch5.withOutput θ₁ U)).sent (𝒬.x₁ x) 2 (𝒬.m - 1) (κ i) = _
        rw [(h1 U x).2.2 i]
        ring
      rw [Finset.sum_apply] at h2
      have h4 : ∑ k, g k * (a₁ * if k = i then 1 else 0) = 0 := by
        refine Eq.trans (sum_congr rfl fun k _ => ?_) h2
        rw [← h3 k]
        rfl
      rw [sum_eq_single i (fun k _ hk => by rw [if_neg hk, mul_zero, mul_zero])
        (fun h => absurd (mem_univ _) h), if_pos rfl, mul_one] at h4
      exact (mul_eq_zero.1 h4).resolve_right ha₁.ne'
  · -- the global minima
    have h1 : ∀ p ∈ P, (Ch5.transformer ε (Ch5.withOutput θ₁ U)).response p = T p := by
      rcases hU with rfl | hU
      · exact hp1
      · rw [Set.mem_singleton_iff.1 hU]
        exact hm1
    intro θ _
    show crossEntropy ε P ω q (Ch5.toPar (Ch5.withOutput θ₁ U)) ≤ crossEntropy ε P ω q θ
    rw [hCE]
    show Ch5.excessRisk ε P ω q (Ch5.toPar (Ch5.withOutput θ₁ U)) + _ ≤ Ch5.excessRisk ε P ω q θ + _
    rw [excessRisk_exact hq (hexact U h1)]
    exact add_le_add_right (excessRisk_nonneg hω hq θ) _
  · -- the basins
    obtain ⟨x₀⟩ : Nonempty X := by
      refine not_isEmpty_iff.1 fun hX => ha.ne' ?_
      rw [ha']
      unfold tableNorm
      rw [sum_of_isEmpty, Real.sqrt_zero]
    obtain ⟨c₀⟩ := ‹Nonempty C›
    obtain ⟨o₀, o₁, ho⟩ := exists_pair_ne O
    have hcont := participation_continuous (d := d) (w := w) H hε 𝒬 ν K
    obtain ⟨Vp, hop, hcp, -, η, hη, hVp⟩ := Ch5.risk_basin o₀ hε hnat hω hq hq1 (hexact Up hp1) (hx (x₀, c₀))
      ho.symm hcont (by
        show 0 < tableInner μ ν (naturalPart (Ch5.transformer ε (Ch5.withOutput θ₁ Up)) 𝒬 H ν K)
          (naturalPart (Ch5.transformer ε (Ch5.withOutput θ₁ Up)) 𝒬 H ν K -
            neutralPart (Ch5.transformer ε (Ch5.withOutput θ₁ Up)) 𝒬 H ν K)
        rw [(hj 1 Up hp1 hp2).1]
        positivity)
    obtain ⟨Vm, hom, hcm, -, η', hη', hVm⟩ := Ch5.risk_basin o₀ hε hnat hω hq hq1 (hexact Um hm1) (hx (x₀, c₀))
      ho.symm hcont.neg (by
        show 0 < -tableInner μ ν (naturalPart (Ch5.transformer ε (Ch5.withOutput θ₁ Um)) 𝒬 H ν K)
          (naturalPart (Ch5.transformer ε (Ch5.withOutput θ₁ Um)) 𝒬 H ν K -
            neutralPart (Ch5.transformer ε (Ch5.withOutput θ₁ Um)) 𝒬 H ν K)
        rw [(hj (-1) Um hm1 hm2).1, neg_one_mul, neg_neg]
        positivity)
    rw [hCE]
    refine ⟨min η η', lt_min hη hη', Vp, Vm, ⟨hop, hcp, fun θ hθ => ?_⟩, hom, hcm, fun θ hθ => ?_⟩
    · refine attains_add_const _ ((hVp θ hθ).mono (min_le_left _ _) fun θ' h' => ⟨h'.1, ?_⟩)
      have h1 := h'.2
      rw [recordParticipation_eq]
      exact mul_pos (inv_pos.2 (tableNorm_pos_of_inner hμ' hν' h1)) h1
    · refine attains_add_const _ ((hVm θ hθ).mono (min_le_right _ _) fun θ' h' => ⟨h'.1, ?_⟩)
      have h1 := neg_pos.1 h'.2
      have h2 : 0 < tableNorm μ ν (naturalPart (Ch5.transformer ε (Ch5.asTheta θ')) 𝒬 H ν K) := by
        refine tableNorm_pos_of_inner (Z' := (-1 : ℝ) • (naturalPart (Ch5.transformer ε (Ch5.asTheta θ')) 𝒬 H ν K -
          neutralPart (Ch5.transformer ε (Ch5.asTheta θ')) 𝒬 H ν K)) hμ' hν' ?_
        rw [tableInner_smul_right, neg_one_mul]
        exact h'.2
      rw [recordParticipation_eq]
      exact mul_neg_of_pos_of_neg (inv_pos.2 h2) h1

/-! ### Proposition 669. Detection of dependence -/

/-- Proposition 669. Detection of dependence. `B`, `J`, `b` are `dependenceSpace m D Z`, `stateResponse m Z` and
`rowProjection m D Z x`. The first three statements identify the interventions: `J` is injective on `B`, the deletion
of a subspace `U'` of `B` changes the state `Z(x)` by `-J (P_{U'} b)`, and the scaling of the component along a unit
`f` by the factor `t` changes it by `-J v` with `v = (1 - t) ⟨f, b⟩ f`. -/
theorem detection_of_dependence {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (m : Ch5.FinWeight X)
    (D : Submodule ℝ (Ch5.WL2 m ℝ)) (_hD : Ch5.WL2.mk m (fun _ => (1 : ℝ)) ∈ D) (Z : X → I → ℝ) (x : X) :
    (∀ u : dependenceSpace m D Z, stateResponse m Z u = 0 → u = 0) ∧
    (∀ (U' : Submodule ℝ (dependenceSpace m D Z)) (i : I),
      Z x i - ((U'.orthogonalProjection ((dependenceSpace m D Z).orthogonalProjection (stateCoord m Z i)) :
        dependenceSpace m D Z) : Ch5.WL2 m ℝ) x =
          Z x i - stateResponse m Z (U'.orthogonalProjection (rowProjection m D Z x) : dependenceSpace m D Z) i) ∧
    (∀ (f : dependenceSpace m D Z) (t : ℝ) (i : I),
      Z x i + (t - 1) * stateResponse m Z f i * (f : Ch5.WL2 m ℝ) x =
        Z x i - stateResponse m Z (P05.lineShift (rowProjection m D Z x) f t : dependenceSpace m D Z) i) ∧
    (rowProjection m D Z x ≠ 0 →
      -- 1. the deletions of all subspaces give the sphere
      (∀ v : dependenceSpace m D Z, (∃ U' : Submodule ℝ (dependenceSpace m D Z),
        (U'.orthogonalProjection (rowProjection m D Z x) : dependenceSpace m D Z) = v) ↔
          @inner ℝ _ _ v (rowProjection m D Z x) = ‖v‖ ^ 2) ∧
      -- 2. the scalings `0 ≤ t ≤ 1` give the closed ball
      (∀ v : dependenceSpace m D Z, (∃ f : dependenceSpace m D Z, ‖f‖ = 1 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
        P05.lineShift (rowProjection m D Z x) f t = v) ↔
          ‖v‖ ^ 2 ≤ @inner ℝ _ _ v (rowProjection m D Z x)) ∧
      -- 3. the real scalings give a dense set, and their coincidence with the original response means constancy
      Dense {v : dependenceSpace m D Z | ∃ f : dependenceSpace m D Z, ‖f‖ = 1 ∧ ∃ t : ℝ,
        P05.lineShift (rowProjection m D Z x) f t = v} ∧
      ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] (R : (I → ℝ) → Y),
        ContinuousOn R (Set.range fun v : dependenceSpace m D Z => Z x - stateResponse m Z v) →
        ((∀ f : dependenceSpace m D Z, ‖f‖ = 1 → ∀ t : ℝ,
            R (Z x - stateResponse m Z (P05.lineShift (rowProjection m D Z x) f t : dependenceSpace m D Z)) =
              R (Z x)) ↔
          ∀ v : dependenceSpace m D Z, R (Z x - stateResponse m Z v) = R (Z x))) := by
  refine ⟨stateResponse_injective m D Z, fun U' i => by rw [deletion_response], fun f t i => ?_, fun hb => ?_⟩
  · have h1 : stateResponse m Z (P05.lineShift (rowProjection m D Z x) f t : dependenceSpace m D Z) i =
        (1 - t) * (f : Ch5.WL2 m ℝ) x * stateResponse m Z f i := by
      rw [stateResponse_eq, stateResponse_eq, P05.lineShift, inner_rowProjection, Submodule.coe_smul,
        real_inner_smul_right]
    rw [h1]
    ring
  · obtain ⟨b, hb'⟩ : ∃ b, b = rowProjection m D Z x := ⟨_, rfl⟩
    rw [← hb'] at hb ⊢
    refine ⟨fun v => ?_, fun v => ?_, P05.lineShift_dense b hb, fun R hR => ?_⟩
    · rw [P05.deletion_sphere, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), P05.lineShift_diameter]
      constructor <;> intro h <;> linarith
    · rw [P05.attenuation_ball b v hb, ← sq_le_sq₀ (norm_nonneg _) (by positivity), P05.lineShift_diameter]
      constructor <;> intro h <;> linarith
    · have h1 := P05.lineShift_detect b hb (P05.candidateMoment Dᗮ (stateCoord m Z)) (Z x) R (by
        have e : (fun v : dependenceSpace m D Z => Z x - P05.candidateMoment Dᗮ (stateCoord m Z) v) =
            fun v : dependenceSpace m D Z => Z x - stateResponse m Z v :=
          funext fun v => congrArg (Z x - ·) (candidateMoment_eq m D Z v)
        exact Eq.mpr (congrArg (fun s : dependenceSpace m D Z → I → ℝ => ContinuousOn R (Set.range s)) e) hR)
      have e : ∀ v : dependenceSpace m D Z, R (Z x - P05.candidateMoment Dᗮ (stateCoord m Z) v) =
          R (Z x - stateResponse m Z v) := fun v => congrArg (fun s => R (Z x - s)) (candidateMoment_eq m D Z v)
      exact ⟨fun h v => (e v).symm.trans (h1.1 (fun f hf t => (e _).trans (h f hf t)) v), fun h f _ t => h _⟩

/-! ### Lemma 670. Minimal group of ports and decomposition into interactions -/

/- Lemma 670 is the known Möbius inversion on the lattice of subsets; it is not formalized here. -/

/-! ### Proposition 671. Exact update of an affine reader -/

/-- Proposition 671. Exact update of an affine reader. At the step `n` the reader `W n` with a fixed bias `b` reads the
inputs `a n` and makes a gradient step of the natural NLL; `H_n = N.inputTable (a n)` and
`Z_n = N.residualTable (a n) b (W n)`. The decomposition holds for every matrix `L`, in particular for the target
centered logits `L^*`. -/
theorem exact_update_of_an_affine_reader {ι Word J κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Word]
    [Nonempty Word] [Fintype J] [Fintype κ] (N : NaturalRows ι Word) (a : ℕ → ι → J → ℝ) (b : Word → ℝ)
    (η : ℕ → ℝ) (W : ℕ → EuclideanSpace ℝ (Word × J))
    (hW : ∀ n, W (n + 1) = W n -
      η n • gradient (fun W' => N.nll univ (NaturalRows.readerLogits (a n) b W')) (W n)) :
    -- 1. the update
    (∀ n, asMatrix (W (n + 1)) = asMatrix (W n) -
      η n • (N.residualTable (a n) b (W n) * (N.inputTable (a n)).transpose)) ∧
    (∀ (l t : ℕ), l ≤ t → ∀ D : Matrix J κ ℝ,
      let C := pinv (N.inputTable (a t)) * D
      let U := D - N.inputTable (a t) * C
      (N.inputTable (a t)).transpose * U = 0 ∧
      -- 2. the decomposition
      (∀ (L : Matrix Word ι ℝ) (T : Matrix Word κ ℝ), asMatrix (W t) * D - T =
        (asMatrix (W t) * N.inputTable (a t) - L) * C + (L * C + asMatrix (W l) * U - T) -
          ∑ n ∈ Ico l t, η n • (N.residualTable (a n) b (W n) *
            (N.inputTable (a n) - N.inputTable (a t)).transpose * U)) ∧
      -- 3. the norm of the last part
      ((∀ n ∈ Ico l t, 0 ≤ η n) →
        frobNorm (∑ n ∈ Ico l t, η n • (N.residualTable (a n) b (W n) *
          (N.inputTable (a n) - N.inputTable (a t)).transpose * U)) ≤
        frobNorm U * ∑ n ∈ Ico l t, η n * opNorm (N.residualTable (a n) b (W n)) *
          opNorm (N.inputTable (a n) - N.inputTable (a t))) ∧
      -- 4. constant inputs
      ((∀ n ∈ Ico l t, a n = a t) →
        ∑ n ∈ Ico l t, η n • (N.residualTable (a n) b (W n) *
          (N.inputTable (a n) - N.inputTable (a t)).transpose * U) = 0)) ∧
    -- 4. a direction never seen by the natural updates preserves the initial reading
    ∀ (t : ℕ) (U : Matrix J κ ℝ), (∀ n < t, (N.inputTable (a n)).transpose * U = 0) →
      asMatrix (W t) * U = asMatrix (W 0) * U := by
  have h1 : ∀ n, asMatrix (W (n + 1)) = asMatrix (W n) -
      η n • (N.residualTable (a n) b (W n) * (N.inputTable (a n)).transpose) := fun n => by
    rw [hW, affine_reader_gradient]
    ext v j
    rfl
  refine ⟨h1, fun l t hlt D => ?_, fun t U hU => ?_⟩
  · intro C U
    have hU : (N.inputTable (a t)).transpose * U = 0 := outside_orthogonal _ _
    refine ⟨hU, fun L T => ?_, fun hη => accumulated_term_le _ _ _ _ _ hη, fun ha => sum_eq_zero fun n hn => ?_⟩
    · exact reader_decomposition (W := fun n => asMatrix (W n)) (Z := fun n => N.residualTable (a n) b (W n))
        (H := fun n => N.inputTable (a n)) h1 hlt (add_sub_cancel _ _).symm hU L T
    · rw [ha n hn, sub_self, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  · have h2 := reader_telescope (W := fun n => asMatrix (W n)) (Z := fun n => N.residualTable (a n) b (W n))
      (H := fun n => N.inputTable (a n)) h1 U (Nat.zero_le t)
    refine h2.trans ?_
    rw [sum_eq_zero fun n hn => ?_, sub_zero]
    show η n • (N.residualTable (a n) b (W n) * (N.inputTable (a n)).transpose * U) = 0
    rw [Matrix.mul_assoc, hU n (mem_Ico.1 hn).2, Matrix.mul_zero, smul_zero]

/-! ### Proposition 672. Accumulated term on a late interval -/

/-- Proposition 672. Accumulated term on a late interval. `h` contains the conditions of Theorem 777, `θ n` are its
iterates, `H (θ n)` the weighted inputs of the reader and `Z n` its weighted residuals. -/
theorem accumulated_term_on_a_late_interval {Ω : Type u} {A : Type u} [Fintype Ω] [Fintype A] [DecidableEq A]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒰 : Ch5.SemanticHierarchy Ω} {L : Ch5.PredictionSetting Ω A E} {C : Ch8.TrialCatalog.{u}} {X : Ch8.CatalogExecution C E}
    {N : Ch8.NaturalReading L 𝒰 X} {η Λ d J K : ℝ} {D : Set E} {θ : ℕ → E} {l : ℕ}
    (h : Ch8.AcquisitionComparison N η Λ d J K D θ l) {ι Word M κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Word] [Fintype M] [Fintype κ] (H : E → Matrix M ι ℝ) (Z : ℕ → Matrix Word ι ℝ) {MH Zmax : ℝ}
    (hMH : 0 ≤ MH) {t : ℕ} (hlt : l ≤ t)
    (hH : ∀ n ∈ Ico l t, opNorm (H (θ n) - H (θ t)) ≤ MH * ‖θ n - θ t‖)
    (hZ : ∀ n, l ≤ n → opNorm (Z n) ≤ Zmax) (U : Matrix M κ ℝ) :
    (0 ≤ 1 - η / (2 * K) ∧ 1 - η / (2 * K) < 1) ∧
    frobNorm (∑ n ∈ Ico l t, η • (Z n * (H (θ n) - H (θ t)).transpose * U)) ≤
      frobNorm U * (4 * η * Zmax * MH * Real.sqrt (K * (L.excess (θ l) - d)) /
        (1 - Real.sqrt (1 - η / (2 * K)))) := by
  have hω := Ch8.acquisition_q_bounds h
  refine ⟨hω, ?_⟩
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = 1 - η / (2 * K) := ⟨_, rfl⟩
  rw [← hωd] at hω ⊢
  have hK := h.K_pos
  have hη := h.step_pos
  have hZ0 : 0 ≤ Zmax := (show 0 ≤ opNorm (Z l) from norm_nonneg _).trans (hZ l le_rfl)
  have hs0 := Real.sqrt_nonneg ω
  have hs1 : Real.sqrt ω < 1 := (Real.sqrt_lt_sqrt hω.1 hω.2).trans_eq Real.sqrt_one
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ n, e n = Real.sqrt (L.excess (θ n) - d) := ⟨_, fun _ => rfl⟩
  have he0 : ∀ n, 0 ≤ e n := fun n => by rw [he]; exact Real.sqrt_nonneg _
  -- the tail of the path
  have hstep : ∀ n, l ≤ n → ‖θ (n + 1) - θ n‖ ≤ 4 * Real.sqrt K * (e n - e (n + 1)) := fun n hn => by
    have h1 := (Ch8.acquisition_step h (θ n) (Ch8.acquisition_mem h n hn)).2.2.2.2
    rw [← h.step n hn] at h1
    have h2 : θ (n + 1) - θ n = -(η • gradient L.R (θ n)) := by
      rw [h.step n hn]
      abel
    rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, he, he]
    exact h1
  have htail : ∀ n, l ≤ n → n ≤ t → ‖θ n - θ t‖ ≤ 4 * Real.sqrt K * e n := by
    intro n hn hnt
    have h1 : ∀ T, n ≤ T → ∑ k ∈ Ico n T, ‖θ (k + 1) - θ k‖ ≤ 4 * Real.sqrt K * (e n - e T) := by
      intro T hT
      induction T, hT using Nat.le_induction with
      | base => rw [Ico_self, sum_empty, sub_self, mul_zero]
      | succ T hT ih =>
        rw [sum_Ico_succ_top hT]
        have h2 := hstep T (hn.trans hT)
        have h3 : 4 * Real.sqrt K * (e n - e (T + 1)) =
            4 * Real.sqrt K * (e n - e T) + 4 * Real.sqrt K * (e T - e (T + 1)) := by ring
        rw [h3]
        exact add_le_add ih h2
    rw [norm_sub_rev]
    refine ((Ch8.acquisition_norm_sub_le_sum θ hnt).trans (h1 t hnt)).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (he0 t)) (by positivity)
  have hgeo : ∀ n, l ≤ n → e n ≤ Real.sqrt ω ^ (n - l) * e l := fun n hn => by
    have h1 := Ch8.acquisition_excess_le h n hn
    rw [← hωd] at h1
    have h2 : Real.sqrt ω ^ (n - l) * e l = Real.sqrt (ω ^ (n - l) * (L.excess (θ l) - d)) := by
      rw [Real.sqrt_mul (pow_nonneg hω.1 _), he]
      refine congrArg (· * _) ?_
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hω.1 _) (pow_nonneg hs0 _), ← mul_pow,
        Real.mul_self_sqrt hω.1]
    rw [h2, he]
    exact Real.sqrt_le_sqrt h1
  have hsum : ∑ n ∈ Ico l t, Real.sqrt ω ^ (n - l) ≤ (1 - Real.sqrt ω)⁻¹ := by
    rw [sum_Ico_eq_sum_range]
    have h1 : ∀ k, l + k - l = k := fun k => Nat.add_sub_cancel_left l k
    simp only [h1]
    have h2 := geom_sum_mul_neg (Real.sqrt ω) (t - l)
    have h3 : 0 < 1 - Real.sqrt ω := sub_pos.2 hs1
    rw [← one_div, le_div_iff₀ h3, h2]
    exact sub_le_self _ (pow_nonneg hs0 _)
  refine (accumulated_term_le Z (fun n => H (θ n) - H (θ t)) U (fun _ => η) (Ico l t) fun _ _ => hη.le).trans
    (mul_le_mul_of_nonneg_left ?_ (frobNorm_nonneg U))
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * η * Zmax * MH * Real.sqrt K * e l := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (by positivity) (he0 l)
  have hterm : ∀ n ∈ Ico l t, η * opNorm (Z n) * opNorm (H (θ n) - H (θ t)) ≤ c * Real.sqrt ω ^ (n - l) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ico.1 hn
    have h1 : opNorm (H (θ n) - H (θ t)) ≤ MH * (4 * Real.sqrt K * (Real.sqrt ω ^ (n - l) * e l)) :=
      (hH n hn).trans (mul_le_mul_of_nonneg_left ((htail n hn1 hn2.le).trans
        (mul_le_mul_of_nonneg_left (hgeo n hn1) (by positivity))) hMH)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hZ n hn1) hη.le) h1 (norm_nonneg _)
      (mul_nonneg hη.le hZ0)).trans (le_of_eq ?_)
    rw [hc]
    ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hc0).trans (le_of_eq ?_)
  rw [hc, Real.sqrt_mul hK.le, ← he, div_eq_mul_inv]
  ring

end
end LTIntRelease.LTInt.Ch6
