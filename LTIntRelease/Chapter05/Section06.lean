/- Chapter 5, Section 5.6 of the paper: "Which differences the network must transmit".
Theorem 503 `strong_directions`, Theorem 509 `transfer_natural_states`, Proposition 512 `affine_reading`,
Theorem 513 `curvature_free_output`, Corollary 514 `ensemble_volume`, Proposition 515 `natural_cancellation`,
Lemma 516 `roles_cancellation`.
Definitions 502, 507, 511 and the objects of the statements are in `Section06/Operators.lean`.
Named hypotheses (theorems of other authors that Mathlib lacks): `EckartYoungTail` (Theorem 503, Proposition
512), `LiouvilleEntropyFormula` and `EntropyChangeFormula` (Corollary 514); see their doc comments. -/
import LTIntRelease.Chapter05.Section06.Lemmas
import LTIntRelease.Chapter05.Section06.Lemmas.TransferNatural
import LTIntRelease.Chapter05.Section06.Lemmas.LastBoundary
import LTIntRelease.Chapter05.Section06.Lemmas.Curvature
import LTIntRelease.Chapter05.Section06.Lemmas.Ensemble

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset Filter Topology MeasureTheory
noncomputable section

/-! ### Definition 502: `JointReader.remTab`, `opDl`, `opMl` in `Section06/Operators.lean`. -/

section Strong
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  [∀ i, FiniteDimensional ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
/-- Theorem 503. Transmission of strong directions. The boundary `l` is the reader `R` of Section 5.5
(`z_l = R.z0`, `J_l = R.Jop`); `DG c` is a linear map in place of `DG_{l,c}(z_l)` (the derivative is the
paper's case), `D_l = R.opDl DG`, `M_l = D_l J_l`, and `b` is any bound `b_l` of the remainder of the
expansion in `L²(μ ⊗ ν)` (`hb`). `S` is a singular value decomposition of `A_*`; the numbering of
`σ_k`, `V_k`, `W_k` is that of the paper (from `1`, `S.sv k`, `S.rightSpan k`, `S.leftSpan k`); the sum
over `i > h` is the sum over `h ≤ i.val` for the indices from `0`. Item 5 is the dual estimate of item 4.
Item 2 uses the Eckart--Young theorem `EckartYoungTail` (hypothesis). In item 3 `P` is the spectral
projector of `J_l^* J_l` onto the eigenvalues at most `τ²`. -/
theorem strong_directions (R : JointReader X C ι Zi Bs E) (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) (b : ℝ)
    (hb : ‖R.remTab DG‖ ≤ b) (n : ℕ) (S : SingularSystem R.opAstar n) (k : ℕ)
    (hk : 0 < S.sv k) :
    -- 1. the factorization and the weight estimate
    (hsNorm (R.opAstar - R.opMl DG) ≤ R.e + b ∧
      ∀ P : R.H →ₗ[ℝ] R.H, IsOrthProjector P →
        Real.sqrt (∑ i, S.σ i ^ 2 * ‖P (S.v i)‖ ^ 2) ≤
          (R.e + b) + linOpNorm (R.opDl DG) * hsNorm (R.Jop ∘ₗ P)) ∧
    -- 2. the tail of the singular values
    (EckartYoungTail R.H (zeroMean R.ν E) → ∀ h : ℕ,
      (Module.finrank ℝ (LinearMap.range (R.opDl DG)) ≤ h ∨
        Module.finrank ℝ (LinearMap.range R.Jop) ≤ h) →
      ∑ i ∈ univ.filter (fun i : Fin n => h ≤ i.val), S.σ i ^ 2 ≤ (R.e + b) ^ 2) ∧
    -- 3. the projector onto the small eigenvalues of `J_l^* J_l`
    (∀ τ : ℝ, 0 ≤ τ → ∀ P : R.H →ₗ[ℝ] R.H,
      IsSpectralProjLE (LinearMap.adjoint R.Jop ∘ₗ R.Jop) (τ ^ 2) P →
      linOpNorm (P ∘ₗ S.projRight k) ≤ ((R.e + b) + linOpNorm (R.opDl DG) * τ) / S.sv k) ∧
    -- 4. the lower bound on `V_k`
    (R.e + b < S.sv k → ∀ f ∈ S.rightSpan k,
      linOpNorm (R.opDl DG) * ‖R.Jop f‖ ≥ ‖R.opMl DG f‖ ∧
        ‖R.opMl DG f‖ ≥ (S.sv k - (R.e + b)) * ‖f‖) ∧
    -- 5. the dual estimates on `W_k`
    (R.e + b < S.sv k → ∀ g ∈ S.leftSpan k,
      linOpNorm R.Jop * ‖LinearMap.adjoint (R.opDl DG) g‖ ≥ ‖LinearMap.adjoint (R.opMl DG) g‖ ∧
        ‖LinearMap.adjoint (R.opMl DG) g‖ ≥ (S.sv k - (R.e + b)) * ‖g‖) := by
  have he : 0 ≤ R.e := norm_nonneg _
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) hb
  have hfac : hsNorm (R.opAstar - R.opMl DG) ≤ R.e + b :=
    (strong_factor R DG).trans (by linarith)
  have hMf : ∀ f : R.H, ‖R.opMl DG f‖ ≤ linOpNorm (R.opDl DG) * ‖R.Jop f‖ := fun f =>
    strong_norm_le_linOpNorm (R.opDl DG) (R.Jop f)
  have hdiff : ∀ f : R.H, ‖R.opAstar f - R.opMl DG f‖ ≤ (R.e + b) * ‖f‖ := fun f =>
    (strong_norm_le_hs _ f).trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  refine ⟨⟨hfac, ?_⟩, ?_, ?_, ?_, ?_⟩
  -- 1. the weight estimate
  · intro P hP
    rw [← strong_hs_sq_comp_sv S hP.1, Real.sqrt_sq (strong_hs_nonneg _)]
    have hsplit : R.opAstar ∘ₗ P = (R.opAstar - R.opMl DG) ∘ₗ P + R.opDl DG ∘ₗ (R.Jop ∘ₗ P) := by
      refine LinearMap.ext fun f => ?_
      show R.opAstar (P f) = R.opAstar (P f) - R.opMl DG (P f) + R.opDl DG (R.Jop (P f))
      exact (sub_add_cancel _ _).symm
    rw [hsplit]
    refine (strong_hs_add_le _ _).trans (add_le_add ?_ (strong_hs_comp_left_le _ _))
    exact (strong_hs_comp_proj_le _ hP).trans hfac
  -- 2. the tail of the singular values
  · intro hEY h hrank
    have hr : Module.finrank ℝ (LinearMap.range (R.opMl DG)) ≤ h := by
      rcases hrank with hD | hJ
      · exact le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) hD
      · have : LinearMap.range (R.opMl DG) = Submodule.map (R.opDl DG) (LinearMap.range R.Jop) :=
          LinearMap.range_comp _ _
        rw [this]
        exact le_trans (Submodule.finrank_map_le _ _) hJ
    refine (hEY R.opAstar (R.opMl DG) n S h hr).trans ?_
    exact pow_le_pow_left₀ (strong_hs_nonneg _) hfac 2
  -- 3. the small eigenvalues of `J^* J`
  · intro τ hτ P hP
    have hkpos : 0 < S.sv k := hk
    set Q := S.projRight k with hQ
    have hQs : Q.IsSymmetric := strong_projRight_symm S k
    have hc : 0 ≤ ((R.e + b) + linOpNorm (R.opDl DG) * τ) / S.sv k :=
      div_nonneg (add_nonneg (by linarith) (mul_nonneg (strong_linOpNorm_nonneg _) hτ)) hkpos.le
    have hQP : linOpNorm (Q ∘ₗ P) ≤ ((R.e + b) + linOpNorm (R.opDl DG) * τ) / S.sv k := by
      refine strong_linOpNorm_le_of_bound _ hc (fun f => ?_)
      have hPf : ‖P f‖ ≤ ‖f‖ := strong_proj_norm_le hP.1 f
      have hJP : ‖R.Jop (P f)‖ ≤ τ * ‖P f‖ := by
        have h1 : ‖R.Jop (P f)‖ ^ 2 ≤ (τ * ‖P f‖) ^ 2 := by
          have := hP.2.2.1 f
          have e1 : ⟪(LinearMap.adjoint R.Jop ∘ₗ R.Jop) (P f), P f⟫_ℝ = ‖R.Jop (P f)‖ ^ 2 := by
            simp only [LinearMap.comp_apply]
            rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
          rw [e1] at this
          calc ‖R.Jop (P f)‖ ^ 2 ≤ τ ^ 2 * ‖P f‖ ^ 2 := this
            _ = (τ * ‖P f‖) ^ 2 := by ring
        exact strong_le_of_sq_le (mul_nonneg hτ (norm_nonneg _)) h1
      have h1 : S.sv k * ‖Q (P f)‖ ≤ ‖R.opAstar (P f)‖ := S.strong_lower_proj hk (P f)
      have h2 : ‖R.opAstar (P f)‖ ≤ ‖R.opAstar (P f) - R.opMl DG (P f)‖ + ‖R.opMl DG (P f)‖ := by
        have := norm_add_le (R.opAstar (P f) - R.opMl DG (P f)) (R.opMl DG (P f))
        rwa [sub_add_cancel] at this
      have h3 := hdiff (P f)
      have h4 := hMf (P f)
      have hD0 := strong_linOpNorm_nonneg (R.opDl DG)
      have h5 : ‖R.opAstar (P f)‖ ≤ ((R.e + b) + linOpNorm (R.opDl DG) * τ) * ‖f‖ := by
        calc ‖R.opAstar (P f)‖ ≤ (R.e + b) * ‖P f‖ + linOpNorm (R.opDl DG) * (τ * ‖P f‖) :=
              h2.trans (add_le_add h3 (h4.trans (mul_le_mul_of_nonneg_left hJP hD0)))
          _ ≤ (R.e + b) * ‖f‖ + linOpNorm (R.opDl DG) * (τ * ‖f‖) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hPf (by linarith)) ?_
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPf hτ) hD0
          _ = ((R.e + b) + linOpNorm (R.opDl DG) * τ) * ‖f‖ := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
      calc ‖(Q ∘ₗ P) f‖ * S.sv k = S.sv k * ‖Q (P f)‖ := by
            rw [LinearMap.comp_apply]; ring
        _ ≤ _ := h1.trans h5
    refine strong_linOpNorm_le_of_bound _ hc (fun f => ?_)
    have hadj : P ∘ₗ Q = LinearMap.adjoint (Q ∘ₗ P) := by
      rw [LinearMap.adjoint_comp, strong_adjoint_of_symm hQs, strong_adjoint_of_symm hP.1.1]
    rw [hadj]
    exact strong_adjoint_norm_le _ f |>.trans
      (mul_le_mul_of_nonneg_right hQP (norm_nonneg _))
  -- 4. the lower bound on `V_k`
  · intro hgap f hf
    have hkpos : 0 < S.sv k := by linarith
    refine ⟨hMf f, ?_⟩
    have h1 := S.strong_lower_rightSpan hkpos hf
    have h2 := hdiff f
    have h3 : ‖R.opAstar f‖ ≤ ‖R.opAstar f - R.opMl DG f‖ + ‖R.opMl DG f‖ := by
      have := norm_add_le (R.opAstar f - R.opMl DG f) (R.opMl DG f)
      rwa [sub_add_cancel] at this
    rw [ge_iff_le, sub_mul, sub_le_iff_le_add']
    exact h1.trans (h3.trans (add_le_add_right h2 _))
  -- 5. the dual estimates on `W_k`
  · intro hgap g hg
    have hkpos : 0 < S.sv k := by linarith
    have hadjM : LinearMap.adjoint (R.opMl DG) g = LinearMap.adjoint R.Jop (LinearMap.adjoint (R.opDl DG) g) := by
      simp only [JointReader.opMl, LinearMap.adjoint_comp, LinearMap.comp_apply]
    refine ⟨?_, ?_⟩
    · rw [hadjM]
      exact (strong_adjoint_norm_le _ _).trans (le_of_eq (by ring))
    · have h1 := S.strong_lower_leftSpan hkpos hg
      have h2 : ‖LinearMap.adjoint (R.opAstar - R.opMl DG) g‖ ≤ (R.e + b) * ‖g‖ :=
        (strong_norm_le_hs _ g).trans (mul_le_mul_of_nonneg_right
          (by rw [strong_hs_adjoint]; exact hfac) (norm_nonneg _))
      have h3 : ‖LinearMap.adjoint R.opAstar g‖ ≤
          ‖LinearMap.adjoint (R.opAstar - R.opMl DG) g‖ + ‖LinearMap.adjoint (R.opMl DG) g‖ := by
        have := norm_add_le (LinearMap.adjoint (R.opAstar - R.opMl DG) g) (LinearMap.adjoint (R.opMl DG) g)
        have hsub : LinearMap.adjoint (R.opAstar - R.opMl DG) g + LinearMap.adjoint (R.opMl DG) g =
            LinearMap.adjoint R.opAstar g := by
          rw [map_sub, LinearMap.sub_apply]; abel
        rwa [hsub] at this
      rw [ge_iff_le, sub_mul, sub_le_iff_le_add']
      exact h1.trans (h3.trans (add_le_add_right h2 _))

/-! ### Definition 507: `krNorm` (with `IsTransportPlan`) in `Section06/Operators.lean`. -/

/-- Theorem 509. Transfer over natural states. `d` is a metric on the complete states, `L` is a Lipschitz
constant of `g_l` on the set of actual states (the least one is the paper's `L_l`; the statement holds for
every constant `L ≥ 0` with the Lipschitz property, so for the least one). `Λ_l f` is `R.stateMeasure f`, a
signed measure on the finite set `R.States` of actual states, `∫ g_l d(Λ_l f)` is `R.integralOver`, and
`‖·‖_KR` is `krNorm`. The numbering of `σ_k`, `V_k` is that of the paper; in item 3 `k + 1 ≤` the number of
distinct states. In item 4 `U ≤ H`, `(f_j)` is an orthonormal basis of `U`, `P_U` acts on `H`. -/
theorem transfer_natural_states (R : JointReader X C ι Zi Bs E)
    (d : PiLp 2 Zi → PiLp 2 Zi → ℝ) (hd : IsMetricFn d) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ x x' : X, ‖R.gl (R.Z x) - R.gl (R.Z x')‖ ≤ L * d (R.Z x) (R.Z x'))
    (n : ℕ) (S : SingularSystem R.opAstar n) :
    -- 1. the reading is the integral over the measure, and the estimate by the transport cost
    (∀ f : R.H, R.opA f = R.integralOver (R.stateMeasure f) ∧
      ‖R.opAstar f‖ ≤ R.e * ‖f‖ + L * krNorm (R.dStates d) (R.stateMeasure f)) ∧
    -- 2. the lower bound on `V_k`
    (∀ k : ℕ, R.e < S.sv k →
      0 < L ∧ ∀ f ∈ S.rightSpan k,
        (S.sv k - R.e) / L * ‖f‖ ≤ krNorm (R.dStates d) (R.stateMeasure f)) ∧
    -- 3. the number of distinct states
    (∀ k : ℕ, R.e < S.sv k → k + 1 ≤ Fintype.card R.States) ∧
    -- 4. the Hilbert--Schmidt estimate on a subspace
    (∀ (U : Submodule ℝ (WL2 R.μ ℝ)) (hUH : U ≤ R.H) {κ : Type} [Fintype κ]
      (f : OrthonormalBasis κ ℝ U),
      hsNorm (R.opAstar ∘ₗ projSub R.μ R.H U hUH) ≤
        ‖Qop R.μ R.ν U (R.Y - R.Fs)‖ +
          L * Real.sqrt (∑ j, krNorm (R.dStates d) (R.stateMeasure ⟨f j, hUH (f j).2⟩) ^ 2)) := by
  have he : 0 ≤ R.e := norm_nonneg _
  have hA := fun f : R.H => transfer_norm_opA_le R d L hL0 hL f
  have hAst : ∀ f : R.H, ‖R.opAstar f‖ ≤ R.e * ‖f‖ + L * krNorm (R.dStates d) (R.stateMeasure f) :=
    fun f => (transfer_norm_opAstar_le R f).trans (add_le_add_left (hA f) _)
  -- the common estimate on `V_k`
  have key : ∀ k : ℕ, R.e < S.sv k → ∀ f ∈ S.rightSpan k,
      (S.sv k - R.e) * ‖f‖ ≤ L * krNorm (R.dStates d) (R.stateMeasure f) := by
    intro k hk f hf
    have hkpos : 0 < S.sv k := by linarith
    have h1 := S.strong_lower_rightSpan hkpos hf
    have h2 := hAst f
    linarith
  refine ⟨fun f => ⟨transfer_opA_eq R f, hAst f⟩, ?_, fun k hk => transfer_card R S hk, ?_⟩
  · intro k hk
    have hkpos : 0 < S.sv k := by linarith
    have hLpos : 0 < L := by
      by_contra hcon
      have hLz : L = 0 := le_antisymm (not_lt.mp hcon) hL0
      have hkn : 1 ≤ k ∧ k ≤ n := by
        by_contra h
        unfold SingularSystem.sv at hkpos
        rw [dif_neg h] at hkpos
        exact lt_irrefl _ hkpos
      let i : Fin n := ⟨k - 1, by omega⟩
      have hmem : S.v i ∈ S.rightSpan k :=
        Submodule.subset_span ⟨i, by show i.val < k; show k - 1 < k; omega, rfl⟩
      have := key k hk _ hmem
      rw [S.v.orthonormal.1 i, hLz] at this
      simp at this
      linarith
    refine ⟨hLpos, fun f hf => ?_⟩
    have := key k hk f hf
    rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
    linarith
  · intro U hUH κ _ f
    have hsplit : R.opAstar ∘ₗ projSub R.μ R.H U hUH =
        (R.opAstar - R.opA) ∘ₗ projSub R.μ R.H U hUH + R.opA ∘ₗ projSub R.μ R.H U hUH := by
      ext g
      simp
    rw [hsplit]
    refine (strong_hs_add_le _ _).trans (add_le_add ?_ ?_)
    · have h1 := transfer_hs_projSub R.μ R.H U hUH (R.opAstar - R.opA) f
      rw [transfer_diff_eq] at h1 ⊢
      have h3 := strong_tabOp_sq R.μ R.ν R.H U hUH (R.Fs - R.Y) f
      have h4 : ‖Qop R.μ R.ν U (R.Fs - R.Y)‖ = ‖Qop R.μ R.ν U (R.Y - R.Fs)‖ := by
        rw [← neg_sub, map_neg, norm_neg]
      rw [← h4]
      refine strong_le_of_sq_le (norm_nonneg _) ?_
      rw [h1, h3]
    · have h1 := transfer_hs_projSub R.μ R.H U hUH R.opA f
      have hnn : 0 ≤ L * Real.sqrt (∑ j, krNorm (R.dStates d) (R.stateMeasure ⟨f j, hUH (f j).2⟩) ^ 2) :=
        mul_nonneg hL0 (Real.sqrt_nonneg _)
      refine strong_le_of_sq_le hnn ?_
      rw [h1, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

end Strong

/-! ### Definition 511: `LastTarget`, `LastBoundary`, `zeroSumSpace`, `projE` in `Section06/Operators.lean`. -/

section Affine
variable {Ξ A Zs : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [NormedAddCommGroup Zs]
  [InnerProductSpace ℝ Zs] [FiniteDimensional ℝ Zs]

/-- Proposition 512. Affine reading. `L` is a last boundary (Definition 511); `ST`, `SJ` are singular value
decompositions of `T_*` and `J` (the `s_i` and `σ_i(J)` of the paper, indices from `0`); item 2 uses the
Eckart--Young theorem `EckartYoungTail` (hypothesis); in item 4 `P_U` is `projU` over the prefix; item 5
uses the directional effect `lastEffect` (formula (c4:effect) with `P_U` over the prefix). -/
theorem affine_reading (L : LastBoundary Ξ A Zs) :
    -- 1. the factorization `T = W_E J`
    (L.Tact = L.WE ∘ₗ L.Jop ∧ hsNorm (L.Tact - L.Tstar) ≤ L.eErr) ∧
    -- 2. the tail of the singular values
    (EckartYoungTail L.U0 (EuclideanSpace ℝ A) → ∀ (n : ℕ) (ST : SingularSystem L.Tstar n) (h : ℕ),
      (Module.finrank ℝ (LinearMap.range L.WE) ≤ h ∨
        Module.finrank ℝ (LinearMap.range L.Jop) ≤ h) →
      ∑ i ∈ univ.filter (fun i : Fin n => h ≤ i.val), ST.σ i ^ 2 ≤ L.eErr ^ 2) ∧
    -- 3. the lower bounds for the singular values and the Hilbert--Schmidt norm of `J`
    (0 < L.wNorm → ∀ (n : ℕ) (ST : SingularSystem L.Tstar n) (SJ : SingularSystem L.Jop n),
      (∀ i, max (ST.σ i - L.eErr) 0 / L.wNorm ≤ SJ.σ i) ∧
        max (hsNorm L.Tstar - L.eErr) 0 / L.wNorm ≤ hsNorm L.Jop) ∧
    -- 4. after the removal of `U` the projection of the table vanishes
    (∀ U : Submodule ℝ (WL2 L.law ℝ), U ≤ L.U0 → projU L.law U (L.Yminus U) = 0) ∧
    -- 5. a positive directional effect
    (∀ (U : Submodule ℝ (WL2 L.law ℝ)) (hU : U ≤ L.U0),
      ‖projU L.law U (L.Ytab - L.toLastTarget.Fstab)‖ <
          hsNorm (L.Tstar ∘ₗ projSub L.law L.U0 U hU) →
        L.lastEffect U = ‖projU L.law U L.Ytab‖ ∧ 0 < ‖projU L.law U L.Ytab‖) := by
  refine ⟨⟨L.factor, L.error⟩, ?_, ?_, L.minus_eq_zero, ?_⟩
  -- 2. the tail of the singular values
  · intro hEY n ST h hrank
    have hr : Module.finrank ℝ (LinearMap.range L.Tact) ≤ h := by
      rw [L.factor]
      rcases hrank with hW | hJ
      · exact le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) hW
      · rw [LinearMap.range_comp]
        exact le_trans (Submodule.finrank_map_le _ _) hJ
    have h1 : hsNorm (L.Tstar - L.Tact) ≤ L.eErr := by
      rw [← neg_sub, strong_hs_neg]
      exact L.error
    exact (hEY L.Tstar L.Tact n ST h hr).trans (pow_le_pow_left₀ (strong_hs_nonneg _) h1 2)
  -- 3. the lower bounds
  · intro hw n ST SJ
    refine ⟨fun i => ?_, ?_⟩
    · rw [div_le_iff₀ hw]
      refine max_le ?_ (mul_nonneg (SJ.σ_nonneg i) hw.le)
      linarith [ST.sv_compare SJ hw.le L.bound i]
    · rw [div_le_iff₀ hw]
      refine max_le ?_ (mul_nonneg (strong_hs_nonneg _) hw.le)
      linarith [L.hs_bound]
  -- 5. a positive directional effect
  · intro U hU hlt
    rw [L.hs_Tstar_proj U hU, map_sub] at hlt
    have h1 : 0 < ‖projU L.law U L.Ytab‖ := by
      have h2 := norm_sub_norm_le (projU L.law U L.toLastTarget.Fstab) (projU L.law U L.Ytab)
      rw [norm_sub_rev] at h2
      linarith
    refine ⟨?_, h1⟩
    unfold LastBoundary.lastEffect
    rw [L.minus_eq_zero U hU, inner_zero_right, sub_zero]

end Affine

section Curvature
variable {Ξ A D Φ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [Fintype D]
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- Theorem 513. Curvature with a free output. The parameters are the output matrix `W` (coordinates
`A × D`, varying independently) and the remaining parameters `φ`, in Euclidean coordinates; the model is
`LastModel` (the state is a vector of `ℝ^D`, any finite-dimensional Euclidean space is of this form); `M.risk`
is the mean logarithmic risk over the training law; `ω` is the domination factor (`hdom`); `R` is twice
continuously differentiable (`hR`); `m = dim E > 0` (`hm`). `ST` is a singular value decomposition of `T_*`
(`s_k = ST.sv k`). Item 1: `eigCount` counts the eigenvalues of the Hessian with multiplicity; the bound is
`ω a_θ ((s_k - e)/w)²` with `a_θ = M.aTheta θ`. Item 2: `θ_*` is a local minimum of `R` on the whole
(open) parameter space, `γ_* = M.gammaAt ω θ_*`. -/
theorem curvature_free_output (M : LastModel Ξ A D Φ) (ω : ℝ) (hω : 0 < ω)
    (hdom : ∀ ξ, ω * M.target.law.mass ξ ≤ M.train.mass ξ)
    (hR : ContDiff ℝ 2 M.risk) (hm : 0 < M.target.m) :
    -- 1. at least `k m` eigenvalues of the Hessian are large
    (∀ (n : ℕ) (ST : SingularSystem M.target.Tstar n) (k : ℕ) (θ : ParamSpace A D Φ),
      (M.atθ θ).eErr < ST.sv k →
      k * M.target.m ≤ eigCount (hessOp M.risk θ)
        (ω * M.aTheta θ * ((ST.sv k - (M.atθ θ).eErr) / (M.atθ θ).wNorm) ^ 2)) ∧
    -- 2. the trace of the Hessian at a local minimum
    (∀ θs : ParamSpace A D Φ, IsLocalMin M.risk θs → (M.atθ θs).eErr < hsNorm M.target.Tstar →
      0 < M.gammaAt ω θs ∧ M.gammaAt ω θs ≤ LinearMap.trace ℝ _ (hessOp M.risk θs)) := by
  exact ⟨fun n ST k θ hek => curvature_count M hω hdom hR n ST k θ hek,
    fun θs hmin he => curvature_trace M hω hdom hR hm θs hmin he⟩

variable [MeasurableSpace (ParamSpace A D Φ)] [BorelSpace (ParamSpace A D Φ)]

/-- Corollary 514. Volume of the ensemble. `θ_*` is a minimum of Theorem 513 (a local minimum with
`e_* < ‖T_*‖_HS`), `γ_* = M.gammaAt ω θ_*`. The Liouville formula for the entropy of a flow
(`LiouvilleEntropyFormula`) and the formula for the entropy under an injective map (`EntropyChangeFormula`)
are the formulas cited by the paper and enter as hypotheses. The neighborhood `N` of `θ_*` is open; the
ensemble remaining in `N` means that the support of the initial density lies in `N` and that the
trajectories stay in `N` on `[0, t]`. In item 2 the ball is a convex ball in `N`, and `Msup` is a bound of
`‖∇²R‖` on it (the supremum is the least bound). -/
theorem ensemble_volume (hLiou : LiouvilleEntropyFormula (ParamSpace A D Φ))
    (hStep : EntropyChangeFormula (ParamSpace A D Φ))
    (M : LastModel Ξ A D Φ) (ω : ℝ) (hω : 0 < ω)
    (hdom : ∀ ξ, ω * M.target.law.mass ξ ≤ M.train.mass ξ)
    (hR : ContDiff ℝ 2 M.risk) (hm : 0 < M.target.m)
    (θs : ParamSpace A D Φ) (hmin : IsLocalMin M.risk θs)
    (he : (M.atθ θs).eErr < hsNorm M.target.Tstar) :
    ∃ N : Set (ParamSpace A D Φ), IsOpen N ∧ θs ∈ N ∧
      -- 1. the flow `θ' = -∇R`
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ → Ω → ParamSpace A D Φ) (ρ₀ : ParamSpace A D Φ → ℝ) (t : ℝ), 0 ≤ t →
        (∀ x, 0 ≤ ρ₀ x) → HasCompactSupport ρ₀ → tsupport ρ₀ ⊆ N →
        Integrable (fun x => ρ₀ x * Real.log (ρ₀ x)) →
        P.map (X 0) = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) →
        (∀ s, AEMeasurable (X s) P) →
        (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 t, X s ω ∈ N ∧
          HasDerivWithinAt (fun r => X r ω) (-(gradient M.risk (X s ω))) (Set.Icc 0 t) s) →
        diffEntropy (P.map (X t)) - diffEntropy (P.map (X 0)) =
            -∫ s in (0 : ℝ)..t, ∫ ω, LinearMap.trace ℝ _ (hessOp M.risk (X s ω)) ∂P ∧
          -∫ s in (0 : ℝ)..t, ∫ ω, LinearMap.trace ℝ _ (hessOp M.risk (X s ω)) ∂P ≤
            -(M.gammaAt ω θs * t / 2)) ∧
      -- 2. a gradient step from a ball in `N`
      (∀ (c : ParamSpace A D Φ) (r η Msup : ℝ), Metric.ball c r ⊆ N → 0 < η →
        (∀ θ ∈ Metric.ball c r, ‖fderiv ℝ (gradient M.risk) θ‖ ≤ Msup) → η * Msup < 1 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : Ω → ParamSpace A D Φ) (ρ₀ : ParamSpace A D Φ → ℝ),
        (∀ x, 0 ≤ ρ₀ x) → HasCompactSupport ρ₀ → tsupport ρ₀ ⊆ Metric.ball c r →
        Integrable (fun x => ρ₀ x * Real.log (ρ₀ x)) →
        P.map X = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) → AEMeasurable X P →
        diffEntropy (P.map (fun ω => X ω - η • gradient M.risk (X ω))) - diffEntropy (P.map X) ≤
          -(η * M.gammaAt ω θs / 2)) := by
  obtain ⟨hγ, htr⟩ := curvature_trace M hω hdom hR hm θs hmin he
  refine ⟨traceNhd M.risk θs (M.gammaAt ω θs), traceNhd_open hR θs _, mem_traceNhd hγ htr, ?_, ?_⟩
  · intro Ω _ P _ X ρ₀ t ht hρ hcs hsup hint hlaw hmeas htraj
    exact flow_entropy hLiou hR θs _ Ω P X ρ₀ t ht hρ hcs hsup hint hlaw hmeas htraj
  · intro c r η Msup hball hη hM hη1 Ω _ P _ X ρ₀ hρ hcs hsup hint hlaw hX
    exact step_entropy hStep hR θs _ c r η Msup hball hη hM hη1 Ω P X ρ₀ hρ hcs hsup hint hlaw hX

end Curvature

section Natural
open P04 Support
universe u

/-- Proposition 515. Natural cancellation of the remaining arguments. -/
theorem natural_cancellation (T : TwoGroupTables.{u}) (μ : ℝ) (hμ : 0 < μ)
    (hH : ∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits x)) :
    -- 1. the response on the unexplained part
    T.WA * T.J = T.Ltab * T.PB ∧
    -- 2. its deviation from the target
    frobNorm (T.WA * T.J - T.Lstar * T.PB) ≤ Real.sqrt (2 * T.LN / μ) ∧
    -- 3. a sufficient condition of a nonzero response
    (Real.sqrt (2 * T.LN / μ) < frobNorm (T.Lstar * T.PB) → T.WA * T.J ≠ 0) := by
  have h1 := natcanc_WA_J T
  have h2 : frobNorm (T.WA * T.J - T.Lstar * T.PB) ≤ Real.sqrt (2 * T.LN / μ) := by
    rw [h1, ← Matrix.sub_mul]
    calc frobNorm ((T.Ltab - T.Lstar) * T.PB)
        ≤ frobNorm (T.Ltab - T.Lstar) * opNorm T.PB := frobNorm_mul_le _ _
      _ ≤ frobNorm (T.Ltab - T.Lstar) * 1 :=
          mul_le_mul_of_nonneg_left (natcanc_opNorm_PB T) (frobNorm_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          exact natcanc_frob_Ltab_sub_Lstar T μ hμ hH
  refine ⟨h1, h2, fun hlt hWJ => ?_⟩
  rw [hWJ, natcanc_frobNorm_zero_sub] at h2
  linarith

end Natural

section Roles
universe u
open Classical in
/-- Lemma 516. Cancellation of the contribution of separate roles. `T` is the pair of tables of
Proposition 515; `role i x` is the original role `i` of the row `x` (of the joint construction); each
block of `B` (each coordinate of `b`, except the unit one) is a function of one role (`hB`); the class
function `k(S(x))` (`cls x` is `S(x)`) is centered (`hk0`, it kills the unit coordinate) and has zero
conditional mean over each role (`hkr`: the sum of `w_x k(S(x))` over the rows with a given value of the role
is zero). Then `H_B c = 0` for `c_x = √w_x k(S(x))`. -/
theorem roles_cancellation (T : TwoGroupTables.{u}) {ι : Type*} {V : ι → Type*}
    (role : ∀ i, T.Row → V i) {Sv : Type*} (cls : T.Row → Sv) (k : Sv → ℝ)
    (hB : ∀ f, f ≠ T.one → ∃ (i : ι) (β : V i → ℝ), ∀ x, T.b x f = β (role i x))
    (hk0 : ∑ x, T.w x * k (cls x) = 0)
    (hkr : ∀ (i : ι) (r : V i), ∑ x ∈ univ.filter (fun x => role i x = r), T.w x * k (cls x) = 0) :
    T.HB.mulVec (fun x => Real.sqrt (T.w x) * k (cls x)) = 0 := by
  funext f
  have hterm : T.HB.mulVec (fun x => Real.sqrt (T.w x) * k (cls x)) f =
      ∑ x, T.w x * k (cls x) * T.b x f := by
    simp only [Matrix.mulVec, dotProduct, TwoGroupTables.HB, Matrix.of_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h := Real.mul_self_sqrt (T.w_pos x).le
    calc Real.sqrt (T.w x) * T.b x f * (Real.sqrt (T.w x) * k (cls x))
        = (Real.sqrt (T.w x) * Real.sqrt (T.w x)) * k (cls x) * T.b x f := by ring
      _ = T.w x * k (cls x) * T.b x f := by rw [h]
  rw [Pi.zero_apply, hterm]
  by_cases hf : f = T.one
  · subst hf
    simp only [T.unit, mul_one]
    exact hk0
  · obtain ⟨i, β, hβ⟩ := hB f hf
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image (role i))
      (g := role i) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    have : ∀ x ∈ Finset.univ.filter (fun x => role i x = r),
        T.w x * k (cls x) * T.b x f = β r * (T.w x * k (cls x)) := by
      intro x hx
      rw [hβ x, (Finset.mem_filter.mp hx).2]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hkr i r, mul_zero]

end Roles

end
end LTIntRelease.LTInt.Ch5
