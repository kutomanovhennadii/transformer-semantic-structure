/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 412 and Corollary 413: the
derivative estimate with the pseudoinverse and the integration along the curve). They are not
statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Lemmas.Calculus

namespace LTIntRelease.LTInt.Ch4
open Finset Filter Topology
open scoped Matrix
open scoped Matrix.L2OpNorm
noncomputable section

section Linear

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]

theorem mcl_norm_le (M : Matrix a b ℝ) (u : EuclideanSpace ℝ b) : ‖mcl M u‖ ≤ ‖M‖ * ‖u‖ :=
  Matrix.l2_opNorm_mulVec M u

theorem mcl_sub (A B : Matrix a b ℝ) (u : EuclideanSpace ℝ b) :
    mcl (A - B) u = mcl A u - mcl B u := by
  rw [mcl_apply, mcl_apply, mcl_apply, Matrix.sub_mulVec]
  rfl

theorem mulVec_eq_zero_iff_mcl (M : Matrix a b ℝ) (v : b → ℝ) :
    M *ᵥ v = 0 ↔ mcl M ((WithLp.equiv 2 (b → ℝ)).symm v) = 0 := by
  rw [mcl_apply, Equiv.apply_symm_apply]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    exact congrArg (WithLp.equiv 2 (a → ℝ)) h

end Linear

section Curve

variable {ι o r : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o] [Fintype r]
  [DecidableEq r]

theorem mcl_idem {P : Matrix ι ι ℝ} (hP : IsOrthProj P) (u : EuclideanSpace ℝ ι) :
    mcl P (mcl P u) = mcl P u := by
  rw [← mcl_mul, hP.2]

theorem PT_mul_P {PT P : Matrix ι ι ℝ} {Db : Matrix r ι ℝ} (hP : IsOrthProj P)
    (hker : ∀ u, mcl P u = u ↔ (mcl PT u = u ∧ mcl Db u = 0)) : PT * P = P :=
  mcl_injective fun u => by
    rw [mcl_mul]
    exact ((hker _).1 (mcl_idem hP u)).1

/-- The projector onto the directions of the tangent space that change the input reading is
`PT - P = J⁺ J`, where `J = Db PT`. -/
theorem tangent_split {PT P : Matrix ι ι ℝ} {Db : Matrix r ι ℝ} (hPT : IsOrthProj PT)
    (hP : IsOrthProj P) (hker : ∀ u, mcl P u = u ↔ (mcl PT u = u ∧ mcl Db u = 0)) :
    PT - P = Support.pinv (Db * PT) * (Db * PT) := by
  have hPTP : PT * P = P := PT_mul_P hP hker
  have hPPT : P * PT = P := by
    have := congrArg Matrix.transpose hPTP
    rwa [Matrix.transpose_mul, hP.1, hPT.1] at this
  have hproj : IsOrthProj (PT - P) := by
    refine ⟨by rw [Matrix.transpose_sub, hPT.1, hP.1], ?_⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPT.2, hPTP, hPPT, hP.2]
    abel
  refine orthProj_eq_of_ker hproj (pinv_mul_isOrthProj _) fun v => ?_
  rw [pinv_mul_mulVec_eq_zero_iff, mulVec_eq_zero_iff_mcl, mulVec_eq_zero_iff_mcl]
  set u := (WithLp.equiv 2 (ι → ℝ)).symm v
  rw [mcl_sub, mcl_mul, sub_eq_zero]
  constructor
  · intro h
    rw [h]
    exact ((hker (mcl P u)).1 (mcl_idem hP u)).2
  · intro h
    have h2 : mcl P (mcl PT u) = mcl PT u :=
      (hker (mcl PT u)).2 ⟨mcl_idem hPT u, h⟩
    rw [← mcl_mul, hPPT] at h2
    exact h2.symm

theorem deriv_comp_fderiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : EuclideanSpace ℝ ι → E') (w : ℝ → EuclideanSpace ℝ ι) (τ : ℝ)
    (hf : DifferentiableAt ℝ f (w τ)) (hw : DifferentiableAt ℝ w τ) :
    deriv (fun τ' => f (w τ')) τ = fderiv ℝ f (w τ) (deriv w τ) :=
  (hf.hasFDerivAt.comp_hasDerivAt τ hw.hasDerivAt).deriv

/-- Theorem 412, item 1, at one parameter. -/
theorem estimate_one {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r} (sec : AdmissibleSection G b) {τ : ℝ}
    (hτ : τ ∈ Set.Icc sec.lo sec.hi) :
    ‖deriv (fun τ' => G (sec.w τ')) τ‖ ≤
      ‖jacobian G (sec.w τ) * sec.PT τ * sec.P τ‖ * ‖mcl (sec.P τ) (deriv sec.w τ)‖ +
        ‖jacobian G (sec.w τ) * sec.PT τ *
            Support.pinv (jacobian b (sec.w τ) * sec.PT τ)‖ *
          ‖deriv (fun τ' => b (sec.w τ')) τ‖ := by
  have hPT := sec.tangent_proj τ hτ
  obtain ⟨hP, hker'⟩ := sec.kernel_proj τ hτ
  have hker : ∀ u, mcl (sec.P τ) u = u ↔
      (mcl (sec.PT τ) u = u ∧ mcl (jacobian b (sec.w τ)) u = 0) := by
    intro u
    rw [mcl_jacobian]
    exact hker' u
  have hsplit := tangent_split hPT hP hker
  have hv : mcl (sec.PT τ) (deriv sec.w τ) = deriv sec.w τ := sec.velocity_admissible τ hτ
  have hdG := deriv_comp_fderiv G sec.w τ (sec.G_diff τ hτ) (sec.w_diff τ hτ)
  have hdb := deriv_comp_fderiv b sec.w τ (sec.b_diff τ hτ) (sec.w_diff τ hτ)
  have hJv : mcl (jacobian b (sec.w τ) * sec.PT τ) (deriv sec.w τ) =
      deriv (fun τ' => b (sec.w τ')) τ := by
    rw [mcl_mul, hv, mcl_jacobian, hdb]
  have hvsplit : deriv sec.w τ = mcl (sec.P τ) (deriv sec.w τ) +
      mcl (Support.pinv (jacobian b (sec.w τ) * sec.PT τ))
        (mcl (jacobian b (sec.w τ) * sec.PT τ) (deriv sec.w τ)) := by
    have := congrArg (fun M => mcl M (deriv sec.w τ)) hsplit
    simp only [mcl_sub, mcl_mul, hv] at this
    have hJd : mcl (jacobian b (sec.w τ) * sec.PT τ) (deriv sec.w τ) =
        mcl (jacobian b (sec.w τ)) (deriv sec.w τ) := by rw [mcl_mul, hv]
    rw [hJd]
    exact sub_eq_iff_eq_add'.1 this
  have hGv : fderiv ℝ G (sec.w τ) (deriv sec.w τ) =
      mcl (jacobian G (sec.w τ) * sec.PT τ) (deriv sec.w τ) := by
    rw [mcl_mul, hv, mcl_jacobian]
  have key : mcl (jacobian G (sec.w τ) * sec.PT τ) (deriv sec.w τ) =
      mcl (jacobian G (sec.w τ) * sec.PT τ * sec.P τ) (mcl (sec.P τ) (deriv sec.w τ)) +
        mcl (jacobian G (sec.w τ) * sec.PT τ *
          Support.pinv (jacobian b (sec.w τ) * sec.PT τ))
          (mcl (jacobian b (sec.w τ) * sec.PT τ) (deriv sec.w τ)) := by
    conv_lhs => rw [hvsplit]
    rw [map_add, mcl_mul _ (sec.P τ), mcl_mul _ (Support.pinv _), mcl_idem hP]
  rw [hdG, hGv, key]
  refine (norm_add_le _ _).trans (add_le_add (mcl_norm_le _ _) ?_)
  rw [← hJv]
  exact mcl_norm_le _ _

/-- The change of the response along a smooth section is bounded by the integral of the bound. -/
theorem section_change_le {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r} (sec : AdmissibleSection G b) :
    ‖G (sec.w sec.hi) - G (sec.w sec.lo)‖ ≤
      ∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ := by
  have hle := sec.lo_lt.le
  have hd : ∀ τ ∈ Set.uIcc sec.lo sec.hi, HasDerivAt (fun τ' => G (sec.w τ'))
      (deriv (fun τ' => G (sec.w τ')) τ) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hle] at hτ
    have : DifferentiableAt ℝ (fun τ' => G (sec.w τ')) τ :=
      (sec.G_diff τ hτ).comp τ (sec.w_diff τ hτ)
    exact this.hasDerivAt
  have hcont : ContinuousOn (deriv fun τ' => G (sec.w τ')) (Set.uIcc sec.lo sec.hi) := by
    rw [Set.uIcc_of_le hle]
    exact sec.response_cont
  have hint : IntervalIntegrable (deriv fun τ' => G (sec.w τ')) MeasureTheory.volume sec.lo
      sec.hi := hcont.intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  calc ‖∫ τ in sec.lo..sec.hi, deriv (fun τ' => G (sec.w τ')) τ‖
      ≤ ∫ τ in sec.lo..sec.hi, ‖deriv (fun τ' => G (sec.w τ')) τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ :=
        intervalIntegral.integral_mono_on hle hint.norm sec.bound_integrable
          fun τ hτ => estimate_one sec hτ

/-- Theorem 412, item 3. -/
theorem constant_reading {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r} (sec : AdmissibleSection G b)
    (hb : ∀ τ ∈ Set.Icc sec.lo sec.hi, b (sec.w τ) = b (sec.w sec.lo)) :
    ∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ =
      ∫ τ in sec.lo..sec.hi, ‖jacobian G (sec.w τ) * sec.P τ‖ * ‖deriv sec.w τ‖ := by
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [Set.uIcc_of_le sec.lo_lt.le] at hτ
  have hPT := sec.tangent_proj τ hτ
  obtain ⟨hP, hker'⟩ := sec.kernel_proj τ hτ
  have hker : ∀ u, mcl (sec.P τ) u = u ↔
      (mcl (sec.PT τ) u = u ∧ mcl (jacobian b (sec.w τ)) u = 0) := by
    intro u
    rw [mcl_jacobian]
    exact hker' u
  have hv : mcl (sec.PT τ) (deriv sec.w τ) = deriv sec.w τ := sec.velocity_admissible τ hτ
  have hdb := deriv_comp_fderiv b sec.w τ (sec.b_diff τ hτ) (sec.w_diff τ hτ)
  have h1 : HasDerivWithinAt (fun τ' => b (sec.w τ')) (deriv (fun τ' => b (sec.w τ')) τ)
      (Set.Icc sec.lo sec.hi) τ :=
    (((sec.b_diff τ hτ).comp τ (sec.w_diff τ hτ)).hasDerivAt).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun τ' => b (sec.w τ')) 0 (Set.Icc sec.lo sec.hi) τ :=
    (hasDerivWithinAt_const τ (Set.Icc sec.lo sec.hi) (b (sec.w sec.lo))).congr
      (fun x hx => hb x hx) (hb τ hτ)
  have hzero : deriv (fun τ' => b (sec.w τ')) τ = 0 :=
    (uniqueDiffOn_Icc sec.lo_lt τ hτ).eq_deriv _ h1 h2
  have hPv : mcl (sec.P τ) (deriv sec.w τ) = deriv sec.w τ :=
    (hker _).2 ⟨hv, by rw [mcl_jacobian, ← hdb, hzero]⟩
  have hPTP := PT_mul_P hP hker
  show ‖jacobian G (sec.w τ) * sec.PT τ * sec.P τ‖ * ‖mcl (sec.P τ) (deriv sec.w τ)‖ +
    ‖jacobian G (sec.w τ) * sec.PT τ * Support.pinv (jacobian b (sec.w τ) * sec.PT τ)‖ *
      ‖deriv (fun τ' => b (sec.w τ')) τ‖ = _
  rw [hzero, hPv, Matrix.mul_assoc, hPTP, norm_zero, mul_zero, add_zero]

/-- Theorem 412, item 2: the change of the response along a chain is bounded by the sum. -/
theorem chain_bound {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r} {z₀ z : EuclideanSpace ℝ ι} {B : ℝ}
    (h : ResponseChain G b z₀ z B) : ‖G z - G z₀‖ ≤ B := by
  induction h with
  | refl => simp
  | @smooth z₁ B sec hlo prev ih =>
    subst hlo
    calc ‖G (sec.w sec.hi) - G z₀‖
        ≤ ‖G (sec.w sec.hi) - G (sec.w sec.lo)‖ + ‖G (sec.w sec.lo) - G z₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ) + B :=
          add_le_add (section_change_le sec) ih
      _ = B + ∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ := add_comm _ _
  | @finite z₁ B z₂ β hβ prev ih =>
    have := norm_sub_le_norm_sub_add_norm_sub (G z₂) (G z₁) (G z₀)
    linarith

end Curve

end
end LTIntRelease.LTInt.Ch4
