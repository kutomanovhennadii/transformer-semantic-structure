/- Chapter 8, Section 8.12 of the paper: "The Boundary of an Inference from the Saving at Execution".
Proposition 793. -/
import LTIntRelease.Chapter08.Section12.Lemmas
import LTIntRelease.Chapter05.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset Ch5 Bypass Filter Topology
noncomputable section

/-! ### Proposition 793. The saving at execution does not determine the trajectory -/

set_option maxHeartbeats 1000000 in
/-- Proposition 793 (The saving at execution does not determine the trajectory). The language is `Bypass.law` on the
prefixes `Bypass.textPrefixes`: the lower value `χ = uv` has repeated distinguishing uses `Bypass.uses`. The profile is the
smooth causal transformer of Section 5.8 with six blocks; all its parameters are trained by full gradient descent on the
expected risk. The price is that of Definition 650 on the complete live boundary after the first prefix.
1. Two configurations of the profile have the exact natural predictions of the language: `θr` reads the previously
   computed record, `θb` is a full bypass. The price of the reading is strictly less than the price of every full bypass
   with the same natural predictions.
2. The open set `V` of starts comes arbitrarily close to `θb`. For every start of `V` and every constant step up to `η₀`
   gradient descent converges to a trained configuration with exact natural predictions, a local minimum of the risk
   (Definition 454), at which the error of the required transfer exceeds one constant `c > 0`.
Consequently, although along each of these trajectories the saving at execution of Definition 771 is at least `g > 0` from
some step on, the directed estimate holds for no `a > 0` and no summable remainder. -/
theorem saving_does_not_determine_trajectory {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ) (V : Set (ParSpace (Option Bool) Bool d 6 w)), IsOpen V ∧ V.Nonempty ∧
      (∃ θr θb : ParSpace (Option Bool) Bool d 6 w,
        IsExact ε textPrefixes law θr ∧ IsExact ε textPrefixes law θb ∧ θb ∈ closure V ∧
        FollowsRecord (boundary ε uses (asTheta θr)) (reader ε uses (asTheta θr)) ∧
        FullBypass (boundary ε uses (asTheta θb)) (reader ε uses (asTheta θb)) ∧
        Nonempty (ModelPrice (O := Bool) (d := d) (L := 6) (w := w) ε uses (asTheta θb)) ∧
        ∃ T : ModelPrice (O := Bool) (d := d) (L := 6) (w := w) ε uses (asTheta θr), ∀ θ', IsExact ε textPrefixes law θ' →
          FullBypass (boundary ε uses (asTheta θ')) (reader ε uses (asTheta θ')) →
          ∀ T' : ModelPrice (O := Bool) (d := d) (L := 6) (w := w) ε uses (asTheta θ'), T.1.cost < T'.1.cost) ∧
      ∃ η₀ > 0, ∃ c > 0, ∃ g > 0, ∀ θ ∈ V, 0 < excessRisk ε textPrefixes Bypass.mass law θ ∧ ∀ η, 0 < η → η ≤ η₀ →
        (∃ θs, Tendsto (fun n => (gradStep (excessRisk ε textPrefixes Bypass.mass law) η)^[n] θ) atTop (𝓝 θs) ∧
          IsExact ε textPrefixes law θs ∧ IsLocalMin (excessRisk ε textPrefixes Bypass.mass law) θs ∧
          c < (execution ε uses law fun _ => (softmax_isLaw _).1).e θs ()) ∧
        (∀ᶠ t in atTop, g ≤ (ways ε textPrefixes uses ((gradStep (excessRisk ε textPrefixes Bypass.mass law) η)^[t] θ)).saving) ∧
        ∀ a r, ¬ DirectedDecrease (execution ε uses law fun _ => (softmax_isLaw _).1)
          (fun t _ => ways ε textPrefixes uses ((gradStep (excessRisk ε textPrefixes Bypass.mass law) η)^[t] θ))
          (fun t => (gradStep (excessRisk ε textPrefixes Bypass.mass law) η)^[t] θ) a r := by
  obtain ⟨d, w, θ₀, hθ⟩ := exists_realization (O := Bool) uses textPrefixes (fun p hp => prefixes_admissible hp) hε
  have hlaw : ∀ p, IsLaw (law p) := fun _ => (softmax_isLaw _).1
  have hex : ∀ U, (∀ p ∈ textPrefixes, (transformer ε (withOutput θ₀ U)).response p = logits (symbols p)) →
      IsExact ε textPrefixes law (toPar (withOutput θ₀ U)) := fun U hU p hp => congrArg softmax (hU p hp)
  -- the reading
  obtain ⟨Ur, h1, h1'⟩ := realize hθ uses_mem (fun p => logits (symbols p)) answer (fun _ _ => 0)
    (fun w' => by
      show ∑ a : Bool, sg w' * sg a = 0
      rw [Fintype.sum_bool]
      simp [sg]) (fun _ _ => map_zero _) fun s w' => by rw [natural_logits, add_zero]
  obtain ⟨Tr, hTr, hcr⟩ := linear_cost _ _ _ _ h1'
  -- the bypass
  obtain ⟨Ub, h2, h2'⟩ := realize hθ uses_mem (fun p => logits (symbols p)) (fun _ => 0)
    (natural uses fun p => logits (symbols p)) (fun _ => map_zero _) (fun s w' => total_centered _)
    fun s w' => by rw [smul_zero, zero_add]
  obtain ⟨Tb, hTb, -⟩ := linear_cost _ _ _ _ h2'
  have herr : 0 < (execution ε uses law hlaw).e (toPar (withOutput θ₀ Ub)) () := by
    rw [error_eq]
    refine sum_pos' (fun i _ => mul_nonneg (by norm_num)
      (div_nonneg (sum_nonneg fun o _ => sq_nonneg _) zero_le_two)) ⟨((true, true), (true, false), true), mem_univ _, ?_⟩
    refine mul_pos (by norm_num) (div_pos (lt_of_le_of_ne (sum_nonneg fun o _ => sq_nonneg _) fun h0 => ?_) two_pos)
    have h3 := (sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg _).1 h0.symm
    have h4 : softmax ((transformer ε (withOutput θ₀ Ub)).readMix uses (true, true) (chi (true, false)) (uses.t true)) =
        softmax (logits (symbols (uses.x₂ ((true, false), true)))) :=
      funext fun o => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h3 o (mem_univ o)))
    have h5 := centered_eq h4
    rw [← mix_model, h2' (true, true) _ (chi_coef _), smul_zero, zero_add, natural_logits] at h5
    have h6 := h5.trans (natural_logits (true, false) true)
    have h7 : (2 : ℝ) • answer true = 0 := by
      have h8 : chi (true, true) = 1 := by norm_num [chi, sg]
      have h9 : chi (true, false) = -1 := by norm_num [chi, sg]
      rw [h8, h9, one_smul, neg_smul, one_smul] at h6
      rw [two_smul]
      nth_rewrite 1 [h6]
      exact neg_add_cancel _
    exact answer_ne ((smul_eq_zero.1 h7).resolve_left two_ne_zero)
  obtain ⟨c, hc⟩ : ∃ c, c = (execution ε uses law hlaw).e (toPar (withOutput θ₀ Ub)) () / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ half_pos herr
  obtain ⟨V, hVo, hVc, hVp, η₀, hη₀, hV⟩ := risk_basin false hε hθ.natural (fun p _ => mass_pos p)
    (fun p _ => law_pos p) (fun p _ => (hlaw p).total) (hex Ub h2) (uses_mem ((true, true), true)) (o₁ := true)
    (by decide) (ψ := fun θ => (execution ε uses law hlaw).e θ () - c)
    ((error_continuous hlaw hε).sub continuous_const) (by
      show 0 < (execution ε uses law hlaw).e (toPar (withOutput θ₀ Ub)) () - c
      rw [hc]
      linarith)
  obtain ⟨-, hnn, -⟩ := risk_local false hε hθ.natural (ω := Bypass.mass) (fun p _ => mass_pos p) (fun p _ => law_pos p)
    (fun p _ => (hlaw p).total) (hex Ub h2)
  have hs := sub_pos.2 one_lt_sqrt_two
  refine ⟨d, w, V, hVo, closure_nonempty_iff.1 ⟨_, hVc⟩, ⟨toPar (withOutput θ₀ Ur), toPar (withOutput θ₀ Ub),
    hex Ur h1, hex Ub h2, hVc, fun s s' w' => ?_, ?_, ⟨⟨Tb, hTb⟩⟩, ⟨Tr, hTr⟩, fun θ' h3 h4 T' => ?_⟩, η₀, hη₀, c, hc0,
    (Real.sqrt 2 - 1) * qNorm answer / 2, half_pos (mul_pos hs answer_pos), fun θ hθV => ⟨hVp θ hθV, fun η hη hη' => ?_⟩⟩
  · show ‖(modelState ε uses (withOutput θ₀ Ur)).G ((modelState ε uses (withOutput θ₀ Ur)).records s')
      ((modelState ε uses (withOutput θ₀ Ur)).residuals s) w' - (modelState ε uses (withOutput θ₀ Ur)).Y s' w'‖ ≤ 1 / 2
    rw [swap_eq, Y_eq, h1' s _ (chi_coef s'), h1' s' _ (chi_coef s'), sub_self, norm_zero]
    norm_num
  · show (modelState ε uses (withOutput θ₀ Ub)).Yneg = (modelState ε uses (withOutput θ₀ Ub)).Y
    funext s w'
    rw [Yneg_eq, Y_eq, h2' s _ (chi_coef s), h2' s 0 (Or.inl rfl), smul_zero, smul_zero]
  · have h5 : linearCost (res (boundary ε uses (withOutput θ₀ Ur))) answer (fun _ _ => 0) = qNorm answer := by
      have h6 : lipSum (res (boundary ε uses (withOutput θ₀ Ur)))
          (fun _ _ => (0 : EuclideanSpace ℝ Bool)) = 0 :=
        sum_eq_zero fun s _ => sum_eq_zero fun s' _ => by rw [sub_self, qNorm_zero, zero_div]
      unfold linearCost
      rw [h6, zero_mul, add_zero]
    have h7 := bypass_cost _ _ h4 T'.1 T'.2
    rw [Y_model, signal_of (natural_exact h3)] at h7
    refine lt_of_le_of_lt (hcr.trans h5.le) (lt_of_lt_of_le ?_ h7)
    exact lt_mul_of_one_lt_left answer_pos one_lt_sqrt_two
  · obtain ⟨θs, ⟨h3, h4⟩, h5⟩ := (hV θ hθV).2.2 η hη hη'
    have h6 : c < (execution ε uses law hlaw).e θs () := sub_pos.1 h4
    have h0 : excessRisk ε textPrefixes Bypass.mass law θs = 0 := by
      refine sum_eq_zero fun p hp => ?_
      rw [h3 p hp, finiteKL_self, mul_zero]
    refine ⟨⟨θs, h5, h3, Eventually.of_forall fun θ' => ?_, h6⟩, ?_⟩
    · rw [h0]
      exact hnn θ'
    · refine not_directed hlaw hε hθ uses_mem _ h5 (rest_of (natural_exact h3))
        (half_pos (mul_pos hs answer_pos)) ?_ hc0 h6
      rw [(savingBound_exact _ (natural_exact h3)).2]
      exact half_lt_self (mul_pos hs answer_pos)

end
end LTIntRelease.LTInt.Ch8
