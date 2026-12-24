/- Definition 540 and helper lemmas of Theorem 541: the cyclic task and the risk after a removal. -/
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors
import LTIntRelease.Chapter05.Section06.Lemmas.Curvature

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset P04
noncomputable section

/-- The uniform law on a finite nonempty set. -/
def uniformWeight (X : Type*) [Fintype X] [Nonempty X] : FinWeight X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  pos _ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

namespace Cyclic
variable (k : ℕ) [NeZero k]

/-- The inputs `(u, v)` and the context `c`, all uniform and independent. -/
abbrev inputs : FinWeight (ZMod k × ZMod k) := uniformWeight _

/-- The law of the context. -/
abbrev contexts : FinWeight (ZMod k) := uniformWeight _

/-- The tables of centered logits on the `k` alternatives, with the norm of `L²`. -/
abbrev Table := WL2 ((inputs k).prod (contexts k)) (EuclideanSpace ℝ (ZMod k))

/-- Definition 540: the class space `H` of all centered functions of `s = u + v`. -/
def classSpace : Submodule ℝ (WL2 (inputs k) ℝ) where
  carrier := {f | ∃ g : ZMod k → ℝ, ∑ s, g s = 0 ∧ ∀ x : ZMod k × ZMod k, f x = g (x.1 + x.2)}
  add_mem' := by
    rintro _ _ ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
    exact ⟨g + g', by simp only [Pi.add_apply, Finset.sum_add_distrib, hg, hg', add_zero],
      fun x => by rw [WL2.add_apply, h1, h2]; rfl⟩
  zero_mem' := ⟨0, by simp, fun x => rfl⟩
  smul_mem' := by
    rintro a _ ⟨g, hg, h1⟩
    exact ⟨a • g, by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hg, mul_zero],
      fun x => by rw [WL2.smul_apply, h1]; rfl⟩

/-- Definition 540: the centered target logits `T_* = d (e_{s+c} - ē)`. -/
def target (d : ℝ) : Table k :=
  WL2.mk _ fun p => (WithLp.equiv 2 (ZMod k → ℝ)).symm fun i =>
    d * ((if i = p.1.1 + p.1.2 + p.2 then 1 else 0) - (k : ℝ)⁻¹)

/-- Definition 540: the coefficient `γ = (e^d - 1) / (d (e^d + k - 1))`. -/
def gammaCoef (d : ℝ) : ℝ := (Real.exp d - 1) / (d * (Real.exp d + k - 1))

/-- The risk `E D(p_* ‖ softmax Y)` of a table of logits. -/
def risk (d : ℝ) (Y : Table k) : ℝ :=
  ∑ p, ((inputs k).prod (contexts k)).mass p * finiteKL (softmax (target k d p)) (softmax (Y p))

/-- `Φ(y) = log(k⁻¹ ∑ exp y_i)`. -/
def Phi (y : EuclideanSpace ℝ (ZMod k)) : ℝ := Real.log ((k : ℝ)⁻¹ * ∑ i, Real.exp (y i))

/-- The root-mean-square total variation distance between the predictions of two tables. -/
def rmsTV (Y Ym : Table k) : ℝ :=
  Real.sqrt (∑ p, ((inputs k).prod (contexts k)).mass p *
    totalVariation (softmax (Y p)) (softmax (Ym p)) ^ 2)

/-- The projector `Q = Q_H`. -/
def Q : Table k →ₗ[ℝ] Table k := Qop (inputs k) (contexts k) (classSpace k)

/-- The directional effect `j_H = ⟨QY / ‖QY‖, Q (Y - Y⁻)⟩` of Definition 485 for two tables. -/
def effect (Y Ym : Table k) : ℝ := ⟪(‖Q k Y‖)⁻¹ • Q k Y, Q k (Y - Ym)⟫_ℝ

variable {k}

theorem k_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))

theorem sum_target (d : ℝ) (p : (ZMod k × ZMod k) × ZMod k) : ∑ i, target k d p i = 0 := by
  show ∑ i : ZMod k, d * ((if i = p.1.1 + p.1.2 + p.2 then 1 else 0) - (k : ℝ)⁻¹) = 0
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ k_pos.ne', sub_self,
    mul_zero]

/-- Definition 540: `softmax T_* = ē + γ T_*`. -/
theorem softmax_target {d : ℝ} (hd : 0 < d) (p : (ZMod k × ZMod k) × ZMod k) (i : ZMod k) :
    softmax (target k d p) i = (k : ℝ)⁻¹ + gammaCoef k d * target k d p i := by
  obtain ⟨m, hm⟩ : ∃ m, m = p.1.1 + p.1.2 + p.2 := ⟨_, rfl⟩
  have hk := k_pos (k := k)
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hE : 1 < Real.exp d := Real.one_lt_exp_iff.2 hd
  have hT : ∀ i, target k d p i = d * ((if i = m then 1 else 0) - (k : ℝ)⁻¹) := fun i => by rw [hm]; rfl
  obtain ⟨z, hz⟩ : ∃ z, z = Real.exp (-(d * (k : ℝ)⁻¹)) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ Real.exp_pos _
  have hexp : ∀ i, Real.exp (target k d p i) = z * (1 + if i = m then Real.exp d - 1 else 0) := by
    intro i
    rw [hT, hz]
    split_ifs
    · rw [show 1 + (Real.exp d - 1) = Real.exp d by ring, ← Real.exp_add]
      congr 1
      ring
    · rw [add_zero, mul_one]
      congr 1
      ring
  have hsum : ∑ i, Real.exp (target k d p i) = z * (Real.exp d + k - 1) := by
    rw [Finset.sum_congr rfl fun i _ => hexp i, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    ring
  have hD : 0 < Real.exp d + k - 1 := by linarith
  unfold softmax gammaCoef
  rw [hsum, hexp, hT, mul_div_mul_left _ _ hz0.ne']
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

theorem mem_of_shift (d : ℝ) (i c : ZMod k) :
    (WL2.mk (inputs k) fun x => target k d (x, c) i) ∈ classSpace k := by
  refine ⟨fun s => d * ((if i = s + c then 1 else 0) - (k : ℝ)⁻¹), ?_, fun x => rfl⟩
  have h : ∀ s : ZMod k, (i = s + c) ↔ (s = i - c) := fun s => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ k_pos.ne', sub_self,
    mul_zero]

/-- `P_U` fixes the elements of `U`. -/
theorem projU_of_mem {X : Type*} [Fintype X] (μ : FinWeight X) (U : Submodule ℝ (WL2 μ ℝ))
    {f : WL2 μ ℝ} (hf : f ∈ U) : projU μ U f = f := by
  have h := congrArg (fun g : U => (g : WL2 μ ℝ)) ((stdOrthonormalBasis ℝ U).sum_repr ⟨f, hf⟩)
  refine WL2.ext fun x => ?_
  rw [projU_apply]
  have h2 := congrFun h x
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  rw [WL2.sum_apply] at h2
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
  rw [WL2.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  congr 1
  rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, WL2.inner_real]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_eq_mul, mul_assoc]
  rfl

/-- The target logits have zero mean over the context. -/
theorem centerC_target (d : ℝ) :
    centerC (inputs k) (contexts k) (target k d) = target k d := by
  refine WL2.ext fun p => ?_
  rw [show p = (p.1, p.2) from rfl, centerC_apply, sub_eq_self]
  ext i
  rw [euc_sum_apply]
  show ∑ c : ZMod k, (Fintype.card (ZMod k) : ℝ)⁻¹ *
    (d * ((if i = p.1.1 + p.1.2 + c then 1 else 0) - (k : ℝ)⁻¹)) = 0
  have h : ∀ c : ZMod k, (i = p.1.1 + p.1.2 + c) ↔ (c = i - (p.1.1 + p.1.2)) := fun c => by
    rw [eq_sub_iff_add_eq', eq_comm]
  simp only [h]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ,
    if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_inv_cancel₀ k_pos.ne', sub_self, mul_zero, mul_zero]

/-- `Q` preserves the target logits. -/
theorem Q_target (d : ℝ) : Q k (target k d) = target k d := by
  have hc := centerC_target (k := k) d
  unfold Q Qop
  rw [LinearMap.comp_apply, hc]
  refine WL2.ext fun p => ?_
  rw [show p = (p.1, p.2) from rfl, projTab_slice]
  ext i
  have h1 := projU_comp_linear (inputs k) (classSpace k)
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (ZMod k) →L[ℝ] ℝ).toLinearMap)
    (slice (inputs k) (contexts k) (target k d) p.2)
  have h2 := projU_of_mem (inputs k) (classSpace k) (mem_of_shift d i p.2)
  have h3 := congrFun (h1.symm.trans h2) p.1
  exact h3

theorem centerC_symm {X C V : Type*} [Fintype X] [Fintype C] (μ : FinWeight X) (ν : FinWeight C)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S T : WL2 (μ.prod ν) V) :
    ⟪centerC μ ν S, T⟫_ℝ = ⟪S, centerC μ ν T⟫_ℝ := by
  have key : ∀ S T : WL2 (μ.prod ν) V, ⟪centerC μ ν S, T⟫_ℝ = ⟪S, T⟫_ℝ -
      ∑ x, μ.mass x * ⟪∑ c, ν.mass c • S (x, c), ∑ c, ν.mass c • T (x, c)⟫_ℝ := by
    intro S T
    rw [WL2.inner_def, WL2.inner_def, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [centerC_apply, inner_sub_left, FinWeight.prod_mass, real_inner_smul_right]
    ring
  rw [key S T, real_inner_comm (centerC μ ν T) S, key T S, real_inner_comm T S]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [real_inner_comm]

theorem projTab_symm {X C V : Type*} [Fintype X] [Fintype C] (μ : FinWeight X) (ν : FinWeight C)
    (U : Submodule ℝ (WL2 μ ℝ)) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S T : WL2 (μ.prod ν) V) : ⟪projTab μ ν U S, T⟫_ℝ = ⟪S, projTab μ ν U T⟫_ℝ := by
  have key : ∀ S T : WL2 (μ.prod ν) V, ⟪S, T⟫_ℝ =
      ∑ c, ν.mass c * ⟪slice μ ν S c, slice μ ν T c⟫_ℝ := by
    intro S T
    rw [WL2.inner_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [WL2.inner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FinWeight.prod_mass]
    show μ.mass x * ν.mass c * ⟪S (x, c), T (x, c)⟫_ℝ = ν.mass c * (μ.mass x * ⟪S (x, c), T (x, c)⟫_ℝ)
    ring
  have hs : ∀ (S : WL2 (μ.prod ν) V) c, slice μ ν (projTab μ ν U S) c = projU μ U (slice μ ν S c) :=
    fun S c => WL2.ext fun x => projTab_slice μ ν U S x c
  rw [key, key]
  exact Finset.sum_congr rfl fun c _ => by rw [hs, hs, inner_projU_comm]

/-- `⟪T_*, Q D⟫ = ⟪T_*, D⟫`. -/
theorem inner_target_Q (d : ℝ) (D : Table k) : ⟪target k d, Q k D⟫_ℝ = ⟪target k d, D⟫_ℝ := by
  have h := Q_target (k := k) d
  have h1 := centerC_target (k := k) d
  have h3 : projTab (inputs k) (contexts k) (classSpace k) (target k d) = target k d := by
    have h4 : Q k (target k d) = projTab (inputs k) (contexts k) (classSpace k)
        (centerC (inputs k) (contexts k) (target k d)) := rfl
    rw [h1] at h4
    rw [← h4, h]
  show ⟪target k d, projTab _ _ _ (centerC _ _ D)⟫_ℝ = _
  rw [← projTab_symm, h3, ← centerC_symm, h1]

/-- The risk of a centered table through `Φ` and the inner product with the target. -/
theorem risk_formula {d : ℝ} (hd : 0 < d) (Y : Table k) (hY : ∀ p, ∑ i, Y p i = 0) :
    risk k d Y = (∑ p, ((inputs k).prod (contexts k)).mass p *
        (∑ i, softmax (target k d p) i * Real.log (softmax (target k d p) i) + Real.log k)) -
      gammaCoef k d * ⟪target k d, Y⟫_ℝ +
      ∑ p, ((inputs k).prod (contexts k)).mass p * Phi k (Y p) := by
  rw [WL2.inner_def, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ∑ i, softmax (target k d p) i * Y p i = gammaCoef k d * ⟪target k d p, Y p⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    simp only [softmax_target hd, add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hY, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h2 : Real.log (∑ i, Real.exp (Y p i)) = Real.log k + Phi k (Y p) := by
    unfold Phi
    rw [Real.log_mul (inv_ne_zero k_pos.ne') (natcanc_Z_pos (Y p)).ne', Real.log_inv]
    ring
  rw [natcanc_kl_form _ _ (natcanc_sum_softmax _), h1, h2]
  ring

theorem gammaCoef_pos {d : ℝ} (hd : 0 < d) : 0 < gammaCoef k d := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hE : 1 < Real.exp d := Real.one_lt_exp_iff.2 hd
  exact div_pos (by linarith) (mul_pos hd (by linarith))

theorem totalVariation_triangle {A : Type*} [Fintype A] (p q r : A → ℝ) :
    totalVariation p q ≤ totalVariation r p + totalVariation r q := by
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) zero_le_two
  rw [abs_sub_comm (r a) (p a)]
  exact abs_sub_le _ _ _

/-- The root-mean-square distance from the target law is at most `(R/2)^{1/2}`. -/
theorem norm_tv_le (d : ℝ) (Y : Table k) :
    ‖(WL2.mk _ fun p => totalVariation (softmax (target k d p)) (softmax (Y p)) :
      WL2 ((inputs k).prod (contexts k)) ℝ)‖ ≤ Real.sqrt (risk k d Y / 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [WL2.norm_sq_eq]
  unfold risk
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := finite_pinsker (softmax (target k d p)) (softmax (Y p))
    (fun i => (natcanc_softmax_pos _ i).le) (natcanc_softmax_pos _) (natcanc_sum_softmax _)
    (natcanc_sum_softmax _)
  rw [WL2.mk_apply, Real.norm_eq_abs, sq_abs, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (FinWeight.pos _ p).le

theorem risk_nonneg (d : ℝ) (Y : Table k) : 0 ≤ risk k d Y := by
  refine Finset.sum_nonneg fun p _ => mul_nonneg (FinWeight.pos _ p).le ?_
  have h := finite_pinsker (softmax (target k d p)) (softmax (Y p))
    (fun i => (natcanc_softmax_pos _ i).le) (natcanc_softmax_pos _) (natcanc_sum_softmax _)
    (natcanc_sum_softmax _)
  exact (mul_nonneg zero_le_two (sq_nonneg _)).trans h

/-- `d_TV ≤ (R/2)^{1/2} + (R⁻/2)^{1/2}`. -/
theorem rmsTV_le (d : ℝ) (Y Ym : Table k) :
    rmsTV k Y Ym ≤ Real.sqrt (risk k d Y / 2) + Real.sqrt (risk k d Ym / 2) := by
  obtain ⟨f, hf⟩ : ∃ f : Table k → WL2 ((inputs k).prod (contexts k)) ℝ, f = fun Y =>
    WL2.mk _ fun p => totalVariation (softmax (target k d p)) (softmax (Y p)) := ⟨_, rfl⟩
  have h1 : rmsTV k Y Ym =
      ‖(WL2.mk _ fun p => totalVariation (softmax (Y p)) (softmax (Ym p)) :
        WL2 ((inputs k).prod (contexts k)) ℝ)‖ := by
    unfold rmsTV
    rw [← Real.sqrt_sq (norm_nonneg _), WL2.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [WL2.mk_apply, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(WL2.mk _ fun p => totalVariation (softmax (Y p)) (softmax (Ym p)) :
      WL2 ((inputs k).prod (contexts k)) ℝ)‖ ≤ ‖f Y + f Ym‖ := by
    refine WL2.norm_le_of_le _ _ fun p => ?_
    rw [WL2.mk_apply, Real.norm_eq_abs, abs_of_nonneg (totalVariation_nonneg _ _), hf]
    exact totalVariation_triangle _ _ _
  rw [h1]
  refine h2.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [hf]
    exact norm_tv_le d Y
  · rw [hf]
    exact norm_tv_le d Ym

end Cyclic

end
end LTIntRelease.LTInt.Ch5
