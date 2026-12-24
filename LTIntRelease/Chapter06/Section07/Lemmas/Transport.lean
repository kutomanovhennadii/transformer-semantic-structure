/- Auxiliary lemmas for Section 6.7 of the paper: laws of a function of the prefix, couplings, the projections
`Q` and `Q_H` of a table that is a function of the residual. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section07.Definitions
import LTIntRelease.Chapter06.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch6
open Finset
open LTIntRelease.LTInt.P05 (FiniteCoupling)
noncomputable section
universe u v w

/-! ### Laws -/

section Laws
variable {X : Type u} [Fintype X] {𝒵 : Type w}

theorem mem_lawSupport (R : X → 𝒵) (x : X) : R x ∈ lawSupport R := by
  classical
  exact Finset.mem_image.2 ⟨x, mem_univ _, rfl⟩

theorem of_lawSupport {R : X → 𝒵} (d : lawSupport R) : ∃ x, R x = d := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 d.2
  exact ⟨x, hx⟩

theorem law_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (R : X → 𝒵) (d : lawSupport R) : 0 ≤ law p R d := by
  unfold law
  exact sum_nonneg fun x _ => hp x

section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open Classical in
/-- The mass of one point as a mean of an indicator. -/
theorem law_indicator (p : X → ℝ) (R : X → 𝒵) (d : lawSupport R) (e : E) :
    ∑ x, p x • (if R x = d then e else 0) = law p R d • e := by
  unfold law
  rw [sum_smul, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : R x = d
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, smul_zero]

/-- The mean of a function of `R` through its law. -/
theorem law_integral (p : X → ℝ) (R : X → 𝒵) (g : 𝒵 → E) :
    ∑ d : lawSupport R, law p R d • g d = ∑ x, p x • g (R x) := by
  classical
  have h1 : ∀ d : lawSupport R, law p R d • g d =
      ∑ x, if (⟨R x, mem_lawSupport R x⟩ : lawSupport R) = d then p x • g (R x) else 0 := by
    intro d
    rw [← law_indicator]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : R x = d
    · rw [if_pos h, if_pos (Subtype.ext h), h]
    · rw [if_neg h, if_neg fun h' => h (congrArg Subtype.val h'), smul_zero]
  rw [sum_congr rfl fun d _ => h1 d, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_ite_eq, mem_univ, if_true]

end Module

theorem law_sum (p : X → ℝ) (R : X → 𝒵) : ∑ d, law p R d = ∑ x, p x := by
  have h := law_integral p R fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  exact h

theorem law_real (p : X → ℝ) (R : X → 𝒵) (g : 𝒵 → ℝ) :
    ∑ d : lawSupport R, law p R d * g d = ∑ x, p x * g (R x) := law_integral p R g

end Laws

/-! ### The best coupling -/

/-- The minimum of a linear cost over the couplings of two finite laws is attained. -/
theorem exists_optimal {I J : Type*} [Fintype I] [Fintype J] {P : I → ℝ} {P' : J → ℝ}
    (γ₀ : FiniteCoupling P P') (k : I → J → ℝ) : ∃ γ : FiniteCoupling P P', ∀ γ' : FiniteCoupling P P',
      ∑ i, ∑ j, γ.mass i j * k i j ≤ ∑ i, ∑ j, γ'.mass i j * k i j := by
  obtain ⟨K, hK⟩ : ∃ K : Set (I → J → ℝ), K = {m | (∀ i j, 0 ≤ m i j) ∧ (∀ i, ∑ j, m i j = P i) ∧
      ∀ j, ∑ i, m i j = P' j} := ⟨_, rfl⟩
  have hev : ∀ i j, Continuous fun m : I → J → ℝ => m i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hclosed : IsClosed K := by
    have h1 : K = (⋂ i, ⋂ j, {m : I → J → ℝ | 0 ≤ m i j}) ∩
        ((⋂ i, {m : I → J → ℝ | ∑ j, m i j = P i}) ∩ ⋂ j, {m : I → J → ℝ | ∑ i, m i j = P' j}) := by
      rw [hK]
      ext m
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [h1]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (hev i j)).inter
      ((isClosed_iInter fun i =>
        isClosed_eq (continuous_finset_sum _ fun j _ => hev i j) continuous_const).inter
          (isClosed_iInter fun j =>
            isClosed_eq (continuous_finset_sum _ fun i _ => hev i j) continuous_const))
  have hbox : IsCompact (Set.pi Set.univ fun i => Set.pi Set.univ fun _ : J => Set.Icc (0 : ℝ) (P i)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_Icc
  have hcomp : IsCompact K := by
    refine hbox.of_isClosed_subset hclosed fun m hm => ?_
    rw [hK] at hm
    refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ⟨hm.1 i j, ?_⟩
    rw [← hm.2.1 i]
    exact single_le_sum (fun j _ => hm.1 i j) (mem_univ j)
  have hmem : ∀ γ : FiniteCoupling P P', γ.mass ∈ K := fun γ => by
    rw [hK]
    exact ⟨γ.nonneg, γ.left, γ.right⟩
  have hcont : Continuous fun m : I → J → ℝ => ∑ i, ∑ j, m i j * k i j :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (hev i j).mul continuous_const
  obtain ⟨m, hm, hmin⟩ := hcomp.exists_isMinOn ⟨_, hmem γ₀⟩ hcont.continuousOn
  rw [hK] at hm
  exact ⟨⟨m, hm.1, hm.2.1, hm.2.2⟩, fun γ' => hmin (hmem γ')⟩

section Cost
variable {X : Type u} [Fintype X] {𝒵 : Type w} [NormedAddCommGroup 𝒵] {R : X → 𝒵}
  {P P' : lawSupport R → ℝ}

theorem cost_sum_nonneg (p : ℕ) (γ : FiniteCoupling P P') :
    0 ≤ ∑ i, ∑ j, γ.mass i j * ‖(i : 𝒵) - j‖ ^ p :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (γ.nonneg i j) (pow_nonneg (norm_nonneg _) _)

theorem transportCost_nonneg (p : ℕ) (γ : FiniteCoupling P P') : 0 ≤ transportCost p γ :=
  Real.rpow_nonneg (cost_sum_nonneg p γ) _

/-- The minimum in the definition of `W_p` is attained. -/
theorem wasserstein_attained (p : ℕ) (γ₀ : FiniteCoupling P P') :
    ∃ γ : FiniteCoupling P P', wasserstein p P P' = transportCost p γ := by
  obtain ⟨γ, h⟩ := exists_optimal γ₀ fun i j => ‖(i : 𝒵) - j‖ ^ p
  refine ⟨γ, le_antisymm (csInf_le ⟨0, ?_⟩ ⟨γ, rfl⟩) (le_csInf ⟨_, γ, rfl⟩ ?_)⟩
  · rintro _ ⟨γ', rfl⟩
    exact transportCost_nonneg p γ'
  · rintro _ ⟨γ', rfl⟩
    show transportCost p γ ≤ transportCost p γ'
    unfold transportCost
    exact Real.rpow_le_rpow (cost_sum_nonneg p γ) (h γ') (by positivity)

theorem transportCost_one (γ : FiniteCoupling P P') :
    transportCost 1 γ = ∑ i, ∑ j, γ.mass i j * ‖(i : 𝒵) - j‖ := by
  unfold transportCost
  simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one]

theorem transportCost_two_sq (γ : FiniteCoupling P P') :
    transportCost 2 γ ^ 2 = ∑ i, ∑ j, γ.mass i j * ‖(i : 𝒵) - j‖ ^ 2 := by
  unfold transportCost
  rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt (cost_sum_nonneg 2 γ)]

end Cost

/-- A bound by every element of a set passes to its infimum. -/
theorem le_sInf_mul {T : Set ℝ} (hT : T.Nonempty) {a W : ℝ} (hW : 0 ≤ W) (h : ∀ B ∈ T, a ≤ B * W) :
    a ≤ sInf T * W := by
  rcases hW.eq_or_lt with h0 | h0
  · obtain ⟨B, hB⟩ := hT
    have h1 := h B hB
    rw [← h0, mul_zero] at h1 ⊢
    exact h1
  · rw [← div_le_iff₀ h0]
    exact le_csInf hT fun B hB => (div_le_iff₀ h0).2 (h B hB)

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

/-! ### Conditional laws -/

theorem classWeight_eq (s : S₀) : D.classWeight s = D.aC s := rfl

theorem classWeight_nonneg (s : S₀) (x : X) : 0 ≤ D.classWeight s x := by
  unfold classWeight
  split_ifs
  · exact mul_nonneg (inv_nonneg.2 (D.mass_pos s).le) (D.μ_pos x).le
  · exact le_rfl

theorem classWeight_sum (s : S₀) : ∑ x, D.classWeight s x = 1 := by
  have h := D.classMean_const (1 : ℝ) s
  rw [D.classMean_eq] at h
  simp only [smul_eq_mul, mul_one] at h
  exact h

section Couplings
variable {𝒵 : Type w} [NormedAddCommGroup 𝒵] (R : X → 𝒵)

theorem class_coupling (s : S₀) : Nonempty (FiniteCoupling (D.classLaw R s) (law D.μ R)) :=
  ⟨P05.productCoupling _ _ (law_nonneg (D.classWeight_nonneg s) R) (law_nonneg (fun x => (D.μ_pos x).le) R)
    ((law_sum _ R).trans (D.classWeight_sum s)) ((law_sum _ R).trans D.μ_sum)⟩

theorem exists_class_optimal (p : ℕ) (s : S₀) : ∃ γ : FiniteCoupling (D.classLaw R s) (law D.μ R),
    wasserstein p (D.classLaw R s) (law D.μ R) = transportCost p γ := by
  obtain ⟨γ₀⟩ := D.class_coupling R s
  exact wasserstein_attained p γ₀

theorem lawDifference_nonneg (p : ℕ) : 0 ≤ D.lawDifference p R := Real.sqrt_nonneg _

theorem lawDifference_sq (p : ℕ) : D.lawDifference p R ^ 2 =
    ∑ s, D.mass s * wasserstein p (D.classLaw R s) (law D.μ R) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun s _ => mul_nonneg (D.mass_pos s).le (sq_nonneg _))

variable {R} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The means of a Lipschitz function over the class and over all prefixes. -/
theorem class_mean_transport {g : 𝒵 → E} {L : ℝ}
    (hg : ∀ x y, ‖g (R x) - g (R y)‖ ≤ L * ‖R x - R y‖) (s : S₀) :
    ‖D.classMean (fun x => g (R x)) s - D.mean fun x => g (R x)‖ ≤
      L * wasserstein 1 (D.classLaw R s) (law D.μ R) := by
  obtain ⟨γ, hγ⟩ := D.exists_class_optimal R 1 s
  have h1 := P05.coupling_response_bound γ (fun d => (d : 𝒵)) (fun d => (d : 𝒵)) (fun d => g d)
    (fun d => g d) L fun i j => by
      obtain ⟨x, hx⟩ := of_lawSupport i
      obtain ⟨y, hy⟩ := of_lawSupport j
      rw [dist_eq_norm]
      show ‖g i - g j‖ ≤ L * ‖(i : 𝒵) - j‖
      rw [← hx, ← hy]
      exact hg x y
  have h2 : P05.couplingCost γ (fun d => (d : 𝒵)) (fun d => (d : 𝒵)) = transportCost 1 γ := by
    rw [transportCost_one]
    unfold P05.couplingCost
    simp only [dist_eq_norm]
  have h3 : P05.weightedMean (D.classLaw R s) (fun d => g d) = D.classMean (fun x => g (R x)) s := by
    rw [D.classMean_eq]
    exact law_integral _ R g
  have h4 : P05.weightedMean (law D.μ R) (fun d : lawSupport R => g d) = D.mean fun x => g (R x) :=
    law_integral _ R g
  rwa [h2, h3, h4, ← hγ] at h1

/-- `‖Q g_c(R)‖ ≤ ‖Lip(g_c)‖_ν · W̄₁`. -/
theorem tnorm_Q_transport {g : C → 𝒵 → E} {L : C → ℝ} (hL : ∀ c, 0 ≤ L c)
    (hg : ∀ c x y, ‖g c (R x) - g c (R y)‖ ≤ L c * ‖R x - R y‖) :
    D.tnorm (D.Q fun x c => g c (R x)) ≤ D.cnorm L * D.lawDifference 1 R := by
  refine price_le_of_sq_le (mul_nonneg (D.cnorm_nonneg _) (D.lawDifference_nonneg R 1)) ?_
  have h1 : (D.Q fun x c => g c (R x)) = fun x => (fun s => D.PC fun c =>
      D.classMean (fun y => g c (R y)) s - D.mean fun y => g c (R y)) (D.S x) := by
    funext x c
    exact D.Q_row _ x c
  rw [h1, D.tnorm_sq_class (fun s => D.PC fun c =>
      D.classMean (fun y => g c (R y)) s - D.mean fun y => g c (R y)), mul_pow, D.lawDifference_sq, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h2 : D.cnorm (D.PC fun c => D.classMean (fun y => g c (R y)) s - D.mean fun y => g c (R y)) ^ 2 ≤
      D.cnorm L ^ 2 * wasserstein 1 (D.classLaw R s) (law D.μ R) ^ 2 := by
    rw [cnorm_sq, cnorm_sq, sum_mul]
    refine (joint_gap_center_le D.ν D.ν_sum _).trans (sum_le_sum fun c _ => ?_)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (D.class_mean_transport (hg c) s) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (D.ν_pos c).le
    rw [Real.norm_eq_abs, sq_abs]
    rw [mul_pow] at h4
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (D.mass_pos s).le
  linarith

/-- For independent laws the class means coincide with the mean. -/
theorem classMean_of_independent (hR : D.IndependentOfClass R) (g : 𝒵 → E) (s : S₀) :
    D.classMean (fun x => g (R x)) s = D.mean fun x => g (R x) := by
  rw [D.classMean_eq, ← D.classWeight_eq, ← law_integral (D.classWeight s) R g]
  show ∑ d, D.classLaw R s d • g d = _
  rw [hR s]
  exact law_integral _ R g

end Couplings

/-! ### The projections as operations in the prefix and in the context -/

section Linear
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem Q_PC (T : X → C → M) (x : X) (c : C) : D.Q T x c = D.PC (fun c => D.PU (fun y => T y c) x) c :=
  D.Q_row T x c

theorem PC_smul (a : ℝ) (h : C → M) (c : C) : D.PC (fun c => a • h c) c = a • D.PC h c := by
  simp only [PC_eq, smul_sum]
  exact sum_congr rfl fun c' _ => smul_comm _ _ _

theorem PC_zero (c : C) : D.PC (fun _ => (0 : M)) c = 0 := by
  simp only [PC_eq, smul_zero, sum_const_zero]

theorem PC_const (e : M) (c : C) : D.PC (fun _ => e) c = 0 := by
  rw [PC, ← sum_smul, D.ν_sum, one_smul, sub_self]

/-- A centered function of the context is kept by `P_C⁰`. -/
theorem PC_test {t : C → ℝ} (ht : ∑ c, D.ν c * t c = 0) (e : M) (c : C) :
    D.PC (fun c => t c • e) c = t c • e := by
  unfold PC
  simp only [smul_smul]
  rw [← sum_smul, ht, zero_smul, sub_zero]

theorem PU_map {M' : Type*} [AddCommGroup M'] [Module ℝ M'] (L : M →ₗ[ℝ] M') (g : X → M) (x : X) :
    D.PU (fun y => L (g y)) x = L (D.PU g x) := by
  simp only [PU_eq, map_sum, map_smul]

theorem PU_const (e : M) (x : X) : D.PU (fun _ => e) x = 0 := by
  rw [PU, classMean_const, mean_const, sub_self]

theorem PU_add (g g' : X → M) (x : X) : D.PU (fun y => g y + g' y) x = D.PU g x + D.PU g' x := by
  simp only [PU_eq, smul_add, sum_add_distrib]

theorem PU_of_class_zero {g : X → M} (h : ∀ s, D.classMean g s = 0) (x : X) : D.PU g x = 0 := by
  rw [PU, h, mean_eq_classes, sum_eq_zero fun s _ => by rw [h s, smul_zero], sub_zero]

/-- The residual of the recipient has zero class means. -/
theorem classMean_residual (Z : X → M) (s : S₀) : D.classMean (D.residual Z) s = 0 := by
  have h1 : D.residual Z = fun x => Z x - D.classMean Z (D.S x) := by
    funext x
    show Z x - D.mean Z - (D.classMean Z (D.S x) - D.mean Z) = _
    abel
  rw [h1, D.classMean_sub, D.classMean_class (D.classMean Z), sub_self]

theorem mean_residual (Z : X → M) : D.mean (D.residual Z) = 0 := by
  rw [mean_eq_classes]
  exact sum_eq_zero fun s _ => by rw [classMean_residual, smul_zero]

theorem substituted_none (Z : X → M) (x : X) : D.substituted Z none x = D.mean Z + D.residual Z x := by
  show D.mean Z + 0 + D.residual Z x = _
  rw [add_zero]

section Space
variable {r : ℕ} (H : SemanticSpace D.μ D.S r)

/-- The projection onto `H` as a sum with a kernel. -/
theorem proj_kernel (g : X → M) (x : X) :
    H.proj g x = ∑ y, (∑ j, H.h j x * (D.μ y * H.h j y)) • g y := by
  unfold SemanticSpace.proj
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => (sum_smul).symm

theorem proj_map {M' : Type*} [AddCommGroup M'] [Module ℝ M'] (L : M →ₗ[ℝ] M') (g : X → M) (x : X) :
    H.proj (fun y => L (g y)) x = L (H.proj g x) := by
  simp only [proj_kernel, map_sum, map_smul]

theorem proj_apply (T : X → C → M) (x : X) (c : C) : H.proj T x c = H.proj (fun y => T y c) x := by
  simp only [proj_kernel, Finset.sum_apply, Pi.smul_apply]

theorem proj_const (e : M) (x : X) : H.proj (fun _ => e) x = 0 := by
  unfold SemanticSpace.proj
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_smul, H.centered j, zero_smul, smul_zero]

/-- `Q_H Z = P_C⁰ P_H Z`. -/
theorem HQ_PC (T : X → C → M) (x : X) (c : C) :
    H.Q D.ν T x c = D.PC (fun c => H.proj (fun y => T y c) x) c := by
  unfold SemanticSpace.Q PC
  simp only [proj_apply]

theorem proj_zero_of_coef {g : X → M} (h : ∀ j, ∑ y, (D.μ y * H.h j y) • g y = 0) (x : X) :
    H.proj g x = 0 := by
  unfold SemanticSpace.proj
  exact sum_eq_zero fun j _ => by rw [h j, smul_zero]

/-- The coefficients along `H` see only the class means. -/
theorem coef_PU (g : X → M) (j : Fin r) :
    ∑ y, (D.μ y * H.h j y) • D.PU g y = ∑ y, (D.μ y * H.h j y) • g y := by
  have h1 : ∀ g' : X → M, ∑ y, (D.μ y * H.h j y) • g' y = D.mean fun y => H.h j y • g' y := fun g' =>
    sum_congr rfl fun y _ => (smul_smul _ _ _).symm
  have h2 : ∀ (g' : X → M) (x₀ : X), D.classMean (fun y => H.h j y • g' y) (D.S x₀) =
      H.h j x₀ • D.classMean g' (D.S x₀) := by
    intro g' x₀
    rw [D.classMean_congr (g' := fun y => H.h j x₀ • g' y) fun y hy => by rw [H.semantic j y x₀ hy]]
    simp only [classMean_eq, smul_sum]
    exact sum_congr rfl fun y _ => smul_comm _ _ _
  have h3 : ∑ y, (D.μ y * H.h j y) • D.PU g y =
      ∑ y, (D.μ y * H.h j y) • D.classMean g (D.S y) - ∑ y, (D.μ y * H.h j y) • D.mean g := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => smul_sub _ _ _
  rw [h3, ← sum_smul, H.centered j, zero_smul, sub_zero, h1, h1, mean_eq_classes, mean_eq_classes]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨x₀, rfl⟩ := D.onto s
  rw [h2, h2, D.classMean_class (D.classMean g)]

theorem proj_PU (g : X → M) (x : X) : H.proj (D.PU g) x = H.proj g x := by
  unfold SemanticSpace.proj
  exact sum_congr rfl fun j _ => by rw [coef_PU]

/-- `Q_H = P_H Q`. -/
theorem HQ_Q (T : X → C → M) : H.Q D.ν T = H.proj (D.Q T) := by
  funext x c
  rw [proj_apply]
  have h1 : (fun y => D.Q T y c) = D.PU fun y => D.PC (T y) c := rfl
  rw [h1, proj_PU, HQ_PC]
  simp only [proj_kernel, PC_eq]
  exact (weighted_sums_comm _ _ _).symm

/-- `P_H R_H = 0`. -/
theorem residualOutside_coef {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵] (Z : X → 𝒵)
    (j : Fin r) : ∑ y, (D.μ y * H.h j y) • D.residualOutside H Z y = 0 := by
  have h1 : ∑ y, (D.μ y * H.h j y) • D.residualOutside H Z y =
      ∑ y, (D.μ y * H.h j y) • (Z y - D.mean Z) -
        ∑ y, (D.μ y * H.h j y) • H.proj (fun y => Z y - D.mean Z) y := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => smul_sub _ _ _
  rw [h1, joint_gap_coef_proj H, sub_self]

/-- `Q_H` annihilates an affine function of the residual outside `H` with coefficients depending on the
context, and a function of the residual that does not depend on the context. -/
theorem HQ_affine {𝒵 : Type w} [AddCommGroup 𝒵] [Module ℝ 𝒵] {R : X → 𝒵}
    (hR : ∀ j, ∑ y, (D.μ y * H.h j y) • R y = 0) (a : C → M) (T : C → 𝒵 →ₗ[ℝ] M) (b : X → M) :
    H.Q D.ν (fun x c => a c + T c (R x) + b x) = 0 := by
  have h1 : (fun x c => a c + T c (R x) + b x) =
      (fun (_ : X) c => a c) + (fun x c => T c (R x)) + fun x (_ : C) => b x := rfl
  have hadd : ∀ (U V : X → C → M) x c, H.Q D.ν (U + V) x c = H.Q D.ν U x c + H.Q D.ν V x c := by
    intro U V x c
    simp only [HQ_PC, proj_kernel, PC_eq, Pi.add_apply, smul_add, sum_add_distrib]
  funext x c
  rw [h1, hadd, hadd, HQ_PC, HQ_PC, HQ_PC]
  have h2 : (fun c => H.proj (fun _ : X => a c) x) = fun _ => 0 := funext fun c => D.proj_const H _ x
  have h3 : (fun c => H.proj (fun y => T c (R y)) x) = fun _ => 0 := funext fun c => by
    rw [D.proj_map H (T c) R, D.proj_zero_of_coef H hR, map_zero]
  rw [h2, h3, D.PC_zero, D.PC_const (H.proj b x) c]
  simp

theorem HQ_add (U V : X → C → M) (x : X) (c : C) :
    H.Q D.ν (fun x c => U x c + V x c) x c = H.Q D.ν U x c + H.Q D.ν V x c := by
  simp only [HQ_PC, proj_kernel, PC_eq, smul_add, sum_add_distrib]

/-- The test by a centered function of the context. -/
theorem HQ_test {t : C → ℝ} (ht : ∑ c, D.ν c * t c = 0) (g : X → M) (x : X) (c : C) :
    H.Q D.ν (fun x c => t c • g x) x c = t c • H.proj g x := by
  rw [HQ_PC]
  have h1 : (fun c => H.proj (fun y => t c • g y) x) = fun c => t c • H.proj g x := funext fun c =>
    D.proj_map H (LinearMap.lsmul ℝ M (t c)) g x
  rw [h1, D.PC_test ht]

end Space

theorem Q_test {t : C → ℝ} (ht : ∑ c, D.ν c * t c = 0) (g : X → M) (x : X) (c : C) :
    D.Q (fun x c => t c • g x) x c = t c • D.PU g x := by
  rw [Q_PC]
  have h1 : (fun c => D.PU (fun y => t c • g y) x) = fun c => t c • D.PU g x := funext fun c =>
    D.PU_map (LinearMap.lsmul ℝ M (t c)) g x
  rw [h1, D.PC_test ht]

/-- `Q` annihilates an affine function of a table with zero class means and a function of the prefix. -/
theorem Q_affine {𝒵 : Type w} [AddCommGroup 𝒵] [Module ℝ 𝒵] {R : X → 𝒵} (hR : ∀ s, D.classMean R s = 0)
    (a : C → M) (T : C → 𝒵 →ₗ[ℝ] M) (b : X → M) :
    D.Q (fun x c => a c + T c (R x) + b x) = 0 := by
  funext x c
  rw [Q_PC]
  have h1 : (fun c => D.PU (fun y => a c + T c (R y) + b y) x) = fun _ => D.PU b x := funext fun c => by
    rw [D.PU_add (fun y => a c + T c (R y)) b, D.PU_add (fun _ => a c) fun y => T c (R y), D.PU_const,
      D.PU_map (T c) R, D.PU_of_class_zero hR, map_zero, zero_add, zero_add]
  rw [h1, D.PC_const]
  rfl

theorem Q_add (U V : X → C → M) : D.Q (fun x c => U x c + V x c) = D.Q U + D.Q V := D.project_add .Q U V

end Linear

/-! ### A test function of the context -/

/-- With two contexts of positive mass there is a centered function of the context of norm one. -/
theorem exists_test (hC : Nontrivial C) :
    ∃ t : C → ℝ, ∑ c, D.ν c * t c = 0 ∧ ∑ c, D.ν c * t c ^ 2 = 1 ∧ ∃ c, t c ≠ 0 := by
  classical
  obtain ⟨c₀, c₁, hne⟩ := hC
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : C → ℝ, t₀ = fun c => (if c = c₀ then 1 else 0) - D.ν c₀ := ⟨_, rfl⟩
  have h0 : ∑ c, D.ν c * t₀ c = 0 := by
    rw [ht₀]
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← sum_mul, D.ν_sum, one_mul, sub_self]
  have h1 : t₀ c₁ ≠ 0 := by
    rw [ht₀]
    show (if c₁ = c₀ then (1 : ℝ) else 0) - D.ν c₀ ≠ 0
    rw [if_neg hne.symm, zero_sub]
    exact neg_ne_zero.2 (D.ν_pos c₀).ne'
  have h2 : 0 < ∑ c, D.ν c * t₀ c ^ 2 :=
    lt_of_lt_of_le (mul_pos (D.ν_pos c₁) (by positivity))
      (single_le_sum (f := fun c => D.ν c * t₀ c ^ 2)
        (fun c _ => mul_nonneg (D.ν_pos c).le (sq_nonneg _)) (mem_univ c₁))
  obtain ⟨n, hn⟩ : ∃ n, n = Real.sqrt (∑ c, D.ν c * t₀ c ^ 2) := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ Real.sqrt_pos.2 h2
  have hn2 : n ^ 2 = ∑ c, D.ν c * t₀ c ^ 2 := by rw [hn, Real.sq_sqrt h2.le]
  refine ⟨fun c => n⁻¹ * t₀ c, ?_, ?_, c₁, mul_ne_zero (inv_ne_zero hn0.ne') h1⟩
  · have h3 : ∀ c, D.ν c * (n⁻¹ * t₀ c) = n⁻¹ * (D.ν c * t₀ c) := fun c => by ring
    rw [sum_congr rfl fun c _ => h3 c, ← mul_sum, h0, mul_zero]
  · have h3 : ∀ c, D.ν c * (n⁻¹ * t₀ c) ^ 2 = (n ^ 2)⁻¹ * (D.ν c * t₀ c ^ 2) := fun c => by
      rw [mul_pow, inv_pow]
      ring
    rw [sum_congr rfl fun c _ => h3 c, ← mul_sum, ← hn2, inv_mul_cancel₀ (by positivity)]

/-! ### The bound by the nonaffinity -/

section Bounds
variable {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tnorm_HQ_le {r : ℕ} (H : SemanticSpace D.μ D.S r) (T : X → C → E) :
    D.tnorm (H.Q D.ν T) ≤ D.tnorm (D.Q T) := by
  rw [HQ_Q]
  exact joint_gap_proj_le_self H (fun x => (D.μ_pos x).le) D.ν (fun c => (D.ν_pos c).le) (D.Q T)

theorem tnorm_HQ_sq {r : ℕ} (H : SemanticSpace D.μ D.S r) (T : X → C → E) :
    D.tnorm (H.Q D.ν T) ^ 2 =
      ∑ j, D.cnorm (D.PC fun c => ∑ y, (D.μ y * H.h j y) • T y c) ^ 2 := by
  have h1 : ∀ x c, H.Q D.ν T x c = ∑ j, H.h j x • D.PC (fun c => ∑ y, (D.μ y * H.h j y) • T y c) c := by
    intro x c
    rw [HQ_PC]
    unfold SemanticSpace.proj
    simp only [PC_eq]
    exact (weighted_sums_comm _ _ _).symm
  rw [tnorm_sq, sum_comm]
  simp only [cnorm_sq]
  rw [sum_comm (f := fun j c => D.ν c * ‖D.PC (fun c => ∑ y, (D.μ y * H.h j y) • T y c) c‖ ^ 2)]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum, ← joint_gap_orth_sum H, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [h1]
  ring

theorem budgets_bddBelow (Ω : Set 𝒵) (G : C → 𝒵 → E) : BddBelow (D.affineBudgets Ω G) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨-, -, -, L, -, rfl⟩
  exact D.cnorm_nonneg L

/-- The deviation of the continuation at the shifted point as a function of the residual. -/
theorem split_affine (G : C → 𝒵 → E) (a : C → E) (T : C → 𝒵 →ₗ[ℝ] E) (b : 𝒵 → E) (z : 𝒵) (R : X → 𝒵) :
    (fun x c => G c (z + R x)) = fun x c => (a c + T c z + T c (R x) + b (z + R x)) +
      (G c (z + R x) - (a c + T c (z + R x)) - b (z + R x)) := by
  funext x c
  rw [map_add]
  abel

/-- The common core of Theorem 639 and of Corollary 645 for the whole space `U`. -/
theorem Q_le_nonaffinity {R : X → 𝒵} (hR : ∀ s, D.classMean R s = 0) {z : 𝒵} {Ω : Set 𝒵}
    (hΩ : ∀ x, z + R x ∈ Ω) {G : C → 𝒵 → E} (hG : (D.affineBudgets Ω G).Nonempty) :
    D.tnorm (D.Q fun x c => G c (z + R x)) ≤ D.nonaffinity Ω G * D.lawDifference 1 R := by
  refine le_sInf_mul hG (D.lawDifference_nonneg R 1) ?_
  rintro _ ⟨a, T, b, L, hL, rfl⟩
  rw [split_affine G a T b z R, Q_add, D.Q_affine hR (fun c => a c + T c z) T fun x => b (z + R x), zero_add]
  refine D.tnorm_Q_transport (g := fun c w => G c (z + w) - (a c + T c (z + w)) - b (z + w))
    (fun c => (hL c).1) fun c x y => ?_
  have h1 := (hL c).2 _ (hΩ x) _ (hΩ y)
  rwa [add_sub_add_left_eq_sub] at h1

/-- `Q_H` does not see the affine part `A_c` and the part `b`. -/
theorem HQ_remainder {r : ℕ} (H : SemanticSpace D.μ D.S r) {R : X → 𝒵}
    (hR : ∀ j, ∑ y, (D.μ y * H.h j y) • R y = 0) (z : 𝒵) (G : C → 𝒵 → E) (a : C → E)
    (T : C → 𝒵 →ₗ[ℝ] E) (b : 𝒵 → E) : H.Q D.ν (fun x c => G c (z + R x)) =
      H.Q D.ν fun x c => G c (z + R x) - (a c + T c (z + R x)) - b (z + R x) := by
  funext x c
  rw [split_affine G a T b z R, D.HQ_add H, D.HQ_affine H hR (fun c => a c + T c z) T fun x => b (z + R x)]
  exact zero_add _

/-- The same for a subspace `H` and the residual outside it. -/
theorem HQ_le_nonaffinity {r : ℕ} (H : SemanticSpace D.μ D.S r) {R : X → 𝒵}
    (hR : ∀ j, ∑ y, (D.μ y * H.h j y) • R y = 0) {z : 𝒵} {Ω : Set 𝒵} (hΩ : ∀ x, z + R x ∈ Ω)
    {G : C → 𝒵 → E} (hG : (D.affineBudgets Ω G).Nonempty) :
    D.tnorm (H.Q D.ν fun x c => G c (z + R x)) ≤ D.nonaffinity Ω G * D.lawDifference 1 R := by
  refine le_sInf_mul hG (D.lawDifference_nonneg R 1) ?_
  rintro _ ⟨a, T, b, L, hL, rfl⟩
  rw [D.HQ_remainder H hR z G a T b]
  refine (D.tnorm_HQ_le H _).trans ?_
  refine D.tnorm_Q_transport (g := fun c w => G c (z + w) - (a c + T c (z + w)) - b (z + w))
    (fun c => (hL c).1) fun c x y => ?_
  have h2 := (hL c).2 _ (hΩ x) _ (hΩ y)
  rwa [add_sub_add_left_eq_sub] at h2

end Bounds
end Contrasts
end
end LTIntRelease.LTInt.Ch6
