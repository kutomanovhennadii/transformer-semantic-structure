/- Auxiliary lemmas for Section 6.7 of the paper: the tests of the residual by indicators and by polynomial
maps, the transport of a signed law and the estimate by directions. They are not statements of the paper. The
duality of Kantorovich and Rubinstein for finite laws is taken from `Core/FiniteKR` and `Core/SignedKR`. -/
import LTIntRelease.Chapter06.Section07.Lemmas.Substitution

namespace LTIntRelease.LTInt.Ch6
open Finset
open LTIntRelease.LTInt.P05 (FiniteCoupling)
noncomputable section
universe u v w

/-! ### The transport cost of a signed law -/

section Duality
variable {X : Type u} [Fintype X] {𝒵 : Type w} [NormedAddCommGroup 𝒵] {R : X → 𝒵} {η : lawSupport R → ℝ}

theorem signed_bound (h0 : ∑ d, η d = 0) {φ : lawSupport R → ℝ}
    (hφ : ∀ i j : lawSupport R, |φ i - φ j| ≤ dist (i : 𝒵) (j : 𝒵)) : |∑ d, η d * φ d| ≤ signedCost η := by
  classical
  have h := P05.signedKR_response_bound η (fun d : lawSupport R => (d : 𝒵)) h0 φ 1 zero_le_one fun i j => by
    rw [one_mul]
    exact hφ i j
  rw [one_mul] at h
  exact h

theorem signed_attained [Nonempty X] (h0 : ∑ d, η d = 0) : ∃ φ : lawSupport R → ℝ,
    (∀ i j : lawSupport R, |φ i - φ j| ≤ dist (i : 𝒵) (j : 𝒵)) ∧ ∑ d, η d * φ d = signedCost η := by
  classical
  haveI : Nonempty (lawSupport R) := ⟨⟨R (Classical.arbitrary X), mem_lawSupport R _⟩⟩
  exact P05.signedKR_attained η (fun d : lawSupport R => (d : 𝒵)) h0

theorem signedCost_nonneg (h0 : ∑ d, η d = 0) : 0 ≤ signedCost η := by
  classical
  exact P05.signedKR_nonneg η _ h0

theorem signedCost_mul [Nonempty X] (h0 : ∑ d, η d = 0) (a : ℝ) :
    signedCost (fun d => a * η d) = |a| * signedCost η := by
  have h1 : ∑ d, a * η d = 0 := by rw [← mul_sum, h0, mul_zero]
  have h2 : ∀ φ : lawSupport R → ℝ, ∑ d, a * η d * φ d = a * ∑ d, η d * φ d := fun φ => by
    rw [mul_sum]
    exact sum_congr rfl fun d _ => mul_assoc _ _ _
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, hv⟩ := signed_attained h1
    rw [← hv, h2]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (signed_bound h0 hφ) (abs_nonneg a)
  · obtain ⟨φ, hφ, hv⟩ := signed_attained h0
    have h3 := signed_bound h1 hφ
    rw [h2, hv, abs_mul, abs_of_nonneg (signedCost_nonneg h0)] at h3
    exact h3

/-- `W₁(P, P')` is the transport cost of the signed law `P - P'`. -/
theorem wasserstein_one_eq [Nonempty X] {P P' : lawSupport R → ℝ} (hP : ∀ d, 0 ≤ P d) (hP' : ∀ d, 0 ≤ P' d)
    (γ₀ : FiniteCoupling P P') : wasserstein 1 P P' = signedCost fun d => P d - P' d := by
  classical
  haveI : Nonempty (lawSupport R) := ⟨⟨R (Classical.arbitrary X), mem_lawSupport R _⟩⟩
  have h0 : ∑ d, (P d - P' d) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    calc ∑ i, P i = ∑ i, ∑ j, γ₀.mass i j := sum_congr rfl fun i _ => (γ₀.left i).symm
      _ = ∑ j, ∑ i, γ₀.mass i j := sum_comm
      _ = ∑ j, P' j := sum_congr rfl fun j _ => γ₀.right j
  have h1 : wasserstein 1 P P' =
      P05.finiteW1 P P' (fun d : lawSupport R => (d : 𝒵)) fun d : lawSupport R => (d : 𝒵) := by
    unfold wasserstein P05.finiteW1
    refine congrArg (fun f : FiniteCoupling P P' → ℝ => sInf (Set.range f)) (funext fun γ => ?_)
    rw [transportCost_one]
    unfold P05.couplingCost
    simp only [dist_eq_norm]
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, hv⟩ := P05.finite_KR_attained P P' (fun d : lawSupport R => (d : 𝒵)) hP hP' γ₀
    rw [h1, ← hv]
    exact (le_abs_self _).trans (signed_bound h0 hφ)
  · obtain ⟨φ, hφ, hv⟩ := signed_attained h0
    rw [← hv, h1]
    have h2 := P05.finiteW1_response_bound P P' (fun d : lawSupport R => (d : 𝒵))
      (fun d : lawSupport R => (d : 𝒵)) φ φ γ₀ 1 zero_le_one fun i j => by
        rw [one_mul]
        exact hφ i j
    rw [one_mul] at h2
    refine le_trans (le_of_eq ?_) ((Real.le_norm_self _).trans h2)
    show _ = ∑ d, P d * φ d - ∑ d, P' d * φ d
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun d _ => sub_mul _ _ _

end Duality

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem signedLaw_sum (u : X → ℝ) (R : X → 𝒵) : ∑ d, D.signedLaw u R d = ∑ x, D.μ x * u x := law_sum _ R

theorem signedLaw_integral (u : X → ℝ) (R : X → 𝒵) (g : 𝒵 → E) :
    ∑ d : lawSupport R, D.signedLaw u R d • g d = ∑ x, (D.μ x * u x) • g (R x) := law_integral _ R g

/-! ### Vanishing of the projections -/

/-- For independent laws every response has a zero projection. -/
theorem Q_of_independent {R : X → 𝒵} (hR : D.IndependentOfClass R) (g : C → 𝒵 → E) :
    D.Q (fun x c => g c (R x)) = 0 := by
  funext x c
  rw [Q_row]
  have h1 : (fun c => D.classMean (fun y => g c (R y)) (D.S x) - D.mean fun y => g c (R y)) = fun _ => 0 :=
    funext fun c => by rw [D.classMean_of_independent hR (g c), sub_self]
  exact (congrArg (fun f => D.PC f c) h1).trans (D.PC_zero c)

theorem HQ_of_Q {r : ℕ} (H : SemanticSpace D.μ D.S r) {T : X → C → E} (h : D.Q T = 0) : H.Q D.ν T = 0 := by
  rw [HQ_Q, h]
  funext x
  exact D.proj_const H (0 : C → E) x

theorem HQ_of_signedLaw {r : ℕ} (H : SemanticSpace D.μ D.S r) {R : X → 𝒵}
    (h : ∀ j, D.signedLaw (H.h j) R = 0) (g : C → 𝒵 → E) : H.Q D.ν (fun x c => g c (R x)) = 0 := by
  funext x c
  rw [HQ_PC]
  have h1 : (fun c => H.proj (fun y => g c (R y)) x) = fun _ => 0 := funext fun c =>
    D.proj_zero_of_coef H (fun j => by
      rw [← D.signedLaw_integral (H.h j) R (g c), h j]
      exact sum_eq_zero fun d _ => zero_smul ℝ _) x
  exact (congrArg (fun f => D.PC f c) h1).trans (D.PC_zero c)

theorem signedLaw_span {r : ℕ} (H : SemanticSpace D.μ D.S r) {R : X → 𝒵}
    (h : ∀ j, D.signedLaw (H.h j) R = 0) {u : X → ℝ} (hu : u ∈ Submodule.span ℝ (Set.range H.h)) :
    D.signedLaw u R = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    exact h j
  | zero =>
    funext d
    unfold signedLaw law
    exact sum_eq_zero fun x _ => mul_zero _
  | add u u' _ _ hu hu' =>
    funext d
    have e : D.signedLaw (u + u') R d = D.signedLaw u R d + D.signedLaw u' R d := by
      unfold signedLaw law
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => mul_add _ _ _
    rw [e, hu, hu']
    exact add_zero _
  | smul a u _ hu =>
    funext d
    have e : D.signedLaw (a • u) R d = a * D.signedLaw u R d := by
      unfold signedLaw law
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    rw [e, hu]
    exact mul_zero _

/-! ### Tests -/

/-- The indicators of the points of the support recover the signed laws. -/
theorem signedLaw_of_tests {r : ℕ} (H : SemanticSpace D.μ D.S r) {R : X → 𝒵} {z : 𝒵} (hC : Nontrivial C)
    {e : E} (he : e ≠ 0) (h : ∀ G : C → 𝒵 → E, D.tnorm (H.Q D.ν fun x c => G c (z + R x)) = 0) (j : Fin r) :
    D.signedLaw (H.h j) R = 0 := by
  classical
  obtain ⟨t, ht, -, c, hc⟩ := D.exists_test hC
  funext d
  obtain ⟨g, hg⟩ : ∃ g : 𝒵 → E, g = fun w : 𝒵 => if w = (d : 𝒵) then e else 0 := ⟨_, rfl⟩
  have h1 : H.Q D.ν (fun x c => t c • g (R x)) = 0 := by
    refine Eq.trans ?_ (D.tnorm_eq_zero (h fun c w => t c • g (w - z)))
    refine congrArg (H.Q D.ν) (funext fun x => funext fun c => ?_)
    show t c • g (R x) = t c • g (z + R x - z)
    rw [add_sub_cancel_left]
  have h3 : ∀ x, H.proj (fun y => g (R y)) x = 0 := fun x => by
    have h4 := congrFun (congrFun h1 x) c
    rw [D.HQ_test H ht (fun y => g (R y)) x c] at h4
    exact (smul_eq_zero.1 h4).resolve_left hc
  have h5 := joint_gap_coef_proj H (fun y => g (R y)) j
  simp only [h3, smul_zero, sum_const_zero] at h5
  have h6 := law_indicator (fun x => D.μ x * H.h j x) R d e
  have h7 : D.signedLaw (H.h j) R d • e = 0 := by
    refine h6.symm.trans (Eq.trans ?_ h5.symm)
    subst hg
    rfl
  exact (smul_eq_zero.1 h7).resolve_right he

theorem independent_of_tests {R : X → 𝒵} {z : 𝒵} (hC : Nontrivial C) {e : E} (he : e ≠ 0)
    (h : ∀ G : C → 𝒵 → E, D.tnorm (D.Q fun x c => G c (z + R x)) = 0) : D.IndependentOfClass R := by
  classical
  obtain ⟨t, ht, -, c, hc⟩ := D.exists_test hC
  intro s
  funext d
  obtain ⟨g, hg⟩ : ∃ g : 𝒵 → E, g = fun w : 𝒵 => if w = (d : 𝒵) then e else 0 := ⟨_, rfl⟩
  have h1 : D.Q (fun x c => t c • g (R x)) = 0 := by
    refine Eq.trans ?_ (D.tnorm_eq_zero (h fun c w => t c • g (w - z)))
    refine congrArg D.Q (funext fun x => funext fun c => ?_)
    show t c • g (R x) = t c • g (z + R x - z)
    rw [add_sub_cancel_left]
  obtain ⟨x, rfl⟩ := D.onto s
  have h4 := congrFun (congrFun h1 x) c
  rw [D.Q_test ht (fun y => g (R y)) x c] at h4
  have h6 : D.classMean (fun y => g (R y)) (D.S x) = D.mean fun y => g (R y) :=
    sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left hc)
  rw [D.classMean_eq] at h6
  have h7 := law_indicator (D.classWeight (D.S x)) R d e
  have h8 := law_indicator D.μ R d e
  have h9 : law (D.classWeight (D.S x)) R d • e = law D.μ R d • e := by
    refine h7.symm.trans (Eq.trans ?_ h8)
    subst hg
    exact h6
  exact smul_left_injective ℝ he h9

/-- The polynomial families of degree at most `m` recover the projections of the powers of the residual. -/
theorem powers_of_tests {R : X → 𝒵} {z : 𝒵} (hC : Nontrivial C) {e : E} (he : e ≠ 0) {m : ℕ}
    (h : ∀ G : C → 𝒵 → E, (∀ c, G c ∈ polynomialMaps 𝒵 E m) → D.tnorm (D.Q fun x c => G c (z + R x)) = 0)
    {k : ℕ} (hk : k ≤ m) : D.PU (tensorPower R k) = 0 := by
  obtain ⟨t, ht, -, c, hc⟩ := D.exists_test hC
  funext x
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
  obtain ⟨L, hL⟩ : ∃ L : PiTensorProduct ℝ (fun _ : Fin k => 𝒵) →ₗ[ℝ] E, ∀ w, L w = φ w • e :=
    ⟨LinearMap.smulRight φ e, fun _ => rfl⟩
  have h1 : (fun w => L (PiTensorProduct.tprod ℝ fun _ => w)) ∈ polynomialMaps 𝒵 E m :=
    polynomial_monomial hk (L.compMultilinearMap (PiTensorProduct.tprod ℝ))
  have h2 : (fun w => L (PiTensorProduct.tprod ℝ fun _ => -z + w)) ∈ polynomialMaps 𝒵 E m :=
    polynomial_shift h1 (-z)
  have h3 : D.Q (fun x c => t c • L (tensorPower R k x)) = 0 := by
    refine Eq.trans ?_ (D.tnorm_eq_zero (h (fun c w => t c • L (PiTensorProduct.tprod ℝ fun _ => -z + w))
      fun c => Submodule.smul_mem _ (t c) h2))
    refine congrArg D.Q (funext fun x => funext fun c => ?_)
    exact congrArg (fun w => t c • L (PiTensorProduct.tprod ℝ fun _ => w)) (neg_add_cancel_left z (R x)).symm
  have h4 := congrFun (congrFun h3 x) c
  rw [D.Q_test ht (fun y => L (tensorPower R k y)) x c, D.PU_map L (tensorPower R k), hL] at h4
  exact (smul_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left hc)).resolve_right he

/-! ### The estimate by directions -/

theorem coef_le {u : X → ℝ} (h0 : ∑ x, D.μ x * u x = 0) {R : X → 𝒵} {g : 𝒵 → E} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, ‖g (R x) - g (R y)‖ ≤ L * ‖R x - R y‖) :
    ‖∑ x, (D.μ x * u x) • g (R x)‖ ≤ L * signedCost (D.signedLaw u R) := by
  classical
  rw [← D.signedLaw_integral u R g]
  refine P05.signedKR_response_bound (D.signedLaw u R) (fun d : lawSupport R => (d : 𝒵))
    ((D.signedLaw_sum u R).trans h0) (fun d => g d) L hL fun i j => ?_
  show ‖g i - g j‖ ≤ L * dist (i : 𝒵) (j : 𝒵)
  obtain ⟨x, hx⟩ := of_lawSupport i
  obtain ⟨y, hy⟩ := of_lawSupport j
  rw [dist_eq_norm, ← hx, ← hy]
  exact hg x y

theorem HQ_le_directions {r : ℕ} (H : SemanticSpace D.μ D.S r) {R : X → 𝒵}
    (hR : ∀ j, ∑ y, (D.μ y * H.h j y) • R y = 0) {z : 𝒵} {Ω : Set 𝒵} (hΩ : ∀ x, z + R x ∈ Ω)
    {G : C → 𝒵 → E} (hG : (D.affineBudgets Ω G).Nonempty) :
    D.tnorm (H.Q D.ν fun x c => G c (z + R x)) ≤
      D.nonaffinity Ω G * Real.sqrt (∑ j, signedCost (D.signedLaw (H.h j) R) ^ 2) := by
  refine le_sInf_mul hG (Real.sqrt_nonneg _) ?_
  rintro _ ⟨a, T, b, L, hL, rfl⟩
  rw [D.HQ_remainder H hR z G a T b]
  refine price_le_of_sq_le (mul_nonneg (D.cnorm_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _), tnorm_HQ_sq, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [cnorm_sq, cnorm_sq, sum_mul]
  refine (joint_gap_center_le D.ν D.ν_sum _).trans (sum_le_sum fun c _ => ?_)
  have h1 := D.coef_le (H.centered j) (R := R)
    (g := fun w => G c (z + w) - (a c + T c (z + w)) - b (z + w)) (hL c).1 fun x y => by
      have h2 := (hL c).2 _ (hΩ x) _ (hΩ y)
      rwa [add_sub_add_left_eq_sub] at h2
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (D.ν_pos c).le
  refine h3.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_assoc]

theorem budgets_of_lipschitz {Ω : Set 𝒵} {G : C → 𝒵 → E} {L : C → ℝ} (h : ∀ c, LipOn Ω (G c) (L c)) :
    D.cnorm L ∈ D.affineBudgets Ω G := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, L, fun c => ?_, rfl⟩
  have e : (fun z => G c z - (0 + (0 : 𝒵 →ₗ[ℝ] E) z) - 0) = G c := by
    funext z
    simp
  show LipOn Ω (fun z => G c z - (0 + (0 : 𝒵 →ₗ[ℝ] E) z) - 0) (L c)
  rw [e]
  exact h c

/-- In dimension one the bound is attained by a Lipschitz family. -/
theorem direction_attained (H : SemanticSpace D.μ D.S 1) (R : X → 𝒵) (z : 𝒵) (Ω : Set 𝒵) (hC : Nontrivial C)
    (hE : Nontrivial E) {w : ℝ} (hw : 0 ≤ w) : ∃ G : C → 𝒵 → E, (∀ c, ∃ L, LipOn Ω (G c) L) ∧
      D.nonaffinity Ω G ≤ w ∧
      D.tnorm (H.Q D.ν fun x c => G c (z + R x)) = w * signedCost (D.signedLaw (H.h 0) R) := by
  classical
  haveI := D.nonempty_X
  haveI : Nonempty (lawSupport R) := ⟨⟨R (Classical.arbitrary X), mem_lawSupport R _⟩⟩
  obtain ⟨t, ht, ht2, -⟩ := D.exists_test hC
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  have h0 : ∑ d, D.signedLaw (H.h 0) R d = 0 := (D.signedLaw_sum _ R).trans (H.centered 0)
  obtain ⟨φ, hφ, hv⟩ := signed_attained h0
  have hκ0 := signedCost_nonneg h0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = signedCost (D.signedLaw (H.h 0) R) := ⟨_, rfl⟩
  rw [← hκ] at hv hκ0 ⊢
  obtain ⟨F, hF⟩ : ∃ F : 𝒵 → ℝ, F = P05.signedKRExtension (fun d : lawSupport R => (d : 𝒵)) φ := ⟨_, rfl⟩
  have hF1 : ∀ d : lawSupport R, F d = φ d := fun d => by
    rw [hF]
    exact P05.signedKRExtension_agrees (fun d : lawSupport R => (d : 𝒵)) φ hφ d
  have hF2 : ∀ a b, |F a - F b| ≤ dist a b := fun a b => by
    rw [hF]
    exact P05.signedKRExtension_lipschitz (fun d : lawSupport R => (d : 𝒵)) φ a b
  obtain ⟨G, hG⟩ : ∃ G : C → 𝒵 → E, G = fun c y => (t c * (w * F (y - z))) • e := ⟨_, rfl⟩
  have hLip : ∀ c, LipOn Ω (G c) (w * |t c|) := fun c => by
    refine ⟨mul_nonneg hw (abs_nonneg _), fun a _ b _ => ?_⟩
    rw [hG]
    show ‖(t c * (w * F (a - z))) • e - (t c * (w * F (b - z))) • e‖ ≤ _
    rw [← sub_smul, norm_smul, he, mul_one, ← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hw]
    have h1 := hF2 (a - z) (b - z)
    rw [dist_eq_norm, sub_sub_sub_cancel_right] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw (abs_nonneg (t c)))
    calc |t c| * (w * |F (a - z) - F (b - z)|) = w * |t c| * |F (a - z) - F (b - z)| := by ring
      _ ≤ _ := h2
  have hn : D.cnorm (fun c => w * |t c|) = w := by
    refine (pow_left_inj₀ (D.cnorm_nonneg _) hw two_ne_zero).1 ?_
    rw [cnorm_sq]
    have h1 : ∀ c, D.ν c * ‖w * |t c|‖ ^ 2 = w ^ 2 * (D.ν c * t c ^ 2) := fun c => by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
      ring
    rw [sum_congr rfl fun c _ => h1 c, ← mul_sum, ht2, mul_one]
  refine ⟨G, fun c => ⟨_, hLip c⟩,
    (csInf_le (D.budgets_bddBelow Ω G) (D.budgets_of_lipschitz hLip)).trans_eq hn, ?_⟩
  have h1 : (fun x c => G c (z + R x)) = fun x c => t c • ((w * F (R x)) • e) := by
    funext x c
    rw [hG]
    show (t c * (w * F (z + R x - z))) • e = _
    rw [add_sub_cancel_left, mul_smul]
  have h2 : ∑ y, (D.μ y * H.h 0 y) • ((w * F (R y)) • e) = (w * κ) • e := by
    simp only [smul_smul]
    rw [← sum_smul]
    refine congrArg (fun a : ℝ => a • e) ?_
    have h3 : ∑ d : lawSupport R, D.signedLaw (H.h 0) R d * F d = ∑ x, D.μ x * H.h 0 x * F (R x) :=
      law_real (fun x => D.μ x * H.h 0 x) R F
    have h4 : ∑ d : lawSupport R, D.signedLaw (H.h 0) R d * F d = κ := by
      rw [← hv]
      exact sum_congr rfl fun d _ => by rw [hF1]
    rw [← h4, h3, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  refine (pow_left_inj₀ (D.tnorm_nonneg _) (mul_nonneg hw hκ0) two_ne_zero).1 ?_
  rw [h1, tnorm_HQ_sq, Fin.sum_univ_one]
  have h5 : (D.PC fun c => ∑ y, (D.μ y * H.h 0 y) • (t c • ((w * F (R y)) • e))) =
      fun c => t c • ((w * κ) • e) := by
    have h6 : (fun c => ∑ y, (D.μ y * H.h 0 y) • (t c • ((w * F (R y)) • e))) =
        fun c => t c • ((w * κ) • e) := funext fun c => by
      rw [← h2, smul_sum]
      exact sum_congr rfl fun y _ => smul_comm _ _ _
    funext c
    rw [h6]
    exact D.PC_test ht _ c
  refine (congrArg (fun f => D.cnorm f ^ 2) h5).trans ?_
  show D.cnorm (fun c => t c • ((w * κ) • e)) ^ 2 = _
  rw [cnorm_sq]
  have h7 : ∀ c, D.ν c * ‖t c • ((w * κ) • e)‖ ^ 2 = (w * κ) ^ 2 * (D.ν c * t c ^ 2) := fun c => by
    rw [smul_smul, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [sum_congr rfl fun c _ => h7 c, ← mul_sum, ht2, mul_one]

/-! ### The case `H = U` of dimension one, that is, of two classes -/

theorem mean_PU (g : X → ℝ) : D.mean (D.PU g) = 0 := by
  have hm : D.mean (fun y => D.classMean g (D.S y)) = D.mean g := by
    rw [mean_eq_classes, mean_eq_classes]
    exact sum_congr rfl fun s _ => by rw [D.classMean_class (D.classMean g)]
  show D.mean (fun y => D.classMean g (D.S y) - D.mean g) = 0
  rw [D.mean_sub (fun y => D.classMean g (D.S y)) fun _ => D.mean g, hm, D.mean_const, sub_self]

/-- The difference of a conditional law and the unconditional one is a multiple of the signed law. -/
theorem classLaw_full (H : SemanticSpace D.μ D.S 1) (hH : H.Full) (R : X → 𝒵) (x : X) (d : lawSupport R) :
    D.classLaw R (D.S x) d - law D.μ R d = H.h 0 x * D.signedLaw (H.h 0) R d := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, g = fun y => if R y = d then 1 else 0 := ⟨_, rfl⟩
  have hI : ∀ p : X → ℝ, ∑ y, p y * g y = law p R d := fun p => by
    have h := law_indicator p R d (1 : ℝ)
    rw [smul_eq_mul, mul_one] at h
    subst hg
    exact h
  have h2 : D.classMean g (D.S x) = law (D.classWeight (D.S x)) R d := by
    rw [D.classMean_eq]
    exact hI _
  have h3 : D.mean g = law D.μ R d := hI _
  have h1 : D.PU g x = D.classLaw R (D.S x) d - law D.μ R d := congrArg₂ (· - ·) h2 h3
  have h4 : ∑ y, D.μ y * D.PU g y = 0 := D.mean_PU g
  have h6 := congrFun (hH (D.PU g) (fun a b h => by
    show D.classMean g (D.S a) - D.mean g = D.classMean g (D.S b) - D.mean g
    rw [h]) h4) x
  rw [D.proj_PU H g] at h6
  have h7 : H.proj g x = H.h 0 x * D.signedLaw (H.h 0) R d := by
    show ∑ j : Fin 1, H.h j x • ∑ y, (D.μ y * H.h j y) • g y = _
    rw [Fin.sum_univ_one]
    exact congrArg (H.h 0 x * ·) (hI fun y => D.μ y * H.h 0 y)
  exact h1.symm.trans (h6.symm.trans h7)

/-- `d₁ = W̄₁`. -/
theorem direction_full (H : SemanticSpace D.μ D.S 1) (hH : H.Full) (R : X → 𝒵) :
    signedCost (D.signedLaw (H.h 0) R) = D.lawDifference 1 R := by
  haveI := D.nonempty_X
  have h0 : ∑ d, D.signedLaw (H.h 0) R d = 0 := (D.signedLaw_sum _ R).trans (H.centered 0)
  refine (pow_left_inj₀ (signedCost_nonneg h0) (D.lawDifference_nonneg R 1) two_ne_zero).1 ?_
  rw [D.lawDifference_sq]
  have h1 : ∀ x, wasserstein 1 (D.classLaw R (D.S x)) (law D.μ R) ^ 2 =
      H.h 0 x ^ 2 * signedCost (D.signedLaw (H.h 0) R) ^ 2 := by
    intro x
    obtain ⟨γ⟩ := D.class_coupling R (D.S x)
    have e : (fun d => D.classLaw R (D.S x) d - law D.μ R d) =
        fun d => H.h 0 x * D.signedLaw (H.h 0) R d := funext fun d => D.classLaw_full H hH R x d
    have h5 : wasserstein 1 (D.classLaw R (D.S x)) (law D.μ R) =
        signedCost fun d => D.classLaw R (D.S x) d - law D.μ R d :=
      wasserstein_one_eq (law_nonneg (D.classWeight_nonneg _) R)
        (law_nonneg (fun x => (D.μ_pos x).le) R) γ
    rw [h5, e, signedCost_mul h0, mul_pow, sq_abs]
  have h2 := D.sum_class_function fun s => wasserstein 1 (D.classLaw R s) (law D.μ R) ^ 2
  have h3 : ∀ x, D.μ x * wasserstein 1 (D.classLaw R (D.S x)) (law D.μ R) ^ 2 =
      D.μ x * (H.h 0 x * H.h 0 x) * signedCost (D.signedLaw (H.h 0) R) ^ 2 := fun x => by
    rw [h1 x]
    ring
  rw [← h2, sum_congr rfl fun x _ => h3 x, ← sum_mul, H.orthonormal 0 0, if_pos rfl, one_mul]

end Contrasts
end
end LTIntRelease.LTInt.Ch6
