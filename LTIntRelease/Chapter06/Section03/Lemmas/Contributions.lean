/- Lemmas for Section 6.3 of the paper: averages over a labeled sample, the gradient contributions and
their balance, the last boundary (Theorem 589, Corollary 590). -/
import LTIntRelease.Chapter06.Section03.Definitions
import LTIntRelease.Chapter05.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

/-! ### Bilinear decomposition of an average -/

/-- The weighted sum of a bilinear expression is the value at the means plus the sum of the products of
the deviations. -/
theorem weighted_product {κ E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (t : Finset κ) (w : κ → ℝ) {M : ℝ} (hM : ∑ i ∈ t, w i = M)
    (β : E →ₗ[ℝ] F →ₗ[ℝ] G) (f : κ → E) (g : κ → F) {f₀ : E} {g₀ : F}
    (hf : ∑ i ∈ t, w i • f i = M • f₀) (hg : ∑ i ∈ t, w i • g i = M • g₀) :
    ∑ i ∈ t, w i • β (f i) (g i) =
      M • β f₀ g₀ + ∑ i ∈ t, w i • β (f i - f₀) (g i - g₀) := by
  have h1 : ∑ i ∈ t, w i • β (f i) g₀ = M • β f₀ g₀ := by
    have h := congrArg (fun x => β x g₀) hf
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using h
  have h2 : ∑ i ∈ t, w i • β f₀ (g i) = M • β f₀ g₀ := by
    have h := congrArg (β f₀) hg
    simpa only [map_sum, map_smul] using h
  have h3 : ∑ i ∈ t, w i • β f₀ g₀ = M • β f₀ g₀ := by rw [← Finset.sum_smul, hM]
  have h4 : ∀ i, w i • β (f i - f₀) (g i - g₀) =
      w i • β (f i) (g i) - w i • β (f i) g₀ - (w i • β f₀ (g i) - w i • β f₀ g₀) := by
    intro i
    rw [map_sub β, LinearMap.sub_apply, map_sub, map_sub, smul_sub, smul_sub, smul_sub]
  rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, h1, h2, h3]
  abel

/-- `x aᵀ` as a bilinear map. -/
def outerB {I J : Type*} [Fintype I] [Fintype J] :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ (I × J) :=
  LinearMap.mk₂ ℝ outer
    (fun x y a => by
      ext p
      show (x p.1 + y p.1) * a p.2 = x p.1 * a p.2 + y p.1 * a p.2
      ring)
    (fun r x a => by
      ext p
      show (r * x p.1) * a p.2 = r * (x p.1 * a p.2)
      ring)
    (fun x a b => by
      ext p
      show x p.1 * (a p.2 + b p.2) = x p.1 * a p.2 + x p.1 * b p.2
      ring)
    (fun r x a => by
      ext p
      show x p.1 * (r * a p.2) = r * (x p.1 * a p.2)
      ring)

theorem outerB_apply {I J : Type*} [Fintype I] [Fintype J] (x : EuclideanSpace ℝ I)
    (a : EuclideanSpace ℝ J) : outerB x a = outer x a := rfl

/-- The scalar product as a bilinear map. -/
def innerB {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪x, y⟫_ℝ) (fun x y a => inner_add_left x y a)
    (fun r x a => real_inner_smul_left x a r) (fun x a b => inner_add_right x a b)
    (fun r x a => real_inner_smul_right x a r)

theorem innerB_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    innerB x y = ⟪x, y⟫_ℝ := rfl

theorem act_outer {I J : Type*} [Fintype I] [Fintype J] (x : EuclideanSpace ℝ I)
    (a b : EuclideanSpace ℝ J) : act (outer x a) b = ⟪b, a⟫_ℝ • x := by
  ext i
  show ∑ j, x i * a j * b j = ⟪b, a⟫_ℝ * x i
  rw [euclid_inner, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_smul_coord {κ I : Type*} [Fintype I] (t : Finset κ) (w : κ → ℝ)
    (v : κ → EuclideanSpace ℝ I) (i : I) : (∑ x ∈ t, w x • v x) i = ∑ x ∈ t, w x * v x i :=
  map_sum (EuclideanSpace.proj i : EuclideanSpace ℝ I →L[ℝ] ℝ) (fun x => w x • v x) t

/-! ### Averages over a labeled sample -/

namespace LabeledSample
variable {Ξ Word S : Type*} [Fintype Ξ] [Fintype Word] [Fintype S] [DecidableEq S]
  (z : LabeledSample Ξ S) (c : Corpus Ξ Word)

theorem classMass_pos (s : S) : 0 < z.classMass c s := by
  obtain ⟨ξ, h1, h2⟩ := z.onto s
  exact Finset.sum_pos (fun ξ _ => c.P_pos ξ) ⟨ξ, Finset.mem_filter.2 ⟨h1, h2⟩⟩

theorem mass_pos : 0 < z.mass c := by
  obtain ⟨ξ, _⟩ := z.nonempty
  exact Finset.sum_pos (fun s _ => z.classMass_pos c s) ⟨z.σ ξ, Finset.mem_univ _⟩

theorem sum_cls {G : Type*} [AddCommMonoid G] (f : Ξ → G) :
    ∑ s, ∑ ξ ∈ z.cls s, f ξ = ∑ ξ ∈ z.Z, f ξ := Finset.sum_fiberwise z.Z z.σ f

theorem share_sum : ∑ s, z.share c s = 1 := by
  simp only [share]
  rw [← Finset.sum_div]
  exact div_self (z.mass_pos c).ne'

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem class_smul (f : Ξ → E) (s : S) :
    ∑ ξ ∈ z.cls s, c.P ξ • f ξ = z.classMass c s • z.classAvg c f s := by
  rw [classAvg, smul_smul, mul_inv_cancel₀ (z.classMass_pos c s).ne', one_smul]

theorem avg_smul (f : Ξ → E) : ∑ ξ ∈ z.Z, c.P ξ • f ξ = z.mass c • z.avg c f := by
  rw [avg, smul_smul, mul_inv_cancel₀ (z.mass_pos c).ne', one_smul]

theorem avg_by_class (f : Ξ → E) :
    ∑ s, z.classMass c s • z.classAvg c f s = z.mass c • z.avg c f := by
  rw [← z.avg_smul c f, ← z.sum_cls]
  exact Finset.sum_congr rfl fun s _ => (z.class_smul c f s).symm

theorem avg_eq_share (f : Ξ → E) : z.avg c f = ∑ s, z.share c s • z.classAvg c f s := by
  have h : z.avg c f = (z.mass c)⁻¹ • (z.mass c • z.avg c f) := by
    rw [smul_smul, inv_mul_cancel₀ (z.mass_pos c).ne', one_smul]
  rw [h, ← z.avg_by_class c f, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [smul_smul, share, div_eq_inv_mul]

theorem smul_perRepetition (δ : Ξ → E) (ξ : Ξ) : c.P ξ • perRepetition c δ ξ = δ ξ := by
  rw [perRepetition, smul_smul, mul_inv_cancel₀ (c.P_pos ξ).ne', one_smul]

/-- The deviation from the class average has zero sum in each class. -/
theorem class_deviation (f : Ξ → E) (s : S) :
    ∑ ξ ∈ z.cls s, c.P ξ • (f ξ - z.classAvg c f s) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [z.class_smul c f s, ← Finset.sum_smul]
  exact sub_self _

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

/-- The law of total covariance for a bilinear expression. -/
theorem decomposition (β : E →ₗ[ℝ] F →ₗ[ℝ] G) (d : Ξ → E) (a : Ξ → F) :
    (z.mass c)⁻¹ • ∑ ξ ∈ z.Z, c.P ξ • β (d ξ) (a ξ) =
      β (z.avg c d) (z.avg c a) +
        ∑ s, z.share c s • β (z.classAvg c d s - z.avg c d) (z.classAvg c a s - z.avg c a) +
        z.avg c fun ξ => β (d ξ - z.classAvg c d (z.σ ξ)) (a ξ - z.classAvg c a (z.σ ξ)) := by
  have h1 : ∀ s, ∑ ξ ∈ z.cls s, c.P ξ • β (d ξ) (a ξ) =
      z.classMass c s • β (z.classAvg c d s) (z.classAvg c a s) +
        ∑ ξ ∈ z.cls s, c.P ξ • β (d ξ - z.classAvg c d (z.σ ξ)) (a ξ - z.classAvg c a (z.σ ξ)) := by
    intro s
    rw [weighted_product (z.cls s) c.P (M := z.classMass c s) rfl β d a (z.class_smul c d s)
      (z.class_smul c a s)]
    congr 1
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [(Finset.mem_filter.1 hξ).2]
  have h2 := weighted_product univ (z.classMass c) (M := z.mass c) rfl β (z.classAvg c d)
    (z.classAvg c a) (z.avg_by_class c d) (z.avg_by_class c a)
  have h3 : ∀ X : S → G, (z.mass c)⁻¹ • ∑ s, z.classMass c s • X s = ∑ s, z.share c s • X s := by
    intro X
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_smul, share, div_eq_inv_mul]
  rw [← z.sum_cls (fun ξ => c.P ξ • β (d ξ) (a ξ)), Finset.sum_congr rfl fun s _ => h1 s,
    Finset.sum_add_distrib, h2,
    z.sum_cls (fun ξ => c.P ξ • β (d ξ - z.classAvg c d (z.σ ξ)) (a ξ - z.classAvg c a (z.σ ξ))),
    smul_add, smul_add, h3, smul_smul, inv_mul_cancel₀ (z.mass_pos c).ne', one_smul]
  rfl

/-- Under correlation immunity the part of the signal depending on the value gives zero contribution
with every factor that depends only on the group of roles. -/
theorem immune_zero {K I : Type*} [DecidableEq K] [Fintype I] {κ : Ξ → K}
    (hκ : CorrelationImmune z c κ) (β : EuclideanSpace ℝ I →ₗ[ℝ] F →ₗ[ℝ] G)
    (D : S → EuclideanSpace ℝ I) (f : Ξ → F)
    (hf : ∀ ξ ∈ z.Z, ∀ ξ' ∈ z.Z, κ ξ = κ ξ' → f ξ = f ξ') :
    ∑ ξ ∈ z.Z, c.P ξ • β (D (z.σ ξ) - ∑ s, z.share c s • D s) (f ξ) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := z.Z.image κ) (g := κ)
    (fun ξ hξ => Finset.mem_image_of_mem κ hξ)]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨ξ₀, hξ₀, rfl⟩ := Finset.mem_image.1 hk
  have h1 : ∑ ξ ∈ z.Z.filter (fun ξ => κ ξ = κ ξ₀),
      c.P ξ • β (D (z.σ ξ) - ∑ s, z.share c s • D s) (f ξ) =
      β (∑ ξ ∈ z.Z.filter (fun ξ => κ ξ = κ ξ₀),
        c.P ξ • (D (z.σ ξ) - ∑ s, z.share c s • D s)) (f ξ₀) := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [map_smul, LinearMap.smul_apply,
      hf ξ (Finset.mem_filter.1 hξ).1 ξ₀ hξ₀ (Finset.mem_filter.1 hξ).2]
  have h2 : ∑ ξ ∈ z.Z.filter (fun ξ => κ ξ = κ ξ₀),
      c.P ξ • (D (z.σ ξ) - ∑ s, z.share c s • D s) = 0 := by
    ext i
    have h3 := hκ (fun s => D s i - ∑ s', z.share c s' * D s' i) (κ ξ₀)
    have h4 : ∑ s, z.share c s * (D s i - ∑ s', z.share c s' * D s' i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, z.share_sum c, one_mul, sub_self]
    rw [h4, mul_zero] at h3
    rw [sum_smul_coord]
    refine Eq.trans (Finset.sum_congr rfl fun ξ _ => ?_) h3
    rw [PiLp.sub_apply, sum_smul_coord]
  rw [h1, h2, map_zero, LinearMap.zero_apply]

end LabeledSample

/-! ### The gradient contributions -/

/-- The gradient at a local minimum is zero. -/
theorem gradient_zero_of_min {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {g x : F} (hg : HasGradientAt f g x) (h : IsLocalMin f x) :
    g = 0 := by
  have h1 := h.fderiv_eq_zero
  rw [hg.hasFDerivAt.fderiv] at h1
  exact (InnerProductSpace.toDual ℝ F).injective (h1.trans (map_zero _).symm)

namespace Element
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word} {V W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U I J : Type*} [Fintype I] [Fintype J] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : Element c V W U I J H) [CompleteSpace H]
  [DecidableEq Ξ]

/-- The derivative of the contribution in the direction `w` of the setting. -/
theorem contribSetting_inner [CompleteSpace W] (Z : Finset Ξ) (ϑ : V) (A : EuclideanSpace ℝ (I × J))
    (ω w : W) : ⟪e.contribSetting Z ϑ A ω, w⟫_ℝ =
      ∑ ξ ∈ Z, ⟪e.δ ϑ A ω ξ, act A (e.featureDeriv ϑ ω ξ w)⟫_ℝ := by
  rw [contribSetting, sum_inner]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, actT_inner]

/-- Stationarity in the output matrix and in the setting. -/
theorem balance [CompleteSpace W] [TopologicalSpace V] {ϑ : V} {A : EuclideanSpace ℝ (I × J)} {ω : W}
    (hω : ω ∈ e.Ω) (hr : e.Regular ϑ A ω)
    (hmin : IsLocalMin (fun θ : V × EuclideanSpace ℝ (I × J) × W => e.risk θ.1 θ.2.1 θ.2.2) (ϑ, A, ω)) :
    e.contribMatrix univ ϑ A ω = 0 ∧ e.contribSetting univ ϑ A ω = 0 := by
  have h1 : IsLocalMin (fun A' => e.risk ϑ A' ω) A := by
    have hc : Continuous fun A' : EuclideanSpace ℝ (I × J) => (ϑ, A', ω) := by fun_prop
    exact (hc.tendsto A).eventually hmin
  have h2 : IsLocalMin (fun ω' => e.risk ϑ A ω') ω := by
    have hc : Continuous fun ω' : W => (ϑ, A, ω') := by fun_prop
    exact (hc.tendsto ω).eventually hmin
  exact ⟨gradient_zero_of_min (e.hasGradientAt_matrix hr) h1,
    gradient_zero_of_min (e.hasGradientAt_setting hω hr) h2⟩

end Element

/-- If the class indicator is a combination of the features of elements whose full contributions vanish,
the total sensitivity of the class is zero. -/
theorem class_balance {Ξ S I κ : Type*} [Fintype Ξ] [DecidableEq Ξ] [DecidableEq S] [Fintype I]
    [Fintype κ] {J : κ → Type*} [∀ j, Fintype (J j)] (z : LabeledSample Ξ S)
    (δ : Ξ → EuclideanSpace ℝ I) (a : ∀ j, Ξ → EuclideanSpace ℝ (J j))
    (h0 : ∀ j, ∑ ξ, outer (δ ξ) (a j ξ) = 0) (s : S) (v : ∀ j, EuclideanSpace ℝ (J j))
    (hv : ∀ ξ, ∑ j, ⟪v j, a j ξ⟫_ℝ = if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) :
    ∑ ξ ∈ z.Z.filter (fun ξ => z.σ ξ = s), δ ξ = 0 := by
  have h1 : ∀ j, ∑ ξ, ⟪v j, a j ξ⟫_ℝ • δ ξ = 0 := by
    intro j
    have h := congrArg (actL (v j)) (h0 j)
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun ξ _ => (act_outer (δ ξ) (a j ξ) (v j)).symm
  have h2 : ∑ ξ, (∑ j, ⟪v j, a j ξ⟫_ℝ) • δ ξ = 0 := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => h1 j
  simp only [hv, ite_smul, one_smul, zero_smul] at h2
  rw [← Finset.sum_filter] at h2
  rw [← h2]
  exact Finset.sum_congr (by ext ξ; simp) fun _ _ => rfl

/-! ### The last boundary -/

/-- At the last boundary the sensitivity of a state is the undertraining vector of its prefix. -/
theorem sensitivity_last {Ξ Word H : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [DecidableEq Ξ]
    (B : Boundary c H H) (hlast : ∀ ξ y, B.Φ ξ y = y ξ) (y : Ξ → H) (ξ : Ξ) :
    B.sensitivity y ξ = B.undertraining y ξ := by
  have hΦ : ∀ ξ, DifferentiableAt ℝ (B.Φ ξ) y := by
    intro ξ
    have h : B.Φ ξ = fun y => (ContinuousLinearMap.proj ξ : (Ξ → H) →L[ℝ] H) y := funext (hlast ξ)
    rw [h]
    exact (ContinuousLinearMap.proj ξ : (Ξ → H) →L[ℝ] H).differentiableAt
  rw [B.sensitivity_all hΦ, Finset.sum_eq_single ξ]
  · have h1 : (fun w => B.Φ ξ (Function.update y ξ w)) = fun w => w :=
      funext fun w => by rw [hlast, Function.update_self]
    have h2 : B.stateDeriv y ξ ξ = ContinuousLinearMap.id ℝ H := by
      unfold Boundary.stateDeriv
      rw [h1]
      exact fderiv_id'
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, h2]
    rfl
  · intro ξ' _ hne
    have h1 : (fun w => B.Φ ξ' (Function.update y ξ w)) = fun _ => y ξ' :=
      funext fun w => by rw [hlast, Function.update_of_ne hne]
    have h2 : B.stateDeriv y ξ ξ' = 0 := by
      unfold Boundary.stateDeriv
      rw [h1]
      exact fderiv_const_apply _
    rw [h2, map_zero, ContinuousLinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The logarithmic loss at logits as logsumexp minus the mean logit. -/
theorem softmax_loss_eq {Word : Type*} [Fintype Word] [Nonempty Word] (p l : Word → ℝ)
    (hp : ∑ v, p v = 1) : -∑ v, p v * Real.log (Ch5.softmax l v) =
      Real.log (∑ v, Real.exp (l v)) - ∑ v, p v * l v := by
  have h : ∀ v, p v * Real.log (Ch5.softmax l v) =
      p v * l v - p v * Real.log (∑ w, Real.exp (l w)) := fun v => by
    rw [Ch5.natcanc_log_softmax]
    ring
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  ring

/-- The derivative of the loss along a line of logits. -/
theorem softmax_loss_line {Word : Type*} [Fintype Word] [Nonempty Word] (p l d : Word → ℝ)
    (hp : ∑ v, p v = 1) (t : ℝ) :
    HasDerivAt (fun t => -∑ v, p v * Real.log (Ch5.softmax (fun v => l v + t * d v) v))
      (∑ v, (Ch5.softmax (fun v => l v + t * d v) v - p v) * d v) t := by
  have h1 : (fun t : ℝ => -∑ v, p v * Real.log (Ch5.softmax (fun v => l v + t * d v) v)) =
      fun t => Real.log (∑ v, Real.exp (l v + t * d v)) - ∑ v, p v * (l v + t * d v) :=
    funext fun t => softmax_loss_eq p _ hp
  have h2 : HasDerivAt (fun t : ℝ => ∑ v, p v * (l v + t * d v)) (∑ v, p v * d v) t := by
    refine HasDerivAt.sum fun v _ => ?_
    have h := (((hasDerivAt_id' t).mul_const (d v)).const_add (l v)).const_mul (p v)
    simpa using h
  rw [h1]
  refine ((Ch5.natcanc_hasDerivAt_lse l d t).sub h2).congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The class average of a family of functions at a point. -/
theorem classAvg_apply {Ξ Word S X : Type*} [Fintype Ξ] [Fintype Word] [DecidableEq S]
    (z : LabeledSample Ξ S) (c : Corpus Ξ Word) (f : Ξ → X → ℝ) (s : S) (v : X) :
    z.classAvg c f s v = (z.classMass c s)⁻¹ * ∑ ξ ∈ z.cls s, c.P ξ * f ξ v := by
  rw [LabeledSample.classAvg, Pi.smul_apply, Finset.sum_apply]
  rfl

/-- At a local minimum in the free readout `(W, b)` the mean prediction of a class whose indicator is
affine in the final states equals the mean law of the language. -/
theorem mean_prediction_of_min {Ξ Word H S : Type*} [Fintype Ξ] [Fintype Word] [Nonempty Word]
    [DecidableEq Ξ] [DecidableEq S] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : Corpus Ξ Word)
    (z : LabeledSample Ξ S) (h : Ξ → H) (W : H →L[ℝ] EuclideanSpace ℝ Word) (b : EuclideanSpace ℝ Word)
    (hmin : IsLocalMin (fun q : (H →L[ℝ] EuclideanSpace ℝ Word) × EuclideanSpace ℝ Word =>
      ∑ ξ, c.P ξ * logLoss (fun x => softmaxE (q.1 x + q.2)) (c.p ξ) (h ξ)) (W, b))
    (s : S) (r : H) (r₀ : ℝ)
    (hind : ∀ ξ, ⟪r, h ξ⟫_ℝ + r₀ = if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) (v₀ : Word) :
    ∑ ξ ∈ z.cls s, c.P ξ * softmaxE (W (h ξ) + b) v₀ = ∑ ξ ∈ z.cls s, c.P ξ * c.p ξ v₀ := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ Word, ∀ v, u v = if v = v₀ then 1 else 0 :=
    ⟨(WithLp.equiv 2 (Word → ℝ)).symm fun v => if v = v₀ then 1 else 0, fun _ => rfl⟩
  let γ : ℝ → (H →L[ℝ] EuclideanSpace ℝ Word) × EuclideanSpace ℝ Word := fun t =>
    (W + t • ContinuousLinearMap.smulRight (innerSL ℝ r) u, b + t • (r₀ • u))
  have hγ : Continuous γ := by
    show Continuous fun t : ℝ =>
      (W + t • ContinuousLinearMap.smulRight (innerSL ℝ r) u, b + t • (r₀ • u))
    fun_prop
  have hγ0 : γ 0 = (W, b) := by
    refine Prod.ext ?_ ?_
    · refine ContinuousLinearMap.ext fun x => ?_
      show W x + (0 : ℝ) • (⟪r, x⟫_ℝ • u) = W x
      rw [zero_smul, add_zero]
    · show b + (0 : ℝ) • (r₀ • u) = b
      rw [zero_smul, add_zero]
  let l : Ξ → Word → ℝ := fun ξ v => (W (h ξ) + b) v
  let d : Ξ → Word → ℝ := fun ξ v => (if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) * if v = v₀ then 1 else 0
  have hlog : ∀ (t : ℝ) (ξ : Ξ), logLoss (fun x => softmaxE ((γ t).1 x + (γ t).2)) (c.p ξ) (h ξ) =
      -∑ v, c.p ξ v * Real.log (Ch5.softmax (fun v => l ξ v + t * d ξ v) v) := by
    intro t ξ
    have h1 : ∀ v, ((γ t).1 (h ξ) + (γ t).2) v = l ξ v + t * d ξ v := by
      intro v
      show (W (h ξ) v + t * (⟪r, h ξ⟫_ℝ * u v)) + (b v + t * (r₀ * u v)) =
        (W (h ξ) v + b v) + t * ((if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) * if v = v₀ then 1 else 0)
      rw [← hind ξ, ← hu v]
      ring
    have h2 : softmaxE ((γ t).1 (h ξ) + (γ t).2) = Ch5.softmax (fun v => l ξ v + t * d ξ v) := by
      funext v
      simp only [softmaxE, Ch5.softmax, h1]
    simp only [logLoss, h2]
  have hder : HasDerivAt (fun t => ∑ ξ, c.P ξ * logLoss (fun x => softmaxE ((γ t).1 x + (γ t).2))
      (c.p ξ) (h ξ)) (∑ ξ, c.P ξ * ∑ v, (Ch5.softmax (fun v => l ξ v + 0 * d ξ v) v - c.p ξ v) * d ξ v)
      0 := by
    simp only [hlog]
    exact HasDerivAt.sum fun ξ _ => (softmax_loss_line (c.p ξ) (l ξ) (d ξ) (c.p_sum ξ) 0).const_mul _
  have hmin' : IsLocalMin (fun t => ∑ ξ, c.P ξ * logLoss (fun x => softmaxE ((γ t).1 x + (γ t).2))
      (c.p ξ) (h ξ)) 0 := by
    have h1 := hγ.tendsto 0
    rw [hγ0] at h1
    have h2 := h1.eventually hmin
    rw [← hγ0] at h2
    exact h2
  have h0 := hmin'.hasDerivAt_eq_zero hder
  have h1 : ∀ ξ, c.P ξ * ∑ v, (Ch5.softmax (fun v => l ξ v + 0 * d ξ v) v - c.p ξ v) * d ξ v =
      if ξ ∈ z.Z ∧ z.σ ξ = s then c.P ξ * softmaxE (W (h ξ) + b) v₀ - c.P ξ * c.p ξ v₀ else 0 := by
    intro ξ
    have h2 : (fun v => l ξ v + 0 * d ξ v) = l ξ := funext fun v => by ring
    rw [h2, Finset.sum_eq_single v₀]
    · show c.P ξ * ((softmaxE (W (h ξ) + b) v₀ - c.p ξ v₀) *
        ((if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) * if v₀ = v₀ then 1 else 0)) = _
      rw [if_pos rfl]
      split_ifs <;> ring
    · intro v _ hv
      show _ * ((if ξ ∈ z.Z ∧ z.σ ξ = s then (1 : ℝ) else 0) * if v = v₀ then 1 else 0) = 0
      rw [if_neg hv, mul_zero, mul_zero]
    · exact fun hv => absurd (Finset.mem_univ _) hv
  rw [Finset.sum_congr rfl fun ξ _ => h1 ξ, ← Finset.sum_filter, Finset.sum_sub_distrib] at h0
  have h3 : univ.filter (fun ξ => ξ ∈ z.Z ∧ z.σ ξ = s) = z.cls s := by
    ext ξ
    simp [LabeledSample.cls]
  rw [h3] at h0
  exact sub_eq_zero.1 h0

end
end LTIntRelease.LTInt.Ch6
