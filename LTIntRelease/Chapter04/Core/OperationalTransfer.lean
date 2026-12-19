/- Operational factorization and semantic capacity.
Related numbered paper statements: 204, 205, 219, 220, 223, 224, 228, 231, 235, 236, 238, 240, 241, 243, 253, 275, 278, 281, 467, 468, 497. -/
import LTIntRelease.Chapter04.Core.OperationalClosure

namespace LTIntRelease.LTInt.P03
noncomputable section
open scoped BigOperators

-- B2.4: exact sum collisions with independently varying summands.
/- Paper statements 204 (partial), 205 (partial). -/
theorem operationalSum_fiber {V : Type*} [AddCommGroup V]
    (u v u' v' : V) :
    u + v = u' + v' ↔ (u-u') + (v-v') = 0 := by
  rw [← sub_eq_zero]
  congr 1
  abel

-- B2.4: bilinear map on its actual pair of arguments.
/- Paper statements 204 (partial), 205 (partial), 224 (partial). -/
theorem operationalBilinear_difference {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (u u' : U) (v v' : V) :
    B u v - B u' v' = B (u-u') v + B u' (v-v') := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

-- Exact zero criterion for birth in a declared quotient class.
-- Same mathematical definition of relative quotient as in Core and in an earlier chapter of the paper.
/- Paper statements 219 (partial), 220 (partial), 224 (partial), 253 (partial). -/
theorem operationalBirth_zero_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (U V : Submodule ℝ H) :
    (U ⊔ V).map U.mkQ = ⊥ ↔ V ≤ U := by
  rw [quotientImage_zero_iff]
  constructor
  · intro h
    exact le_sup_right.trans h
  · intro h
    exact sup_le le_rfl h

-- B4.3: two pure supports remain independent in the quotient precisely
-- when cancellation modulo the denominator is componentwise.
/- Paper statement 223 (partial). -/
theorem operationalSupport_disjoint_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (U S T : Submodule ℝ H) :
    Disjoint (S.map U.mkQ) (T.map U.mkQ) ↔
      ∀ s ∈ S, ∀ t ∈ T, s+t ∈ U → s ∈ U ∧ t ∈ U := by
  constructor
  · intro hd s hs t ht hst
    have hz : U.mkQ (s+t) = 0 := (Submodule.Quotient.mk_eq_zero U).2 hst
    have eq : U.mkQ s = U.mkQ (-t) := by
      rw [map_add] at hz
      rw [map_neg]
      calc
        U.mkQ s = (U.mkQ s + U.mkQ t) - U.mkQ t := by abel
        _ = -U.mkQ t := by rw [hz, zero_sub]
    have hS : U.mkQ s ∈ S.map U.mkQ := ⟨s, hs, rfl⟩
    have hT : U.mkQ s ∈ T.map U.mkQ := ⟨-t, T.neg_mem ht, eq.symm⟩
    have h0 : U.mkQ s = 0 := by
      have hm : U.mkQ s ∈ (S.map U.mkQ ⊓ T.map U.mkQ) := ⟨hS,hT⟩
      exact (Submodule.mem_bot ℝ).1 ((disjoint_iff_inf_le.1 hd) hm)
    have ht0 : U.mkQ t = 0 := by
      rw [map_add, h0, zero_add] at hz
      exact hz
    exact ⟨(Submodule.Quotient.mk_eq_zero U).1 h0,
      (Submodule.Quotient.mk_eq_zero U).1 ht0⟩
  · intro h
    rw [disjoint_iff_inf_le]
    intro z hz
    obtain ⟨s,hs,hzs⟩ := hz.1
    obtain ⟨t,ht,hzt⟩ := hz.2
    have hu : s + (-t) ∈ U := by
      apply (Submodule.Quotient.mk_eq_zero U).1
      change U.mkQ (s + -t) = 0
      rw [map_add, map_neg, hzs, hzt, add_neg_cancel]
    have h0 := (h s hs (-t) (T.neg_mem ht) hu).1
    exact (Submodule.mem_bot ℝ).2 (hzs.symm.trans
      ((Submodule.Quotient.mk_eq_zero U).2 h0))

-- B5.1: separated target distinctions cannot collapse under smaller error.
/- Paper statements 231 (partial), 275 (partial), 468 (partial). -/
theorem operationalGap_preserves {O P Y : Type*} [PseudoMetricSpace Y]
    (p : O → P) (r0 r : O → Y) (γ e : ℝ)
    (hsep : ∀ a b, p a ≠ p b → γ ≤ dist (r0 a) (r0 b))
    (herr : ∀ a, dist (r a) (r0 a) ≤ e) (hg : 2*e < γ) :
    ∀ a b, r a = r b → p a = p b := by
  intro a b hr
  by_contra hp
  have h1 := dist_triangle (r0 a) (r a) (r0 b)
  have ha := herr a
  have hb := herr b
  rw [dist_comm (r0 a) (r a), hr] at h1
  rw [hr] at ha
  have hc := hsep a b hp
  linarith

-- B5.4: the parwise squared transfer law; weights and summation analytic.
/- Paper statement 235 (partial). -/
theorem operationalPair_square_bound (a b m M : ℝ)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hl : m*a ≤ b) (hu : b ≤ M*a) :
    m^2*a^2 ≤ b^2 ∧ b^2 ≤ M^2*a^2 := by
  have hma : 0 ≤ m*a := mul_nonneg hm ha
  have hb : 0 ≤ b := hma.trans hl
  have hMa : 0 ≤ M*a := hb.trans hu
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hb hma)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hMa hb)]

-- B5.5: reader pseudometric preserved along an actual suffix.
/- Paper statements 236 (partial), 467 (full). -/
theorem operationalSuffix_distance {X Y Z : Type*} [PseudoMetricSpace Z]
    (F : X → Y) (r : Y → Z) (a b : X) :
    dist ((r ∘ F) a) ((r ∘ F) b) = dist (r (F a)) (r (F b)) := rfl

-- Telescope in the common observation space; all actual intermediate
-- observations are supplied, not constructed by an external decoder.
/- Paper statements 228 (partial), 236 (partial), 238 (partial), 243 (partial), 281 (partial), 467 (full), 497 (partial). -/
theorem operationalDefect_telescope {Y : Type*} [PseudoMetricSpace Y]
    (y : ℕ → Y) (n : ℕ) :
    dist (y 0) (y n) ≤ ∑ j ∈ Finset.range n, dist (y j) (y (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (dist_triangle (y 0) (y n) (y (n+1))).trans (add_le_add_right ih _)

-- B6.2: exact determination by observations on a smaller domain.
-- General linear version. The algebra of functions is supplied as the
-- domain H, the actual restriction as r, and response as a linear map.
/- Paper statement 240 (partial). -/
theorem operationalResponse_determined_iff {H T Y : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup Y] [Module ℝ Y]
    (r : H →ₗ[ℝ] T) (l : H →ₗ[ℝ] Y) :
    (∀ a b, r a = r b → l a = l b) ↔ LinearMap.ker r ≤ LinearMap.ker l := by
  constructor
  · intro h x hx
    change l x = 0
    change r x = 0 at hx
    have hr : r x = r 0 := by simpa using hx
    simpa using h x 0 hr
  · intro h a b hab
    have hsub : a-b ∈ LinearMap.ker r := by
      change r (a-b) = 0
      rw [map_sub, hab, sub_self]
    have hzero := h hsub
    change l (a-b) = 0 at hzero
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero

-- B6.5: finite mixed contrast is zero for an affine operator.
/- Paper statements 241 (partial), 243 (partial), 278 (partial), 281 (partial). -/
theorem operationalMixed_affine_zero {H Y : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (A : H →ₗ[ℝ] Y) (b : Y) (x u v : H) :
    (A x+b) - (A (x-u)+b) - (A (x-v)+b) +
      (A (x-u-v)+b) = 0 := by
  simp only [map_sub]
  abel

-- E194: exact algebraic difference of two mixed derivative responses,
-- assuming the actual bilinear Hessian and linear derivative supplied.
/- Paper statement 243 (partial). -/
theorem operationalMixed_tangent_difference {H Y : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (D : H →ₗ[ℝ] Y) (B : H →ₗ[ℝ] H →ₗ[ℝ] Y)
    (P : H →ₗ[ℝ] H) (W U V : H) (hP : P U = 0) :
    (B W V + D (P W)) - B U V =
      B (W-U) V + D (P (W-U)) := by
  simp only [map_sub, LinearMap.sub_apply, hP, sub_zero]
  abel



-- B5.3: the residual row space is invariant under an invertible change
-- of row coordinates and shifts killed by the denominator projection.
theorem operationalRelativeRows_transport {H V W : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (D₀ : Submodule ℝ H) (P : H →ₗ[ℝ] H) (X : V →ₗ[ℝ] H)
    (A : W ≃ₗ[ℝ] V) (S : W →ₗ[ℝ] H)
    (hP : D₀ ≤ LinearMap.ker P) (hS : ∀ w, S w ∈ D₀) :
    LinearMap.range (P.comp (X.comp A.toLinearMap + S)) =
      LinearMap.range (P.comp X) := by
  have key : ∀ w, (P.comp (X.comp A.toLinearMap + S)) w = (P.comp X) (A w) := by
    intro w
    have hz : P (S w) = 0 := hP (hS w)
    change P (X (A w) + S w) = P (X (A w))
    rw [map_add, hz, add_zero]
  ext z
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨A w, (key w).symm.trans hw⟩
  · rintro ⟨v, hv⟩
    exact ⟨A.symm v, (key (A.symm v)).trans (by simpa using hv)⟩

-- B5.3: shift rows belonging to D₀ annihilate every relative direction.
theorem operationalAffineDirection_transport {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D₀ : Submodule ℝ H) (X : H →ₗ[ℝ] (ι → ℝ))
    (X' : H →ₗ[ℝ] (κ → ℝ)) (A : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (S : κ → H) (hS : ∀ k, S k ∈ D₀)
    (hX : ∀ f k, X' f k = A (X f) k + @inner ℝ H _ (S k) f)
    (f : H) (hf : f ∈ D₀ᗮ) : X' f = A (X f) := by
  funext k
  have hz : @inner ℝ H _ (S k) f = 0 :=
    Submodule.inner_right_of_mem_orthogonal (hS k) hf
  rw [hX, hz, add_zero]

-- The weighted response form itself, not merely equality of coordinates.
-- J' ∘ A = T ∘ J is the chain-rule transport; G' pulls back along T.
theorem operationalAffineSensitivity_transport {H ι κ σ W W' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype σ]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    (D₀ : Submodule ℝ H) (X : H →ₗ[ℝ] (ι → ℝ))
    (X' : H →ₗ[ℝ] (κ → ℝ)) (A : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (S : κ → H) (hS : ∀ k, S k ∈ D₀)
    (hX : ∀ f k, X' f k = A (X f) k + @inner ℝ H _ (S k) f)
    (J : σ → (ι → ℝ) →ₗ[ℝ] W) (J' : σ → (κ → ℝ) →ₗ[ℝ] W')
    (T : σ → W ≃ₗ[ℝ] W')
    (G : σ → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (G' : σ → W' →ₗ[ℝ] W' →ₗ[ℝ] ℝ)
    (hJ : ∀ s v, J' s (A v) = T s (J s v))
    (hG : ∀ s u v, G' s (T s u) (T s v) = G s u v)
    (w : σ → ℝ) (f g : H) (hf : f ∈ D₀ᗮ) (hg : g ∈ D₀ᗮ) :
    (∑ s, w s * G' s (J' s (X' f)) (J' s (X' g))) =
      ∑ s, w s * G s (J s (X f)) (J s (X g)) := by
  have hxf := operationalAffineDirection_transport D₀ X X' A S hS hX f hf
  have hxg := operationalAffineDirection_transport D₀ X X' A S hS hX g hg
  simp only [hxf, hxg, hJ, hG]

end
end LTIntRelease.LTInt.P03
