/- Operational factorization and semantic capacity.
In the paper: Sections 4.2, 4.4, 4.5, 4.6, 4.8, 5.4, 5.5; Appendices G.3, H.3.
Related paper statements: Proposition 342, Theorem 343, Definition 367, Theorem 368, Theorem 376,
  Theorem 379, Proposition 387, Theorem 394, Theorem 405, Theorem 408, Theorem 412, Theorem 418,
  Theorem 421, Theorem 426, Theorem 444, Theorem 480, Definition 485, Theorem 488,
  Proposition 820, Proposition 821, Proposition 850. -/
import LTIntRelease.Chapter04.Core.OperationalClosure

namespace LTIntRelease.LTInt.P03
noncomputable section
open scoped BigOperators

-- Exact sum collisions with independently varying summands.
/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2). -/
theorem operationalSum_fiber {V : Type*} [AddCommGroup V]
    (u v u' v' : V) :
    u + v = u' + v' ↔ (u-u') + (v-v') = 0 := by
  rw [← sub_eq_zero]
  congr 1
  abel

-- Bilinear map on its actual pair of arguments.
/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Theorem 379 "Operator laws of order and localization" (Section 4.4). -/
theorem operationalBilinear_difference {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (u u' : U) (v v' : V) :
    B u v - B u' v' = B (u-u') v + B u' (v-v') := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

-- Exact zero criterion for birth in a declared quotient class.
-- Same mathematical definition of relative quotient as in Core and in an earlier chapter of the paper.
/- Paper: Definition 367 "Formation module" (Section 4.4);
   Theorem 368 "Formation criterion and transport of the denominator" (Section 4.4);
   Theorem 379 "Operator laws of order and localization" (Section 4.4);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8). -/
theorem operationalBirth_zero_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (U V : Submodule ℝ H) :
    (U ⊔ V).map U.mkQ = ⊥ ↔ V ≤ U := by
  rw [quotientImage_zero_iff]
  constructor
  · intro h
    exact le_sup_right.trans h
  · intro h
    exact sup_le le_rfl h

-- Two pure supports remain independent in the quotient precisely
-- when cancellation modulo the denominator is componentwise.
/- Paper: Theorem 376 "Overlap and independent accessibility of coordinate supports" (Section 4.4). -/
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

-- Separated target distinctions cannot collapse under smaller error.
/- Paper: Theorem 394 "Preservation of distinguishability with a gap" (Section 4.5);
   Theorem 480 "Distinguishing sets of ports" (Section 5.4);
   Proposition 821 "Distinction by contexts" (Appendix G.3). -/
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

-- The parwise squared transfer law; weights and summation analytic.
/- Paper: Theorem 405 "Transport of within-fiber variability" (Section 4.5). -/
theorem operationalPair_square_bound (a b m M : ℝ)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hl : m*a ≤ b) (hu : b ≤ M*a) :
    m^2*a^2 ≤ b^2 ∧ b^2 ≤ M^2*a^2 := by
  have hma : 0 ≤ m*a := mul_nonneg hm ha
  have hb : 0 ≤ b := hma.trans hl
  have hMa : 0 ≤ M*a := hb.trans hu
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hb hma)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hMa hb)]

-- Reader pseudometric preserved along an actual suffix.
/- Paper: Theorem 408 "Observational transport and diagram defect" (Section 4.5);
   Proposition 820 "Residual observation" (Appendix G.3). -/
theorem operationalSuffix_distance {X Y Z : Type*} [PseudoMetricSpace Z]
    (F : X → Y) (r : Y → Z) (a b : X) :
    dist ((r ∘ F) a) ((r ∘ F) b) = dist (r (F a)) (r (F b)) := rfl

-- Telescope in the common observation space; all actual intermediate
-- observations are supplied, not constructed by an external decoder.
/- Paper: Proposition 387 "Participation under different backgrounds" (Section 4.4);
   Theorem 408 "Observational transport and diagram defect" (Section 4.5);
   Theorem 412 "Estimate of the complete response along an admissible change" (Section 4.5);
   Theorem 426 "Finite and tangent mixed response" (Section 4.6);
   Theorem 488 "Forced use of a difference" (Section 5.5);
   Proposition 820 "Residual observation" (Appendix G.3);
   Proposition 850 "Transfer of the estimate to the contrast" (Appendix H.3). -/
theorem operationalDefect_telescope {Y : Type*} [PseudoMetricSpace Y]
    (y : ℕ → Y) (n : ℕ) :
    dist (y 0) (y n) ≤ ∑ j ∈ Finset.range n, dist (y j) (y (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (dist_triangle (y 0) (y n) (y (n+1))).trans (add_le_add_right ih _)

-- Exact determination by observations on a smaller domain.
-- General linear version. The algebra of functions is supplied as the
-- domain H, the actual restriction as r, and response as a linear map.
/- Paper: Theorem 418 "Natural remainder and definability of the response" (Section 4.6). -/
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

-- Finite mixed contrast is zero for an affine operator.
/- Paper: Theorem 421 "Consistent removal and mixed contrasts" (Section 4.6);
   Theorem 426 "Finite and tangent mixed response" (Section 4.6);
   Definition 485 "Directional effect" (Section 5.5);
   Theorem 488 "Forced use of a difference" (Section 5.5). -/
theorem operationalMixed_affine_zero {H Y : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (A : H →ₗ[ℝ] Y) (b : Y) (x u v : H) :
    (A x+b) - (A (x-u)+b) - (A (x-v)+b) +
      (A (x-u-v)+b) = 0 := by
  simp only [map_sub]
  abel

-- Exact algebraic difference of two mixed derivative responses,
-- assuming the actual bilinear Hessian and linear derivative supplied.
/- Paper: Theorem 426 "Finite and tangent mixed response" (Section 4.6). -/
theorem operationalMixed_tangent_difference {H Y : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (D : H →ₗ[ℝ] Y) (B : H →ₗ[ℝ] H →ₗ[ℝ] Y)
    (P : H →ₗ[ℝ] H) (W U V : H) (hP : P U = 0) :
    (B W V + D (P W)) - B U V =
      B (W-U) V + D (P (W-U)) := by
  simp only [map_sub, LinearMap.sub_apply, hP, sub_zero]
  abel



-- The residual row space is invariant under an invertible change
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

-- Shift rows belonging to D₀ annihilate every relative direction.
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
