/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 835. -/
import LTIntRelease.Chapter06.Core.LegacyResidualMutualInformation

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P04 LTIntRelease.LTInt.P01R

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section Simplex

variable {S : Type*} [Fintype S]

def posteriorSimplex : Set (EuclideanSpace ℝ S) :=
  (EuclideanSpace.equiv S ℝ : EuclideanSpace ℝ S≃L[ℝ](S→ℝ)) ⁻¹' stdSimplex ℝ S

theorem posterior_simplex_mem (r : S→ℝ) (hr : ∀ s,0≤r s) (hr1 : ∑ s,r s=1) :
    posteriorVector r∈(posteriorSimplex : Set (EuclideanSpace ℝ S)) := by
  change r∈stdSimplex ℝ S
  exact ⟨hr,hr1⟩

theorem posterior_simplex_closed : IsClosed (posteriorSimplex : Set (EuclideanSpace ℝ S)) := by
  have hc : IsClosed (stdSimplex ℝ S) := by
    rw [stdSimplex_eq_inter]
    exact (isClosed_iInter (fun s=>isClosed_le continuous_const (continuous_apply s))).inter
      (isClosed_eq (continuous_finset_sum _ (fun s _=>continuous_apply s)) continuous_const)
  exact hc.preimage (EuclideanSpace.equiv S ℝ : EuclideanSpace ℝ S≃L[ℝ](S→ℝ)).continuous

theorem posterior_simplex_convex : Convex ℝ (posteriorSimplex : Set (EuclideanSpace ℝ S)) := by
  exact (convex_stdSimplex ℝ S).linear_preimage
    (EuclideanSpace.equiv S ℝ : EuclideanSpace ℝ S≃L[ℝ](S→ℝ)).toLinearEquiv.toLinearMap

-- Pinned Hilbert-space convex projection theorem supplies existence
-- and the variational inequality, not a new assumption about Rhat.

theorem posterior_simplex_projection (u : EuclideanSpace ℝ S)
    (hN : (posteriorSimplex : Set (EuclideanSpace ℝ S)).Nonempty) :
    ∃ v∈(posteriorSimplex : Set (EuclideanSpace ℝ S)),
      (‖u-v‖=⨅ w:(posteriorSimplex : Set (EuclideanSpace ℝ S)),‖u-w‖) ∧
      ∀ r∈(posteriorSimplex : Set (EuclideanSpace ℝ S)),‖v-r‖≤‖u-r‖ := by
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex hN
    posterior_simplex_closed.isComplete posterior_simplex_convex u
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero posterior_simplex_convex hv).mp hm
  refine ⟨v,hv,hm,?_⟩
  intro r hr
  have H := hvar r hr
  have he : u-r=(u-v)-(r-v) := by abel
  have hsq : ‖u-r‖^2=‖u-v‖^2-2*⟪u-v,r-v⟫_ℝ+‖r-v‖^2 := by
    rw [he,norm_sub_sq_real]
  have hn : ‖v-r‖=‖r-v‖ := norm_sub_rev _ _
  rw [hn]
  nlinarith [norm_nonneg (r-v),norm_nonneg (u-r),sq_nonneg ‖u-v‖]

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem posterior_simplex_projected_risk {X : Type*} [Fintype X]
    (mu : X→ℝ) (u : X→EuclideanSpace ℝ S) (R : X→S→ℝ)
    (hN : (posteriorSimplex : Set (EuclideanSpace ℝ S)).Nonempty)
    (hm : ∀ x,0≤ mu x) (hR : ∀ x s,0≤R x s) (hR1 : ∀ x,∑ s,R x s=1) :
    ∃ v:X→EuclideanSpace ℝ S,
      (∀ x,v x∈(posteriorSimplex : Set (EuclideanSpace ℝ S))) ∧
      (∀ x,‖u x-v x‖=⨅ w:(posteriorSimplex : Set (EuclideanSpace ℝ S)),‖u x-w‖) ∧
      ∑ x,mu x*‖v x-posteriorVector (R x)‖^2≤
        ∑ x,mu x*‖u x-posteriorVector (R x)‖^2 := by
  classical
  choose v hv hmin hdist using (fun x=>posterior_simplex_projection (u x) hN)
  refine ⟨v,hv,hmin,?_⟩
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hm x)
  exact pow_le_pow_left₀ (norm_nonneg _) (hdist x _ (posterior_simplex_mem (R x) (hR x) (hR1 x))) 2

end Simplex

section ReaderFactor

variable {X C S Y Z : Type*} [Fintype X] [Fintype C] [Fintype S] [Fintype Y]
  [DecidableEq S] [DecidableEq C] [DecidableEq Y]

-- Exact recovery via the declared full Z, when all other arguments
-- are fixed by c. Z may be joint, distributed and nonlinearly encoded.

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem posterior_exact_reading_factor (mu : X→ℝ) (nu : C→ℝ) (K : C→Y→S→ℝ)
    (R0 : S→ℝ) (R : X→S→ℝ) (q : X→C→Y→ℝ) (sigma : ℝ)
    (hs : 0<sigma)
    (hK : ∀ v∈posteriorDifferenceSpan R0 R,sigma*‖v‖≤‖posteriorKernelLinear nu K v‖)
    (hm : ∀ x,0< mu x) (hn : ∀ c,0≤nu c)
    (hK0 : ∀ c y s,0≤K c y s) (hK1 : ∀ c s,∑ y,K c y s=1)
    (hR : ∀ x s,0≤R x s) (hR1 : ∀ x,∑ s,R x s=1)
    (hq : ∀ x c y,0<q x c y) (hq1 : ∀ x c,∑ y,q x c y=1)
    (hzero : posteriorActualExcess mu nu (fun x=>posteriorKernelLaw K (R x)) q=0)
    (z : X→Z) (reader : Z→C→Y→ℝ) (hreader : ∀ x,q x=reader (z x)) :
    (∀ x,posteriorRecovered nu K R0 R q sigma hs hK x=posteriorVector (R x)) ∧
      (∀ x x',z x=z x'→R x=R x') := by
  have H := posterior_recovered_actual_risk mu nu K R0 R q sigma hs hK
    (fun x=>(hm x).le) hn hK0 hK1 hR hR1 hq hq1
  rw [hzero,zero_div] at H
  have hfit := posterior_zero_risk_exact mu _ _ hm H
  refine ⟨hfit,?_⟩
  intro x x' hz
  have hqeq : q x=q x' := by rw [hreader,hreader,hz]
  have hr : posteriorRecovered nu K R0 R q sigma hs hK x=
      posteriorRecovered nu K R0 R q sigma hs hK x' := by
    unfold posteriorRecovered
    rw [hqeq]
  rw [hfit,hfit] at hr
  exact (WithLp.equiv 2 _).symm.injective hr

end ReaderFactor

section Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem residual_MI_directional_gap (F v : E) (a B : ℝ)
    (hF : ‖F‖=1) (hB : ‖v‖≤B) :
    a-B≤a-⟪F,v⟫_ℝ := by
  have H := real_inner_le_norm F v
  rw [hF,one_mul] at H
  exact sub_le_sub_left (H.trans hB) a

-- Include the previously declared transfer error only if it is
-- present at the early boundary; this does not change the intervention's sign
-- criterion or assert a positive contribution from MI alone.

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem residual_MI_directional_transfer_gap (F v : E) (a B eps j : ℝ)
    (hF : ‖F‖=1) (hB : ‖v‖≤B)
    (htransfer : a-⟪F,v⟫_ℝ-eps≤j) :
    a-B-eps≤j :=
  (sub_le_sub_right (residual_MI_directional_gap F v a B hF hB) eps).trans htransfer

end Directional

end

end LTIntRelease.LTInt.P05

