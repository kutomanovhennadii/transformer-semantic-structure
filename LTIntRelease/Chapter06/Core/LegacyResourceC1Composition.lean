/- Formation and reuse of semantic structures.
In the paper: Section 6.8; Appendix G.2.
Related paper statements: Theorem 661, Lemma 819. -/
import LTIntRelease.Chapter06.Core.LegacyResourceRMSFrechet

import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Topology.UniformSpace.HeineCantor

namespace LTIntRelease.LTInt.P05

open Set

noncomputable section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Quantified uniform C¹ convergence of actual functions and
-- actual Fréchet derivatives, on independently fixed domains.

def resourceUniformC1On (s : Set E) (f : ℕ→E→F) (g : E→F) : Prop :=
  ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n≥N, ∀ x∈s,
    ‖f n x-g x‖<e ∧
    ‖fderiv ℝ (f n) x-fderiv ℝ g x‖<e

theorem resource_comp_actual_derivative
    (f : E→F) (g : F→G) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    fderiv ℝ (g∘f) x=
      (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
  (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem resource_comp_operator_difference
    (A C : F→L[ℝ] G) (B D : E→L[ℝ] F) :
    ‖A.comp B-C.comp D‖≤‖A-C‖*‖B‖+‖C‖*‖B-D‖ := by
  have he : A.comp B-C.comp D=(A-C).comp B+C.comp (B-D) := by
    ext x
    simp
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))

theorem resource_continuous_compact_modulus {s : Set E} (hs : IsCompact s)
    (f : E→F) (hf : ContinuousOn f s) (e : ℝ) (he : 0<e) :
    ∃ d : ℝ, 0<d ∧ ∀ x∈s, ∀ y∈s, ‖x-y‖<d → ‖f x-f y‖<e := by
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hf) e he
  refine ⟨d,hd,?_⟩
  intro x hx y hy hxy
  simpa only [dist_eq_norm] using H x hx y hy (by simpa only [dist_eq_norm] using hxy)

theorem resource_compact_norm_bound {s : Set E} (hs : IsCompact s)
    (f : E→F) (hf : ContinuousOn f s) :
    ∃ M : ℝ, 0≤M ∧ ∀ x∈s, ‖f x‖≤M := by
  by_cases hne : s.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn hne hf.norm
    refine ⟨‖f x‖,norm_nonneg _,?_⟩
    intro y hy
    exact hmax hy
  · refine ⟨0,le_rfl,?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

-- Both approximate and ideal intermediate images lie in a fixed
-- compact neighbourhood. This is the declared mixed-domain
-- contract, not a domain chosen after observing the labels.

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8);
   Lemma 819 "Finite chain of operators" (Appendix G.2). -/
theorem resource_uniform_C1_comp
    (s : Set E) (t : Set F) (hs : IsCompact s) (ht : IsCompact t)
    (f : ℕ→E→F) (f0 : E→F) (g : ℕ→F→G) (g0 : F→G)
    (hF : resourceUniformC1On s f f0) (hG : resourceUniformC1On t g g0)
    (himage : ∀ n, MapsTo (f n) s t) (himage0 : MapsTo f0 s t)
    (hdf : ∀ n x, x∈s → DifferentiableAt ℝ (f n) x)
    (hdf0 : ∀ x∈s, DifferentiableAt ℝ f0 x)
    (hdg : ∀ n y, y∈t → DifferentiableAt ℝ (g n) y)
    (hdg0 : ∀ y∈t, DifferentiableAt ℝ g0 y)
    (hcf : ContinuousOn (fderiv ℝ f0) s)
    (hcg : ContinuousOn g0 t) (hcDg : ContinuousOn (fderiv ℝ g0) t) :
    resourceUniformC1On s (fun n=>g n∘f n) (g0∘f0) := by
  intro e he
  obtain ⟨Mf,hMf,Bf⟩ := resource_compact_norm_bound hs (fderiv ℝ f0) hcf
  obtain ⟨Mg,hMg,Bg⟩ := resource_compact_norm_bound ht (fderiv ℝ g0) hcDg
  let eta := e/(4*(Mf+Mg+2))
  have heta : 0<eta := by dsimp [eta]; positivity
  obtain ⟨d1,hd1,H1⟩ := resource_continuous_compact_modulus ht g0 hcg (e/2) (by positivity)
  obtain ⟨d2,hd2,H2⟩ := resource_continuous_compact_modulus ht (fderiv ℝ g0) hcDg eta heta
  let d := min 1 (min eta (min d1 d2))
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨Nf,NF⟩ := hF d hd
  obtain ⟨Ng,NG⟩ := hG (min eta (e/2)) (by positivity)
  refine ⟨max Nf Ng,?_⟩
  intro n hn x hx
  have hnF : Nf≤n := (le_max_left _ _).trans hn
  have hnG : Ng≤n := (le_max_right _ _).trans hn
  have hfx := NF n hnF x hx
  have hyt := himage n hx
  have hy0t := himage0 hx
  have hgx := NG n hnG (f n x) hyt
  have hfd1 : ‖f n x-f0 x‖<d1 := hfx.1.trans_le (by dsimp [d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hfd2 : ‖f n x-f0 x‖<d2 := hfx.1.trans_le (by dsimp [d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hD : ‖fderiv ℝ (f n) x-fderiv ℝ f0 x‖<eta :=
    hfx.2.trans_le (by dsimp [d]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hD1 : ‖fderiv ℝ (f n) x-fderiv ℝ f0 x‖<1 :=
    hfx.2.trans_le (min_le_left _ _)
  constructor
  · change ‖g n (f n x)-g0 (f0 x)‖<e
    have h1 := hgx.1.trans_le (min_le_right _ _)
    have h2 := H1 (f n x) hyt (f0 x) hy0t hfd1
    have htri := norm_sub_le (g n (f n x)-g0 (f n x)) (g0 (f0 x)-g0 (f n x))
    rw [show g n (f n x)-g0 (f n x)-(g0 (f0 x)-g0 (f n x))=
      g n (f n x)-g0 (f0 x) by abel,norm_sub_rev (g0 (f0 x))] at htri
    linarith
  · rw [resource_comp_actual_derivative _ _ _ (hdf n x hx) (hdg n _ hyt),
      resource_comp_actual_derivative _ _ _ (hdf0 x hx) (hdg0 _ hy0t)]
    have hB : ‖fderiv ℝ (f n) x‖≤Mf+1 := by
      have ht' := norm_add_le (fderiv ℝ (f n) x-fderiv ℝ f0 x) (fderiv ℝ f0 x)
      rw [sub_add_cancel] at ht'
      linarith [Bf x hx]
    have hA : ‖fderiv ℝ (g n) (f n x)-fderiv ℝ g0 (f0 x)‖<2*eta := by
      have h1 := hgx.2.trans_le (min_le_left _ _)
      have h2 := H2 (f n x) hyt (f0 x) hy0t hfd2
      have ht' := norm_add_le
        (fderiv ℝ (g n) (f n x)-fderiv ℝ g0 (f n x))
        (fderiv ℝ g0 (f n x)-fderiv ℝ g0 (f0 x))
      rw [show fderiv ℝ (g n) (f n x)-fderiv ℝ g0 (f n x)+
        (fderiv ℝ g0 (f n x)-fderiv ℝ g0 (f0 x))=
        fderiv ℝ (g n) (f n x)-fderiv ℝ g0 (f0 x) by abel] at ht'
      linarith
    apply (resource_comp_operator_difference _ _ _ _).trans_lt
    have h1 := mul_le_mul hA.le hB (norm_nonneg _) (by positivity : 0≤2*eta)
    have h2 := mul_le_mul (Bg (f0 x) hy0t) hD.le (norm_nonneg _) hMg
    have hEta : eta*(4*(Mf+Mg+2))=e := by
      dsimp [eta]
      field_simp [show 4*(Mf+Mg+2)≠0 by positivity]
    nlinarith [mul_nonneg heta.le hMf,mul_nonneg heta.le hMg]

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_derivative_bound_independent_convex
    (s : Set E) (hs : Convex ℝ s) (f : E→F) (M : ℝ)
    (hd : ∀ x∈s,DifferentiableAt ℝ f x)
    (hb : ∀ x∈s,‖fderiv ℝ f x‖≤M) :
    ∀ x∈s, ∀ y∈s, ‖f y-f x‖≤M*‖y-x‖ := by
  intro x hx y hy
  exact hs.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy

end

end LTIntRelease.LTInt.P05

