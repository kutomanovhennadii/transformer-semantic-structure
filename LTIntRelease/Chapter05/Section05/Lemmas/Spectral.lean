/- Auxiliary lemmas for Section 5.5 of the paper: the extreme eigenvalues of a symmetric operator and the trace (Theorem 495). -/
import LTIntRelease.Chapter05.Section05.Definitions

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Spectral facts used for Theorem 495 -/

section Spectral
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem symEffect_inner (A D : F →ₗ[ℝ] G) (f : F) :
    ⟪symEffect A D f, f⟫_ℝ = ⟪A f, D f⟫_ℝ := by
  unfold symEffect
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, inner_smul_left,
    inner_add_left, LinearMap.adjoint_inner_left, conj_trivial]
  rw [real_inner_comm (A f) (D f)]
  ring

theorem symEffect_isSymmetric (A D : F →ₗ[ℝ] G) : (symEffect A D).IsSymmetric := by
  intro x y
  unfold symEffect
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right, conj_trivial]
  ring

theorem hasEigenvalue_neg_iff (T : F →ₗ[ℝ] F) (l : ℝ) :
    Module.End.HasEigenvalue (-T) l ↔ Module.End.HasEigenvalue T (-l) := by
  have key : ∀ (S : F →ₗ[ℝ] F) (l : ℝ), Module.End.HasEigenvalue S l →
      Module.End.HasEigenvalue (-S) (-l) := by
    intro S l hS
    obtain ⟨v, hv⟩ := hS.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hv.2⟩
    rw [LinearMap.neg_apply, hv.apply_eq_smul, neg_smul]
  constructor
  · intro h
    have := key _ _ h
    simpa using this
  · intro h
    have := key _ _ h
    simpa using this

theorem lamMin_eq (T : F →ₗ[ℝ] F) : lamMin T = - lamMax (-T) := by
  unfold lamMin lamMax
  rw [Real.sInf_def]
  congr 2
  ext l
  simp only [Set.mem_neg, Set.mem_setOf_eq, hasEigenvalue_neg_iff]

theorem lamMax_of_subsingleton [Subsingleton F] (T : F →ₗ[ℝ] F) : lamMax T = 0 := by
  unfold lamMax
  have : {l : ℝ | Module.End.HasEigenvalue T l} = ∅ := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact h (Subsingleton.elim _ _)
  rw [this, Real.sSup_empty]

theorem neg_isSymmetric {T : F →ₗ[ℝ] F} (hT : T.IsSymmetric) : (-T).IsSymmetric := by
  intro x y
  simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT x y]

/-- The Rayleigh characterization of the largest eigenvalue of a symmetric operator. -/
theorem lamMax_rayleigh [Nontrivial F] {T : F →ₗ[ℝ] F} (hT : T.IsSymmetric) :
    (∀ f : F, ⟪T f, f⟫_ℝ ≤ lamMax T * ‖f‖ ^ 2) ∧
      ∃ v : F, ‖v‖ = 1 ∧ ⟪T v, v⟫_ℝ = lamMax T := by
  have hs := hT.hasEigenvalue_iSup_of_finiteDimensional
  generalize hsdef : (⨆ x : {x : F // x ≠ 0}, RCLike.re ⟪T x, x⟫_ℝ / ‖(x : F)‖ ^ 2 : ℝ) = s at hs
  have hs' : Module.End.HasEigenvalue T s := by simpa using hs
  set C : ℝ := ‖LinearMap.toContinuousLinearMap T‖ with hC
  have hTle : ∀ f, ‖T f‖ ≤ C * ‖f‖ := fun f => (LinearMap.toContinuousLinearMap T).le_opNorm f
  have hray : ∀ x : F, x ≠ 0 → ⟪T x, x⟫_ℝ / ‖x‖ ^ 2 ≤ s := by
    intro x hx
    rw [← hsdef]
    have := le_ciSup (f := fun x : {x : F // x ≠ 0} => RCLike.re ⟪T x, x⟫_ℝ / ‖(x : F)‖ ^ 2) ?_
      ⟨x, hx⟩
    · simpa using this
    · refine ⟨C, ?_⟩
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      simp only [RCLike.re_to_real]
      have hpos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
      rw [div_le_iff₀ hpos]
      calc ⟪T y, y⟫_ℝ ≤ ‖T y‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ C * ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right (hTle y) (norm_nonneg _)
        _ = C * ‖y‖ ^ 2 := by ring
  have hmax : IsGreatest {l : ℝ | Module.End.HasEigenvalue T l} s := by
    refine ⟨hs', fun l hl => ?_⟩
    obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hTv : T v = l • v := Module.End.mem_eigenspace_iff.1 hv.1
    have h1 : ⟪T v, v⟫_ℝ = l * ‖v‖ ^ 2 := by
      rw [hTv, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h2 := hray v hv0
    have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
    rw [h1, mul_div_cancel_right₀ _ hpos.ne'] at h2
    exact h2
  have hlam : lamMax T = s := hmax.csSup_eq
  rw [hlam]
  refine ⟨fun f => ?_, ?_⟩
  · by_cases hf : f = 0
    · simp [hf]
    · have h2 := hray f hf
      have hpos : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.2 hf) 2
      rwa [div_le_iff₀ hpos] at h2
  · obtain ⟨v, hv⟩ := hs'.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hTv : T v = s • v := Module.End.mem_eigenspace_iff.1 hv.1
    have hu : ‖(‖v‖⁻¹) • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    have hTu : T ((‖v‖⁻¹) • v) = s • ((‖v‖⁻¹) • v) := by
      rw [map_smul, hTv, smul_comm]
    refine ⟨(‖v‖⁻¹) • v, hu, ?_⟩
    rw [hTu, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    norm_num

/-- A one-sided comparison of the largest eigenvalues from a comparison of the quadratic forms. -/
theorem lamMax_le_of_forms {S S' : F →ₗ[ℝ] F} (hS : S.IsSymmetric) (hS' : S'.IsSymmetric)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ f, ⟪S f, f⟫_ℝ ≤ ⟪S' f, f⟫_ℝ + δ * ‖f‖ ^ 2) :
    lamMax S ≤ lamMax S' + δ := by
  by_cases hF : Nontrivial F
  · obtain ⟨v, hv1, hv⟩ := (lamMax_rayleigh hS).2
    have h1 := hδ v
    have h2 := (lamMax_rayleigh hS').1 v
    rw [hv1] at h2 h1
    rw [hv] at h1
    nlinarith
  · have hsub : Subsingleton F := not_nontrivial_iff_subsingleton.1 hF
    rw [lamMax_of_subsingleton S, lamMax_of_subsingleton S']
    linarith

end Spectral

/-! ### Trace, positive operators -/

section TracePsd
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem trace_eq_sum_inner (T : F →ₗ[ℝ] F) :
    LinearMap.trace ℝ F T =
      ∑ k, ⟪stdOrthonormalBasis ℝ F k, T (stdOrthonormalBasis ℝ F k)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdOrthonormalBasis ℝ F).toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

theorem psd_apply_eq_zero {T : F →ₗ[ℝ] F} (hT : T.IsSymmetric) (hpsd : ∀ f, 0 ≤ ⟪T f, f⟫_ℝ)
    (f : F) (h0 : ⟪T f, f⟫_ℝ = 0) : T f = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = T f := ⟨_, rfl⟩
  have e1 : ⟪T g, f⟫_ℝ = ⟪g, g⟫_ℝ := by rw [hT g f, hg]
  have e2 : ⟪T f, g⟫_ℝ = ⟪g, g⟫_ℝ := by rw [← hg]
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ‖g‖ ^ 2 + t ^ 2 * ⟪T g, g⟫_ℝ := by
    intro t
    have h := hpsd (f + t • g)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, e1, e2, h0, real_inner_self_eq_norm_sq] at h
    nlinarith
  by_contra hne
  rw [← hg] at hne
  have hg0 : g ≠ 0 := hne
  have hb : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 hg0) 2
  have ha : 0 ≤ ⟪T g, g⟫_ℝ := hpsd g
  set a := ⟪T g, g⟫_ℝ
  set b := ‖g‖ ^ 2 with hbdef
  have hs : 0 < b / (a + 1) := div_pos hb (by linarith)
  have hsb : b / (a + 1) * (a + 1) = b := div_mul_cancel₀ _ (by linarith)
  have := key (-(b / (a + 1)))
  nlinarith [mul_pos hs hs]

end TracePsd

end
end LTIntRelease.LTInt.Ch5
