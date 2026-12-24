/- Helper lemmas of Section 1.3 for Theorem 33 (exact and infinitesimal neutrality). -/
import LTIntRelease.Chapter01.Section03.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs Asymptotics Filter
open scoped Topology Manifold ContDiff
noncomputable section

section Neutral
variable {Inp : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Inp → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, NormedSpace ℝ (Y x)]

theorem mem_neutral_iff (f : ∀ x, E → Y x) (θ v : E) :
    v ∈ neutralDirections f θ ↔ ∀ x, fderiv ℝ (f x) θ v = 0 := Iff.rfl

/-- A group action that preserves the observation fixes every `f x` along the orbit. -/
theorem preserves_apply {Θ : Set E} (f : ∀ x, E → Y x) (G : Type*) [Group G] [MulAction G Θ]
    (hG : ActionPreserves G (fun x (θ : Θ) => f x θ)) (g : G) (θ : Θ) (x : Inp) :
    f x ((g • θ : Θ) : E) = f x θ :=
  congrFun (hG g θ) x

theorem hasFDerivAt_of_open (Θ : Set E) (hΘ : IsOpen Θ) (f : ∀ x, E → Y x)
    (hf : ∀ x, ContDiffOn ℝ 1 (f x) Θ) (θ : E) (hθ : θ ∈ Θ) (x : Inp) :
    HasFDerivAt (f x) (fderiv ℝ (f x) θ) θ :=
  (((hf x).contDiffAt (hΘ.mem_nhds hθ)).differentiableAt le_rfl).hasFDerivAt

/-- The velocities of the declared differentiable orbit curves are neutral. -/
theorem curveDirections_le_neutral (Θ : Set E) (hΘ : IsOpen Θ) (f : ∀ x, E → Y x)
    (hf : ∀ x, ContDiffOn ℝ 1 (f x) Θ) (G : Type*) [Group G] [MulAction G Θ]
    (hG : ActionPreserves G (fun x (θ : Θ) => f x θ)) (θ : Θ) (𝒞 : Set (ℝ → E))
    (h𝒞 : ∀ γ ∈ 𝒞, IsOrbitCurve G θ γ) :
    curveDirections 𝒞 ≤ neutralDirections f θ := by
  refine Submodule.span_le.2 ?_
  rintro v ⟨γ, hγ, rfl⟩
  obtain ⟨h0, horb, hd⟩ := h𝒞 γ hγ
  rw [SetLike.mem_coe, mem_neutral_iff]
  intro x
  have hγd : HasDerivAt γ (deriv γ 0) 0 := hd.hasDerivAt
  have hfx : HasFDerivAt (f x) (fderiv ℝ (f x) (γ 0)) (γ 0) := by
    rw [h0]; exact hasFDerivAt_of_open Θ hΘ f hf θ θ.2 x
  have h1 : HasDerivAt (f x ∘ γ) (fderiv ℝ (f x) (γ 0) (deriv γ 0)) 0 :=
    hfx.comp_hasDerivAt 0 hγd
  have h2 : HasDerivAt (f x ∘ γ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (f x θ)).congr_of_eventuallyEq ?_
    filter_upwards [horb] with t ht
    obtain ⟨g, hg⟩ := ht
    simp only [Function.comp_apply, hg]
    exact preserves_apply f G hG g θ x
  have h3 := h1.unique h2
  rw [h0] at h3
  exact h3

/-- A neutral direction gives `o(|t|)` along the line, for each fixed input. -/
theorem line_isLittleO (Θ : Set E) (hΘ : IsOpen Θ) (f : ∀ x, E → Y x)
    (hf : ∀ x, ContDiffOn ℝ 1 (f x) Θ) (θ : Θ) (v : E) (hv : v ∈ neutralDirections f θ)
    (x : Inp) :
    (fun t : ℝ => f x ((θ : E) + t • v) - f x θ) =o[𝓝 0] (fun t : ℝ => |t|) := by
  rw [mem_neutral_iff] at hv
  have hl : HasDerivAt (fun t : ℝ => (θ : E) + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (θ : E)
  have hfx : HasFDerivAt (f x) (fderiv ℝ (f x) θ) ((fun t : ℝ => (θ : E) + t • v) 0) := by
    simpa using hasFDerivAt_of_open Θ hΘ f hf θ θ.2 x
  have h := hfx.comp_hasDerivAt 0 hl
  rw [hv x] at h
  have h' := hasDerivAt_iff_isLittleO.mp h
  have h'' : (fun t : ℝ => f x ((θ : E) + t • v) - f x θ) =o[𝓝 0] (fun t : ℝ => t) := by
    simpa [Function.comp_def] using h'
  have h3 := isLittleO_norm_right.mpr h''
  simpa [Real.norm_eq_abs] using h3

/-- The `o(|t|)` estimate is uniform on every finite set of inputs. -/
theorem line_uniform (Θ : Set E) (hΘ : IsOpen Θ) (f : ∀ x, E → Y x)
    (hf : ∀ x, ContDiffOn ℝ 1 (f x) Θ) (θ : Θ) (v : E) (hv : v ∈ neutralDirections f θ)
    (S : Finset Inp) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S, ‖f x ((θ : E) + t • v) - f x θ‖ ≤ ε * |t| := by
  rw [Filter.eventually_all_finset]
  intro x _
  have h := (line_isLittleO Θ hΘ f hf θ v hv x).def hε
  filter_upwards [h] with t ht
  simpa [Real.norm_eq_abs] using ht

section Lie
variable {Θ : Set E} (G : Type*) [Group G] [MulAction G Θ]
variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  (I : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]

/-- The orbital directions of a group with a `C¹` action are neutral. -/
theorem orbitalDirections_le_neutral (hΘ : IsOpen Θ) (f : ∀ x, E → Y x)
    (hf : ∀ x, ContDiffOn ℝ 1 (f x) Θ)
    (hG : ActionPreserves G (fun x (θ : Θ) => f x θ))
    (hC1 : ∀ η : Θ, ContMDiff I 𝓘(ℝ, E) 1 (orbitMap G η)) (θ : Θ) :
    orbitalDirections G I θ ≤ neutralDirections f θ := by
  rintro v ⟨w, rfl⟩
  rw [mem_neutral_iff]
  intro x
  have hmd : MDifferentiableAt I 𝓘(ℝ, E) (orbitMap G θ) 1 := (hC1 θ).mdifferentiableAt le_rfl
  have h1 := hmd.hasMFDerivAt
  have hone : orbitMap G θ 1 = θ := by simp [orbitMap]
  have hdiff : DifferentiableAt ℝ (f x) (orbitMap G θ 1) := by
    rw [hone]; exact (hasFDerivAt_of_open Θ hΘ f hf θ θ.2 x).differentiableAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Y x) (f x) (orbitMap G θ 1)
      (fderiv ℝ (f x) (orbitMap G θ 1)) := hdiff.hasFDerivAt.hasMFDerivAt
  have h3 := h2.comp (1 : G) h1
  have hconst : (f x ∘ orbitMap G θ) = fun _ => f x θ :=
    funext fun g => preserves_apply f G hG g θ x
  have h4 : HasMFDerivAt I 𝓘(ℝ, Y x) (f x ∘ orbitMap G θ) 1
      (0 : TangentSpace I (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, Y x) (f x θ)) := by
    rw [hconst]; exact hasMFDerivAt_const _ _
  have h5 := h3.mfderiv.symm.trans h4.mfderiv
  have h6 := congrArg (fun L => L w) h5
  have h7 : fderiv ℝ (f x) (orbitMap G θ 1) ((mfderiv I 𝓘(ℝ, E) (orbitMap G θ) 1) w) = 0 := h6
  rw [hone] at h7
  exact h7

end Lie
end Neutral

end
end LTIntRelease.LTInt.Ch1
