/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A02.Reparam
namespace LTIntRelease.LTabs.A02
open Set Function Filter
open LTIntRelease.LTabs.A01
open scoped Topology
noncomputable section
section First
variable {X X' Y Y' P P' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

def conjugateCLM (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (T : X →L[ℝ] Y) :
    X' →L[ℝ] Y' := (d : Y →L[ℝ] Y').comp (T.comp (c.symm : X' →L[ℝ] X))

theorem hasFDerivAt_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (f : X → Y)
    (x : X) (T : X →L[ℝ] Y) (hf : HasFDerivAt f T x) :
    HasFDerivAt (linChange c d f) (conjugateCLM c d T) (c x) := by
  have hi := (c.symm : X' →L[ℝ] X).hasFDerivAt (x:=c x)
  have hf' : HasFDerivAt f T (c.symm (c x)) := by simpa using hf
  exact (d : Y →L[ℝ] Y').hasFDerivAt.comp (c x) (hf'.comp (c x) hi)

theorem fderiv_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (f : X → Y)
    (x : X) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (linChange c d f) (c x) = conjugateCLM c d (fderiv ℝ f x) :=
  (hasFDerivAt_change c d f x _ hf.hasFDerivAt).fderiv

theorem joint_hasFDerivAt (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (z : X × P)
    (hp : z.2 ∈ r.source) (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (jointChange c d r f)
      ((d : Y →L[ℝ] Y').comp ((fderiv ℝ f z).comp
        ((c.symm : X' →L[ℝ] X).prodMap (fderiv ℝ r.backward (r.forward z.2)))))
      (c z.1,r.forward z.2) := by
  have hh := (r.backward_C1.contDiffAt
    (r.target_open.mem_nhds (r.forward_maps hp))).differentiableAt (by norm_num)
  have hi := ((c.symm : X' →L[ℝ] X).hasFDerivAt (x:=c z.1)).prodMap
    (p := (c z.1,r.forward z.2)) hh.hasFDerivAt
  have hpt : Prod.map c.symm r.backward (c z.1,r.forward z.2)=z := by
    rcases z with ⟨x,p⟩
    simp [Prod.map,r.left_inv hp]
  have hF : HasFDerivAt f (fderiv ℝ f z) (Prod.map c.symm r.backward (c z.1,r.forward z.2)) := by
    rw [hpt]
    exact hf.hasFDerivAt
  exact (d : Y →L[ℝ] Y').hasFDerivAt.comp _ (hF.comp _ hi)

theorem partialState_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (z : X × P)
    (hp : z.2 ∈ r.source) (hf : DifferentiableAt ℝ f z) (u : X') :
    partialState (jointChange c d r f) (c z.1,r.forward z.2) u =
      d (partialState f z (c.symm u)) := by
  unfold partialState
  rw [(joint_hasFDerivAt c d r f z hp hf).fderiv]
  simp

theorem partialParam_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (z : X × P)
    (hp : z.2 ∈ r.source) (hf : DifferentiableAt ℝ f z) (u : P') :
    partialParam (jointChange c d r f) (c z.1,r.forward z.2) u =
      d (partialParam f z (fderiv ℝ r.backward (r.forward z.2) u)) := by
  unfold partialParam
  rw [(joint_hasFDerivAt c d r f z hp hf).fderiv]
  simp

theorem differential_recurrence_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (z : X × P)
    (hp : z.2 ∈ r.source) (hf : DifferentiableAt ℝ f z) (u : X) (e : P) :
    partialState (jointChange c d r f) (c z.1,r.forward z.2) (c u) +
      partialParam (jointChange c d r f) (c z.1,r.forward z.2)
        (fderiv ℝ r.forward z.2 e) =
      d (partialState f z u + partialParam f z e) := by
  rw [partialState_change c d r f z hp hf,partialParam_change c d r f z hp hf,
    c.symm_apply_apply,tangent_inverse r z.2 e hp,map_add]
end First

section Higher
variable {X X' Y Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

theorem iterated_state_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (f : X → Y) (x : X) (m : ℕ) (u : Fin m → X') :
    iteratedFDeriv ℝ m (linChange c d f) (c x) u =
      d (iteratedFDeriv ℝ m f x (fun i => c.symm (u i))) := by
  have hright := c.symm.iteratedFDerivWithin_comp_right f
    (s:=Set.univ) uniqueDiffOn_univ (x:=c x) (Set.mem_univ _) m
  have hleft := d.iteratedFDerivWithin_comp_left (f ∘ c.symm)
    (s:=Set.univ) uniqueDiffOn_univ (Set.mem_univ (c x)) m
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ,c.symm_apply_apply] at hright hleft
  change iteratedFDeriv ℝ m (d ∘ (f ∘ c.symm)) (c x) u = _
  rw [hleft,hright]
  rfl
end Higher
section Second
variable {P Q R : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

-- Directional evaluation of the derivative of the Frechet derivative.
def secondAt (f : P → R) (p a b : P) : R :=
  (fderiv ℝ (fderiv ℝ f) p a) b

theorem second_comp (f : Q → R) (g : P → Q) (p a b : P)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (g p))
    (hg : DifferentiableAt ℝ g p)
    (hgg : DifferentiableAt ℝ (fderiv ℝ g) p)
    (hloc : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ f (g x)) :
    secondAt (f ∘ g) p a b =
      secondAt f (g p) (fderiv ℝ g p a) (fderiv ℝ g p b) +
        fderiv ℝ f (g p) (secondAt g p a b) := by
  let A := fderiv ℝ f
  let B := fderiv ℝ g
  have hA := hf.hasFDerivAt.comp p hg.hasFDerivAt
  let C := ContinuousLinearMap.compL ℝ P Q R
  have hc := C.hasFDerivAt_of_bilinear hA hgg.hasFDerivAt
  have he : (fun x => (A (g x)).comp (B x)) =ᶠ[𝓝 p] fderiv ℝ (f ∘ g) :=
    hloc.mono (fun x hx => (hx.2.hasFDerivAt.comp x hx.1.hasFDerivAt).fderiv.symm)
  have hd := (hc.congr_of_eventuallyEq he.symm).fderiv
  unfold secondAt
  rw [hd]
  simp [C,A,B,ContinuousLinearMap.precompR,ContinuousLinearMap.precompL] <;> abel

theorem second_param_change {R' : Type*}
    [NormedAddCommGroup R'] [NormedSpace ℝ R']
    (d : R ≃L[ℝ] R') (f : Q → R) (h : P → Q) (p a b : P)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (h p))
    (hg : DifferentiableAt ℝ h p)
    (hgg : DifferentiableAt ℝ (fderiv ℝ h) p)
    (hloc : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ f (h x)) :
    secondAt (fun x => d (f (h x))) p a b =
      d (secondAt f (h p) (fderiv ℝ h p a) (fderiv ℝ h p b) +
        fderiv ℝ f (h p) (secondAt h p a b)) := by
  have he := second_comp f h p a b hf hg hgg hloc
  -- The output map is linear, so it commutes with both differentiations.
  have hfirst : ∀ᶠ x in 𝓝 p,
      fderiv ℝ (fun t => d (f (h t))) x =
        (d : R →L[ℝ] R').comp (fderiv ℝ (f ∘ h) x) :=
    hloc.mono (fun x hx => by
      -- chain rule for f ∘ h first, then the linear output map
      have hfh := hx.2.hasFDerivAt.comp x hx.1.hasFDerivAt
      rw [hfh.fderiv]
      exact ((d : R →L[ℝ] R').hasFDerivAt.comp x hfh).fderiv)
  let B : (P →L[ℝ] R) →L[ℝ] (P →L[ℝ] R') :=
    ContinuousLinearMap.compL ℝ P R R' (d : R →L[ℝ] R')
  have hcomp : DifferentiableAt ℝ (fderiv ℝ (f ∘ h)) p := by
    have hc := (ContinuousLinearMap.compL ℝ P Q R).hasFDerivAt_of_bilinear
      (hf.hasFDerivAt.comp p hg.hasFDerivAt) hgg.hasFDerivAt
    have heq : (fun x => (fderiv ℝ f (h x)).comp (fderiv ℝ h x)) =ᶠ[𝓝 p] fderiv ℝ (f ∘ h) :=
      hloc.mono (fun x hx => (hx.2.hasFDerivAt.comp x hx.1.hasFDerivAt).fderiv.symm)
    exact (hc.congr_of_eventuallyEq heq.symm).differentiableAt
  have hd := ((B.hasFDerivAt.comp p hcomp.hasFDerivAt).congr_of_eventuallyEq hfirst).fderiv
  change (fderiv ℝ (fderiv ℝ (fun x => d (f (h x)))) p a) b = _
  rw [hd]
  change d (secondAt (f ∘ h) p a b) = _
  rw [he]
end Second

section Mixed
variable {X X' Y Y' P P' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

-- Differentiate the state derivative evaluated at a fixed state direction,
-- with respect to the parameter. The inverse coordinate map need only be C¹.
theorem mixed_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (x : X) (p : P) (hp : p ∈ r.source)
    (u : X') (a : P')
    (hf : DifferentiableAt ℝ (fun t => partialState f (x,t) (c.symm u)) p)
    (hloc : ∀ᶠ q in 𝓝 (r.forward p), DifferentiableAt ℝ f (x,r.backward q)) :
    fderiv ℝ (fun q => partialState (jointChange c d r f) (c x,q) u)
      (r.forward p) a =
      d (fderiv ℝ (fun t => partialState f (x,t) (c.symm u)) p
        (fderiv ℝ r.backward (r.forward p) a)) := by
  have hq := r.forward_maps hp
  have hh := (r.backward_C1.contDiffAt (r.target_open.mem_nhds hq)).differentiableAt (by norm_num)
  have hF : HasFDerivAt (fun t => partialState f (x,t) (c.symm u))
      (fderiv ℝ (fun t => partialState f (x,t) (c.symm u)) p) (r.backward (r.forward p)) := by
    rw [r.left_inv hp]; exact hf.hasFDerivAt
  have he : (fun q => partialState (jointChange c d r f) (c x,q) u) =ᶠ[𝓝 (r.forward p)]
      (fun q => d (partialState f (x,r.backward q) (c.symm u))) := by
    filter_upwards [r.target_open.mem_nhds hq,hloc] with q hq' hdiff
    have h := partialState_change c d r f (x,r.backward q) (r.backward_maps hq') hdiff u
    simpa [r.right_inv hq'] using h
  have hd := ((d : Y →L[ℝ] Y').hasFDerivAt.comp _ (hF.comp _ hh.hasFDerivAt)).congr_of_eventuallyEq he
  rw [hd.fderiv]
  rfl
end Mixed


section CausalDerivative
variable {n : ℕ} {E E' F F' : Fin n → Type*} {P P' : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

theorem forbidden_block_change (c : State E ≃L[ℝ] State E') (d : State F ≃L[ℝ] State F')
    (r : Reparam P P') (hc : BiCausal c.toEquiv) (hd : BiCausal d.toEquiv)
    (f : State E × P → State F) (U : Set (State E × P))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hcausal : PrefixCausalOn U f)
    (z : State E' × P') (hz : z ∈ jointChangeDomain c r U) (i j : Fin n) (hij : ¬ j ≤ i) :
    derivativeBlock (jointChange c d r f) z i j=0 := by
  have hOpen := jointChange_open c r U ho
  have hC1 := jointChange_C1 c d r f U hf
  exact forbidden_block_zero (fun i j => j ≤ i) _ _ hOpen
    (jointChange_causal c d r hc hd f U hcausal) z hz
    ((hC1.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by norm_num)) i j hij
end CausalDerivative

end
end LTIntRelease.LTabs.A02
