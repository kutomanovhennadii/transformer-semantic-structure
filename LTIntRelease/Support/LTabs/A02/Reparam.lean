/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Definition 25, Definition 34. -/
import LTIntRelease.Support.LTabs.A02.Coordinates
namespace LTIntRelease.LTabs.A02
open Set Function Filter
open LTIntRelease.LTabs.A01
open scoped Topology
noncomputable section
section Param
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

/- Paper: Definition 25 "Continuous reparameterization" (Section 1.3). -/
/-- A local C¹ coordinate change: inverse laws are required only on the declared
    open domains. Functions elsewhere are technical continuations. -/
structure Reparam (P P' : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] where
  source : Set P
  target : Set P'
  forward : P → P'
  backward : P' → P
  source_open : IsOpen source
  target_open : IsOpen target
  forward_maps : MapsTo forward source target
  backward_maps : MapsTo backward target source
  left_inv : LeftInvOn backward forward source
  right_inv : RightInvOn backward forward target
  forward_C1 : ContDiffOn ℝ 1 forward source
  backward_C1 : ContDiffOn ℝ 1 backward target

def paramIncrement (g : P → P') (p e : P) : P' := g (p+e)-g p

theorem paramIncrement_inverse (r : Reparam P P') (p e : P)
    (hp : p ∈ r.source) (he : p+e ∈ r.source) :
    paramIncrement r.backward (r.forward p) (paramIncrement r.forward p e) = e := by
  unfold paramIncrement
  rw [show r.forward p + (r.forward (p+e)-r.forward p) = r.forward (p+e) by abel,
    r.left_inv he, r.left_inv hp]
  abel

theorem inverse_deriv_left (r : Reparam P P') (p : P) (hp : p ∈ r.source) :
    (fderiv ℝ r.backward (r.forward p)).comp (fderiv ℝ r.forward p) =
      ContinuousLinearMap.id ℝ P := by
  have hq := r.forward_maps hp
  have hg := (r.forward_C1.contDiffAt (r.source_open.mem_nhds hp)).differentiableAt
    (by norm_num)
  have hh := (r.backward_C1.contDiffAt (r.target_open.mem_nhds hq)).differentiableAt
    (by norm_num)
  have hd := hh.hasFDerivAt.comp p hg.hasFDerivAt
  have he : (r.backward ∘ r.forward) =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (r.source_open.mem_nhds hp) (fun x hx => r.left_inv hx)
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id p)

def Reparam.symm (r : Reparam P P') : Reparam P' P where
  source := r.target
  target := r.source
  forward := r.backward
  backward := r.forward
  source_open := r.target_open
  target_open := r.source_open
  forward_maps := r.backward_maps
  backward_maps := r.forward_maps
  left_inv := r.right_inv
  right_inv := r.left_inv
  forward_C1 := r.backward_C1
  backward_C1 := r.forward_C1

theorem inverse_deriv_right (r : Reparam P P') (q : P') (hq : q ∈ r.target) :
    (fderiv ℝ r.forward (r.backward q)).comp (fderiv ℝ r.backward q) =
      ContinuousLinearMap.id ℝ P' := inverse_deriv_left r.symm q hq

theorem tangent_inverse (r : Reparam P P') (p e : P) (hp : p ∈ r.source) :
    fderiv ℝ r.backward (r.forward p) (fderiv ℝ r.forward p e) = e := by
  have hh := congrArg (fun T : P →L[ℝ] P => T e) (inverse_deriv_left r p hp)
  exact hh

theorem affine_increment (L : P →L[ℝ] P') (b : P') (p e : P) :
    paramIncrement (fun x => L x+b) p e = L e := by
  simp [paramIncrement,map_add]

theorem increment_remainder_littleO (g : P → P') (p : P)
    (hg : DifferentiableAt ℝ g p) :
    (fun e => paramIncrement g p e - fderiv ℝ g p e) =o[𝓝 (0:P)] (fun e => e) := by
  -- A01.remainder_littleO carries the section instance CompleteSpace; the same
  -- Mathlib characterization is used directly, without that extra instance.
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt

variable [CompleteSpace P'] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']
theorem increment_quadratic (g : P → P') (U : Set P)
    (ho : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (p e : P)
    (hs : MapsTo (segment p e) A01.unitInterval U) (M : ℝ)
    (hM : ∀ s ∈ A01.unitInterval, ∀ t ∈ A01.unitInterval,
      ‖fderiv ℝ g (segment p e s)-fderiv ℝ g (segment p e t)‖ ≤
        M*‖segment p e s-segment p e t‖) :
    ‖paramIncrement g p e - fderiv ℝ g p e‖ ≤ M/2*‖e‖^2 := by
  exact remainder_of_lipschitz_derivative g U ho hg p e hs M hM
end Param

section Joint
variable {X X' Y Y' P P' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

/- Paper: Definition 25 "Continuous reparameterization" (Section 1.3). -/
def jointChange (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (r : Reparam P P')
    (f : X × P → Y) : X' × P' → Y' :=
  fun z => d (f (c.symm z.1,r.backward z.2))

/- Paper: Definition 25 "Continuous reparameterization" (Section 1.3). -/
def jointChangeDomain (c : X ≃L[ℝ] X') (r : Reparam P P') (U : Set (X × P)) :
    Set (X' × P') :=
  {z | z.2 ∈ r.target ∧ (c.symm z.1,r.backward z.2) ∈ U}

/- Paper: Definition 25 "Continuous reparameterization" (Section 1.3). -/
theorem jointChange_apply (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (r : Reparam P P')
    (f : X × P → Y) (x : X) (p : P) (hp : p ∈ r.source) :
    jointChange c d r f (c x,r.forward p) = d (f (x,p)) := by
  simp [jointChange,r.left_inv hp]

/- Paper: Definition 25 "Continuous reparameterization" (Section 1.3). -/
theorem jointChangeDomain_iff (c : X ≃L[ℝ] X') (r : Reparam P P') (U : Set (X × P))
    (x : X) (p : P) (hp : p ∈ r.source) :
    (c x,r.forward p) ∈ jointChangeDomain c r U ↔ (x,p) ∈ U := by
  simp [jointChangeDomain,r.forward_maps hp,r.left_inv hp]
theorem jointChange_open (c : X ≃L[ℝ] X') (r : Reparam P P')
    (U : Set (X × P)) (ho : IsOpen U) :
    IsOpen (jointChangeDomain c r U) := by
  let V : Set (X' × P') := Prod.snd ⁻¹' r.target
  have hV : IsOpen V := r.target_open.preimage continuous_snd
  have hcont : ContinuousOn (fun z : X' × P' => (c.symm z.1,r.backward z.2)) V :=
    (c.symm.continuous.comp continuous_fst).continuousOn.prodMk
      (r.backward_C1.continuousOn.comp continuous_snd.continuousOn (fun z hz => hz))
  have he : jointChangeDomain c r U = V ∩ (fun z : X' × P' => (c.symm z.1,r.backward z.2)) ⁻¹' U := rfl
  rw [he]
  exact hcont.isOpen_inter_preimage hV ho

theorem jointChange_C1 (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (r : Reparam P P')
    (f : X × P → Y) (U : Set (X × P)) (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (jointChange c d r f) (jointChangeDomain c r U) := by
  have h₁ : ContDiffOn ℝ 1 (fun z : X' × P' => c.symm z.1) (jointChangeDomain c r U) :=
    (c.symm.contDiff.comp contDiff_fst).contDiffOn
  have h₂ : ContDiffOn ℝ 1 (fun z : X' × P' => r.backward z.2) (jointChangeDomain c r U) :=
    r.backward_C1.comp contDiff_snd.contDiffOn (fun z hz => hz.1)
  exact (d.comp_contDiffOn_iff).2
    (hf.comp (h₁.prodMk h₂) (fun z hz => hz.2))

end Joint
section JointRun
variable {X Y : ℕ → Type*} {P P' : Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (Y l)] [∀ l, NormedSpace ℝ (Y l)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

/- Paper: Definition 25 "Continuous reparameterization" (Section 1.3). -/
theorem jointChange_run (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P P')
    (f : ParamStep X P) (x : X 0) (p : P) (hp : p ∈ r.source) (L : ℕ) :
    runOn (fun l => jointChange (c l) (c (l+1)) r (f l)) L (c 0 x,r.forward p) =
      (c L (runOn f L (x,p)).1,r.forward p) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    rw [runOn,ih,runOn]
    have hpair : ((runOn f l (x,p)).1,p) = runOn f l (x,p) :=
      Prod.ext rfl (runOn_param f l (x,p)).symm
    simp [jointStep,jointChange,r.left_inv hp,runOn_param,hpair]

theorem jointChange_runDomain (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P P')
    (f : ParamStep X P) (U : ∀ l, Set (X l × P)) (x : X 0) (p : P)
    (hp : p ∈ r.source) (L : ℕ) :
    (c 0 x,r.forward p) ∈ runDomain (fun l => jointChange (c l) (c (l+1)) r (f l))
      (fun l => jointChangeDomain (c l) r (U l)) L ↔ (x,p) ∈ runDomain f U L := by
  induction L with
  | zero => simp [runDomain]
  | succ l ih =>
    simp only [runDomain,Set.mem_inter_iff,Set.mem_preimage,ih,jointChange_run c r f x p hp,
      jointChangeDomain_iff (c l) r (U l) _ p hp]
    have hpair : ((runOn f l (x,p)).1,p) = runOn f l (x,p) :=
      Prod.ext rfl (runOn_param f l (x,p)).symm
    rw [hpair]
end JointRun

section Observe
variable {A X Y Z P : Type*}

/- Paper: Definition 34 "Three kinds of agreement of computations" (Section 1.3). -/
def FunctionalAgreement (S : Set A) (f g : A → Z) : Prop := Set.EqOn f g S

/- Paper: Definition 34 "Three kinds of agreement of computations" (Section 1.3). -/
def ParameterSymmetry (S : Set A) (D : Set P) (eval : P → A → Z)
    (g h : P → P) : Prop :=
  MapsTo g D D ∧ MapsTo h D D ∧ LeftInvOn h g D ∧ RightInvOn h g D ∧
    ∀ p ∈ D, FunctionalAgreement S (eval p) (eval (g p))

theorem symmetry_implies_functional (S : Set A) (D : Set P) (eval : P → A → Z)
    (g h : P → P) (hs : ParameterSymmetry S D eval g h) (p : P) (hp : p ∈ D) :
    FunctionalAgreement S (eval p) (eval (g p)) := hs.2.2.2.2 p hp

theorem readout_invariant (c : X ≃ Y) (f : A → X) (H : X → Z) (a : A) :
    (fun y => H (c.symm y)) (c (f a)) = H (f a) := by simp

theorem deterministic_decode_same {B : Type*} (decode : Z → B) (z w : Z) (h : z=w) :
    decode z = decode w := congrArg decode h
/- Paper: Definition 34 "Three kinds of agreement of computations" (Section 1.3). -/
def CoordinateAgreement {X Y : ℕ → Type*} {A Z : Type*}
    (L : ℕ) (S : Set A) (c : ∀ l, X l ≃ Y l)
    (f : ∀ l, X l → X (l+1)) (g : ∀ l, Y l → Y (l+1))
    (E : A → X 0) (E' : A → Y 0) (H : X L → Z) (H' : Y L → Z) : Prop :=
  (∀ a ∈ S, E' a=c 0 (E a)) ∧
  (∀ l < L, ∀ x, g l (c l x)=c (l+1) (f l x)) ∧
  (∀ x, H' (c L x)=H x)

theorem coordinate_implies_functional {X Y : ℕ → Type*} {A Z : Type*}
    (L : ℕ) (S : Set A) (c : ∀ l, X l ≃ Y l)
    (f : ∀ l, X l → X (l+1)) (g : ∀ l, Y l → Y (l+1))
    (E : A → X 0) (E' : A → Y 0) (H : X L → Z) (H' : Y L → Z)
    (hc : CoordinateAgreement L S c f g E E' H H') :
    FunctionalAgreement S (fun a => H (simpleRun f L (E a)))
      (fun a => H' (simpleRun g L (E' a))) := by
  intro a ha
  change H (simpleRun f L (E a)) = H' (simpleRun g L (E' a))
  rw [hc.1 a ha]
  apply readout_agreement f g (fun l => c l) (E a) L
  · intro l hl
    exact (hc.2.1 l hl _).symm
  · exact (hc.2.2 _).symm

end Observe
section ParamStructure
variable {P Q R : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

def Reparam.trans (r : Reparam P Q) (s : Reparam Q R) : Reparam P R where
  source := r.source ∩ r.forward ⁻¹' s.source
  target := s.target ∩ s.backward ⁻¹' r.target
  forward := s.forward ∘ r.forward
  backward := r.backward ∘ s.backward
  source_open := r.forward_C1.continuousOn.isOpen_inter_preimage r.source_open s.source_open
  target_open := s.backward_C1.continuousOn.isOpen_inter_preimage s.target_open r.target_open
  forward_maps := by
    intro p hp
    exact ⟨s.forward_maps hp.2,by simpa [s.left_inv hp.2] using r.forward_maps hp.1⟩
  backward_maps := by
    intro q hq
    exact ⟨r.backward_maps hq.2,by simpa [r.right_inv hq.2] using s.backward_maps hq.1⟩
  left_inv := by
    intro p hp
    simp [Function.comp_def,s.left_inv hp.2,r.left_inv hp.1]
  right_inv := by
    intro q hq
    simp [Function.comp_def,r.right_inv hq.2,s.right_inv hq.1]
  forward_C1 := s.forward_C1.comp (r.forward_C1.mono (fun _ hp => hp.1)) (fun _ hp => hp.2)
  backward_C1 := r.backward_C1.comp (s.backward_C1.mono (fun _ hp => hp.1)) (fun _ hp => hp.2)

def reparamTangent (r : Reparam P Q) (p : P) (hp : p ∈ r.source) : P ≃ₗ[ℝ] Q :=
  LinearEquiv.ofBijective (fderiv ℝ r.forward p).toLinearMap
    ⟨Function.LeftInverse.injective (fun v => tangent_inverse r p v hp),
      fun v => ⟨fderiv ℝ r.backward (r.forward p) v,by
        have h := congrArg (fun T : Q →L[ℝ] Q => T v)
          (inverse_deriv_right r (r.forward p) (r.forward_maps hp))
        simpa [r.left_inv hp] using h⟩⟩

theorem reparam_finrank (r : Reparam P Q) (p : P) (hp : p ∈ r.source)
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] :
    Module.finrank ℝ P=Module.finrank ℝ Q := (reparamTangent r p hp).finrank_eq
end ParamStructure

section JointCausal
variable {n : ℕ} {E E' F F' : Fin n → Type*} {P P' : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

theorem jointChange_causal (c : State E ≃L[ℝ] State E') (d : State F ≃L[ℝ] State F')
    (r : Reparam P P') (hc : BiCausal c.toEquiv) (hd : BiCausal d.toEquiv)
    (f : State E × P → State F) (U : Set (State E × P)) (hf : PrefixCausalOn U f) :
    PrefixCausalOn (jointChangeDomain c r U) (jointChange c d r f) := by
  intro x y hx hy hp i he
  change d (f (c.symm x.1,r.backward x.2)) i=d (f (c.symm y.1,r.backward y.2)) i
  apply hd.1 _ _ (Set.mem_univ _) (Set.mem_univ _) i
  intro j hj
  apply hf _ _ hx.2 hy.2 (congrArg r.backward hp) j
  intro k hk
  exact hc.2 _ _ (Set.mem_univ _) (Set.mem_univ _) k
    (fun a ha => he a (le_trans ha (le_trans hk hj)))
end JointCausal

section JointFamily
variable {E E' F F' : ℕ → Type*} {P P' : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

theorem jointChange_consistent (cap : ℕ)
    (c : ∀ n, FamilyState E n ≃L[ℝ] FamilyState E' n)
    (d : ∀ n, FamilyState F n ≃L[ℝ] FamilyState F' n)
    (r : Reparam P P') (hc : PrefixCompatible cap (fun n => (c n).toEquiv))
    (hd : PrefixCompatible cap (fun n => (d n).toEquiv))
    (U : ∀ n, Set (FamilyState E n × P))
    (f : ∀ n, FamilyState E n × P → FamilyState F n)
    (hf : PrefixConsistentOn cap U f) :
    PrefixConsistentOn cap (fun n => jointChangeDomain (c n) r (U n))
      (fun n => jointChange (c n) (d n) r (f n)) := by
  intro m n hm h hn z hz
  have hh := hf m n hm h hn ((c n).symm z.1,r.backward z.2) hz.2
  -- The compatibility hypotheses are stated for the underlying Equivs; restate
  -- them for the continuous linear equivalences that occur in the goal.
  have hi : restrictPrefix h ((c n).symm z.1) = (c m).symm (restrictPrefix h z.1) :=
    prefix_compatible_symm cap (fun n => (c n).toEquiv) hc m n hm h hn z.1
  have hdn : ∀ x, restrictPrefix h (d n x) = d m (restrictPrefix h x) := hd m n hm h hn
  constructor
  · refine ⟨hz.1,?_⟩
    change ((c m).symm (restrictPrefix h z.1),r.backward z.2) ∈ U m
    rw [← hi]
    exact hh.1
  · change restrictPrefix h (d n (f n ((c n).symm z.1,r.backward z.2))) =
      d m (f m ((c m).symm (restrictPrefix h z.1),r.backward z.2))
    rw [hdn,hh.2,hi]
end JointFamily

section Readout
variable {X Y : ℕ → Type*} {P P' A Z : Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (Y l)] [∀ l, NormedSpace ℝ (Y l)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

def changedEmbedding (c : X 0 ≃L[ℝ] Y 0) (r : Reparam P P') (E : A → P → X 0)
    (a : A) (p : P') : Y 0 := c (E a (r.backward p))

def changedReadout {L : ℕ} (c : X L ≃L[ℝ] Y L) (r : Reparam P P') (H : X L × P → Z)
    (z : Y L × P') : Z := H (c.symm z.1,r.backward z.2)

theorem joint_readout_invariant (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P P')
    (f : ParamStep X P) (L : ℕ) (E : A → P → X 0) (H : X L × P → Z)
    (a : A) (p : P) (hp : p ∈ r.source) :
    changedReadout (c L) r H (runOn (fun l => jointChange (c l) (c (l+1)) r (f l)) L
      (changedEmbedding (c 0) r E a (r.forward p),r.forward p)) =
      H (runOn f L (E a p,p)) := by
  have he : changedEmbedding (c 0) r E a (r.forward p)=c 0 (E a p) := by
    simp [changedEmbedding,r.left_inv hp]
  rw [he,jointChange_run c r f (E a p) p hp L]
  unfold changedReadout
  have hpair : ((runOn f L (E a p,p)).1,p) = runOn f L (E a p,p) :=
    Prod.ext rfl (runOn_param f L (E a p,p)).symm
  simp [r.left_inv hp,runOn_param,hpair]
end Readout

section DomainAgreement
variable {X Y : ℕ → Type*} {A Z : Type*}

/- Paper: Definition 34 "Three kinds of agreement of computations" (Section 1.3). -/
def CoordinateAgreementOn (L : ℕ) (S : Set A) (c : ∀ l, X l ≃ Y l)
    (f : ∀ l, X l → X (l+1)) (g : ∀ l, Y l → Y (l+1))
    (U : ∀ l, Set (X l)) (E : A → X 0) (E' : A → Y 0) (H : X L → Z) (H' : Y L → Z) : Prop :=
  (∀ a ∈ S,E' a=c 0 (E a) ∧ runAdmissible f U (E a) L) ∧
  (∀ l < L,∀ x ∈ U l,g l (c l x)=c (l+1) (f l x)) ∧
  (∀ a ∈ S,H' (c L (simpleRun f L (E a)))=H (simpleRun f L (E a)))

theorem coordinate_on_implies_functional (L : ℕ) (S : Set A) (c : ∀ l, X l ≃ Y l)
    (f : ∀ l, X l → X (l+1)) (g : ∀ l, Y l → Y (l+1))
    (U : ∀ l, Set (X l)) (E : A → X 0) (E' : A → Y 0) (H : X L → Z) (H' : Y L → Z)
    (hc : CoordinateAgreementOn L S c f g U E E' H H') :
    FunctionalAgreement S (fun a => H (simpleRun f L (E a)))
      (fun a => H' (simpleRun g L (E' a))) := by
  intro a ha
  change H (simpleRun f L (E a)) = H' (simpleRun g L (E' a))
  rw [(hc.1 a ha).1]
  apply readout_agreement f g (fun l => c l) (E a) L
  · intro l hl
    exact (hc.2.1 l hl _ ((hc.1 a ha).2 l hl)).symm
  · exact (hc.2.2 a ha).symm
end DomainAgreement


section Softmax
variable {ι : Type*} [Fintype ι]
def logitsSoftmax (z : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (z i)/(∑ j,Real.exp (z j))

theorem logits_softmax_same (z z' : ι → ℝ) (h : z=z') :
    logitsSoftmax z=logitsSoftmax z' := congrArg logitsSoftmax h

theorem logits_softmax_shift (z : ι → ℝ) (k : ℝ) :
    logitsSoftmax (fun i => z i+k)=logitsSoftmax z := by
  funext i
  unfold logitsSoftmax
  simp only [Real.exp_add,← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos k))
end Softmax

end
end LTIntRelease.LTabs.A02
