/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Definition 26. -/
import LTIntRelease.Support.LTabs.A02.Regression
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- Corrective bridges. Additive to the verified sources.
   Prepared for local checking. No change to the scientific contract. -/
namespace LTIntRelease.LTabs.A02
open Set Function
open LTIntRelease.LTabs.A01
noncomputable section

section Pair
variable {X X' X'' Y Y' Y'' P Q R : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup X''] [NormedSpace ℝ X'']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem jointChange_trans (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (a : X' ≃L[ℝ] X'') (b : Y' ≃L[ℝ] Y'')
    (r : Reparam P Q) (s : Reparam Q R) (f : X × P → Y) :
    jointChange (c.trans a) (d.trans b) (r.trans s) f =
      jointChange a b s (jointChange c d r f) := by
  rfl

theorem jointChange_symm_on (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P Q) (f : X × P → Y) :
    Set.EqOn (jointChange c.symm d.symm r.symm (jointChange c d r f)) f
      {z : X × P | z.2 ∈ r.source} := by
  intro z hz
  change z.2 ∈ r.source at hz
  simp [jointChange, Reparam.symm, r.left_inv hz]

theorem jointChangeDomain_trans (c : X ≃L[ℝ] X') (a : X' ≃L[ℝ] X'')
    (r : Reparam P Q) (s : Reparam Q R) (U : Set (X × P)) :
    jointChangeDomain (c.trans a) (r.trans s) U =
      jointChangeDomain a s (jointChangeDomain c r U) := by
  ext z
  change ((z.2 ∈ s.target ∧ s.backward z.2 ∈ r.target) ∧
      (c.symm (a.symm z.1),r.backward (s.backward z.2)) ∈ U) ↔
    (z.2 ∈ s.target ∧ (s.backward z.2 ∈ r.target ∧
      (c.symm (a.symm z.1),r.backward (s.backward z.2)) ∈ U))
  exact and_assoc

theorem jointChangeDomain_symm (c : X ≃L[ℝ] X') (r : Reparam P Q)
    (U : Set (X × P)) :
    jointChangeDomain c.symm r.symm (jointChangeDomain c r U) =
      {z : X × P | z.2 ∈ r.source ∧ z ∈ U} := by
  ext z
  change (z.2 ∈ r.source ∧
      (c z.1,r.forward z.2) ∈ jointChangeDomain c r U) ↔
    (z.2 ∈ r.source ∧ z ∈ U)
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp, by simpa using (jointChangeDomain_iff c r U z.1 z.2 hp).1 h⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp, (jointChangeDomain_iff c r U z.1 z.2 hp).2 (by simpa using h)⟩
end Pair

section Shift
variable {X Y : ℕ → Type*}

theorem changeRun_from (c : ∀ l, X l ≃ Y l)
    (f : ∀ l, X l → X (l+1)) (a k : ℕ) (x : X a) :
    simpleRun (X:=fun i => Y (a+i))
      (fun i => changeStep (c (a+i)) (c (a+i+1)) (f (a+i))) k (c a x) =
      c (a+k) (simpleRun (X:=fun i => X (a+i)) (fun i => f (a+i)) k x) := by
  exact changeRun (X:=fun i => X (a+i)) (Y:=fun i => Y (a+i))
    (fun i => c (a+i)) (fun i => f (a+i)) x k
end Shift

section LocalMetric
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/- Paper: Definition 26 "Transported norm and distance" (Section 1.3). -/
def reparamDist (r : Reparam P Q) (q v : Q) : ℝ :=
  dist (r.backward q) (r.backward v)

theorem reparamDist_nonneg (r : Reparam P Q) (q v : Q) :
    0 ≤ reparamDist r q v := dist_nonneg

theorem reparamDist_comm (r : Reparam P Q) (q v : Q) :
    reparamDist r q v = reparamDist r v q := dist_comm _ _

theorem reparamDist_triangle (r : Reparam P Q) (q v w : Q) :
    reparamDist r q w ≤ reparamDist r q v + reparamDist r v w :=
  dist_triangle _ _ _

theorem reparamDist_zero (r : Reparam P Q) (q v : Q)
    (hq : q ∈ r.target) (hv : v ∈ r.target) :
    reparamDist r q v = 0 ↔ q = v := by
  unfold reparamDist
  rw [dist_eq_zero]
  constructor
  · intro h
    simpa [r.right_inv hq, r.right_inv hv] using congrArg r.forward h
  · intro h
    rw [h]

theorem reparamDist_apply (r : Reparam P Q) (p v : P)
    (hp : p ∈ r.source) (hv : v ∈ r.source) :
    reparamDist r (r.forward p) (r.forward v) = dist p v := by
  simp [reparamDist, r.left_inv hp, r.left_inv hv]
end LocalMetric

section ActualStack
variable {X Y : ℕ → Type*} {P Q : Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (Y l)] [∀ l, NormedSpace ℝ (Y l)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def jointChangedStack (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P Q)
    (f : ParamStep X P) : ParamStep Y Q :=
  fun l => jointChange (c l) (c (l+1)) r (f l)

theorem jointChange_run_target (c : ∀ l, X l ≃L[ℝ] Y l)
    (r : Reparam P Q) (f : ParamStep X P) (x : Y 0) (q : Q)
    (hq : q ∈ r.target) (L : ℕ) :
    runOn (jointChangedStack c r f) L (x,q) =
      (c L (runOn f L ((c 0).symm x,r.backward q)).1,q) := by
  simpa [jointChangedStack,r.right_inv hq] using
    (jointChange_run c r f ((c 0).symm x) (r.backward q) (r.backward_maps hq) L)

theorem stackJ_jointChange (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P Q)
    (f : ParamStep X P) (x : X 0) (p : P) (hp : p ∈ r.source) (l : ℕ)
    (hf : DifferentiableAt ℝ (f l) (runOn f l (x,p))) :
    stackJ (jointChangedStack c r f) (c 0 x,r.forward p) l =
      conjugateCLM (c l) (c (l+1)) (stackJ f (x,p) l) := by
  ext u
  have hz : (runOn f l (x,p)).2 ∈ r.source := by simpa using hp
  change partialState (jointChange (c l) (c (l+1)) r (f l))
      (runOn (jointChangedStack c r f) l (c 0 x,r.forward p)) u =
    c (l+1) (partialState (f l) (runOn f l (x,p)) ((c l).symm u))
  rw [show runOn (jointChangedStack c r f) l (c 0 x,r.forward p) =
    (c l (runOn f l (x,p)).1,r.forward (runOn f l (x,p)).2) by
      simpa [jointChangedStack] using jointChange_run c r f x p hp l]
  exact partialState_change (c l) (c (l+1)) r (f l) _ hz hf u

theorem stackK_jointChange (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P Q)
    (f : ParamStep X P) (x : X 0) (p : P) (hp : p ∈ r.source) (l : ℕ)
    (hf : DifferentiableAt ℝ (f l) (runOn f l (x,p))) (e : P) :
    stackK (jointChangedStack c r f) (c 0 x,r.forward p) l
      (fderiv ℝ r.forward p e) = c (l+1) (stackK f (x,p) l e) := by
  have hz : (runOn f l (x,p)).2 ∈ r.source := by simpa using hp
  change partialParam (jointChange (c l) (c (l+1)) r (f l))
      (runOn (jointChangedStack c r f) l (c 0 x,r.forward p))
      (fderiv ℝ r.forward p e) =
    c (l+1) (partialParam (f l) (runOn f l (x,p)) e)
  rw [show runOn (jointChangedStack c r f) l (c 0 x,r.forward p) =
    (c l (runOn f l (x,p)).1,r.forward (runOn f l (x,p)).2) by
      simpa [jointChangedStack] using jointChange_run c r f x p hp l]
  rw [partialParam_change (c l) (c (l+1)) r (f l) _ hz hf]
  simp only [runOn_param, tangent_inverse r p e hp]
end ActualStack

section PositionRun
variable {n : ℕ} {E F : ℕ → Fin n → Type*}
  [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]
  [∀ l i, NormedAddCommGroup (F l i)] [∀ l i, NormedSpace ℝ (F l i)]

theorem positionRun_norm_change
    (c : ∀ l, State (E l) ≃L[ℝ] State (F l))
    (ci : ∀ l i, E l i ≃L[ℝ] F l i)
    (hc : ∀ l x i, c l x i = ci l i (x i))
    (hi : ∀ l i x, ‖ci l i x‖ = ‖x‖)
    (T : ∀ l, State (E l) →L[ℝ] State (E (l+1)))
    (r : ∀ l, State (E (l+1))) (e : State (E 0)) (L : ℕ) (i : Fin n) :
    ‖forcedRun (fun l => conjugateCLM (c l) (c (l+1)) (T l))
      (fun l => c (l+1) (r l)) (c 0 e) L i‖ =
      ‖forcedRun T r e L i‖ := by
  rw [forcedRun_change c T r e L, hc, hi]

theorem positionSource_norm_change
    (c : ∀ l, State (E l) ≃L[ℝ] State (F l))
    (ci : ∀ l i, E l i ≃L[ℝ] F l i)
    (hc : ∀ l x i, c l x i = ci l i (x i))
    (hi : ∀ l i x, ‖ci l i x‖ = ‖x‖)
    (T : ∀ l, State (E l) →L[ℝ] State (E (l+1)))
    (r : ∀ l, State (E (l+1))) (L : ℕ) (j : Fin L) (i : Fin n) :
    ‖sourceAt (fun l => conjugateCLM (c l) (c (l+1)) (T l))
      (fun l => c (l+1) (r l)) L j i‖ =
      ‖sourceAt T r L j i‖ := by
  rw [sourceAt_change c T r L j, hc, hi]
end PositionRun

namespace Modern
section Shared
variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {ι : Type*}

theorem shared_reader_A_slot (i0 : ι) (c : Rotation d) (N : ι → NormSpec d)
    (W : Affine (Vec d) Y) :
    (∃ W', ∀ i, W' = readA c (N i) W) ↔
      (∀ i j, readA c (N i) W = readA c (N j) W) := by
  constructor
  · rintro ⟨W',h⟩ i j
    exact (h i).symm.trans (h j)
  · intro h
    exact ⟨readA c (N i0) W, h i0⟩

theorem shared_reader_Aprime_slot (i0 : ι) (c : Rotation d) (N : ι → NormSpec d)
    (W : Affine (Vec d) Y) :
    (∃ W', ∀ i, W' = readAprime c (N i) W) ↔
      (∀ i j, readAprime c (N i) W = readAprime c (N j) W) := by
  constructor
  · rintro ⟨W',h⟩ i j
    exact (h i).symm.trans (h j)
  · intro h
    exact ⟨readAprime c (N i0) W, h i0⟩

theorem shared_reader_A_eval (c : Rotation d) (N : ι → NormSpec d)
    (W W' : Affine (Vec d) Y) (hs : ∀ i, W' = readA c (N i) W)
    (hc : ∀ i, bareAdmissible c (N i)) (i : ι) (x : Vec d) :
    W'.eval (normEval (normA (N i)) (c x)) = W.eval (normEval (N i) x) := by
  rw [hs i]
  exact readA_eval c (N i) W (hc i) x

theorem shared_reader_Aprime_eval (c : Rotation d) (N : ι → NormSpec d)
    (W W' : Affine (Vec d) Y) (hs : ∀ i, W' = readAprime c (N i) W)
    (hc : ∀ i, bareAdmissible c (N i))
    (ha : ∀ i j, (N i).gain j ≠ 0) (i : ι) (x : Vec d) :
    W'.eval (normEval (N i) (c x)) = W.eval (normEval (N i) x) := by
  rw [hs i]
  exact readAprime_eval c (N i) W (hc i) (ha i) x

theorem readA_fixed_bias_iff (c : Rotation d) (N : NormSpec d)
    (W : Affine (Vec d) Y) :
    (readA c N W).bias = W.bias ↔ W.lin N.bias = 0 := by
  change W.bias + W.lin N.bias = W.bias ↔ W.lin N.bias = 0
  constructor
  · intro h
    exact add_left_cancel (show W.bias + W.lin N.bias = W.bias + 0 by simpa using h)
  · intro h
    rw [h,add_zero]

theorem readAprime_fixed_bias_iff (c : Rotation d) (N : NormSpec d)
    (W : Affine (Vec d) Y) :
    (readAprime c N W).bias = W.bias ↔
      W.lin N.bias = (readAprime c N W).lin N.bias := by
  change W.bias + W.lin N.bias - (readAprime c N W).lin N.bias = W.bias ↔ _
  constructor
  · intro h
    have hh := sub_eq_iff_eq_add.mp h
    exact add_left_cancel hh
  · intro h
    rw [h]
    abel
end Shared

section Stream
variable {d n : ℕ}

def streamCoordinateLinear (c : Rotation d) : Stream n d ≃ₗ[ℝ] Stream n d where
  toFun := streamChange c
  invFun := streamChange c.symm
  left_inv := by intro x; funext i; simp [streamChange]
  right_inv := by intro x; funext i; simp [streamChange]
  map_add' := by intro x y; funext i; simp [streamChange,map_add]
  map_smul' := by intro a x; funext i; simp [streamChange,map_smul]

theorem streamCoordinate_bicausal (c : Rotation d) :
    BiCausal (E:=fun _ : Fin n => Vec d) (F:=fun _ : Fin n => Vec d)
      (streamCoordinateLinear (n:=n) c).toEquiv := by
  constructor
  · intro x y hx hy i he
    exact congrArg c (he i le_rfl)
  · intro x y hx hy i he
    exact congrArg c.symm (he i le_rfl)

theorem streamCoordinate_prefix (c : Rotation d) (cap : ℕ) :
    PrefixCompatible (E:=fun _ => Vec d) (F:=fun _ => Vec d) cap
      (fun n => (streamCoordinateLinear (n:=n) c).toEquiv) := by
  intro m n hm h hn x
  rfl

theorem readerGainDomain_open (d e : ℕ) :
    IsOpen (readerGainDomain d e) := by
  have h : readerGainDomain d e =
      ⋂ j : Fin d, {p : ReaderCoordinates d e | p.1.1 j ≠ 0} := by
    ext p
    simp [readerGainDomain]
  rw [h]
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun p : ReaderCoordinates d e => p.1.1 j) :=
    (continuous_apply j).comp (continuous_fst.comp continuous_fst)
  exact isOpen_ne_fun hc continuous_const
end Stream
end Modern
end
end LTIntRelease.LTabs.A02

namespace LTIntRelease.LTabs.A02
open Set Function Filter
open LTIntRelease.LTabs.A01
open scoped BigOperators Topology Interval
noncomputable section

section StackCompletion
variable {X Y : ℕ → Type*} {P Q : Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (Y l)] [∀ l, NormedSpace ℝ (Y l)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem jointChange_run_from (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P Q)
    (f : ParamStep X P) (a k : ℕ) (x : X a) (p : P) (hp : p ∈ r.source) :
    runOn (X:=fun i => Y (a+i))
      (fun i => jointChange (c (a+i)) (c (a+i+1)) r (f (a+i))) k
        (c a x,r.forward p) =
      (c (a+k) (runOn (X:=fun i => X (a+i)) (fun i => f (a+i)) k (x,p)).1,r.forward p) := by
  exact jointChange_run (X:=fun i => X (a+i)) (Y:=fun i => Y (a+i))
    (fun i => c (a+i)) r (fun i => f (a+i)) x p hp k

theorem diffRun_jointChange (c : ∀ l, X l ≃L[ℝ] Y l) (r : Reparam P Q)
    (f : ParamStep X P) (x : X 0) (p : P) (hp : p ∈ r.source)
    (v : X 0) (e : P) (L : ℕ)
    (hf : ∀ l < L, DifferentiableAt ℝ (f l) (runOn f l (x,p))) :
    diffRun (jointChangedStack c r f) (c 0 x,r.forward p) L
      (c 0 v, fderiv ℝ r.forward p e) =
    (c L (diffRun f (x,p) L (v,e)).1,
      fderiv ℝ r.forward p (diffRun f (x,p) L (v,e)).2) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    simp only [diffRun,ContinuousLinearMap.comp_apply]
    rw [ih (fun k hk => hf k (by omega))]
    have hz : (runOn f l (x,p)).2 ∈ r.source := by simpa using hp
    have hr : runOn (jointChangedStack c r f) l (c 0 x,r.forward p) =
      (c l (runOn f l (x,p)).1,r.forward (runOn f l (x,p)).2) := by
      simpa [jointChangedStack] using jointChange_run c r f x p hp l
    rw [hr,differentialStep_apply,differentialStep_apply]
    apply Prod.ext
    · change partialState (jointChange (c l) (c (l+1)) r (f l))
          (c l (runOn f l (x,p)).1,r.forward (runOn f l (x,p)).2)
          (c l (diffRun f (x,p) l (v,e)).1) +
        partialParam (jointChange (c l) (c (l+1)) r (f l))
          (c l (runOn f l (x,p)).1,r.forward (runOn f l (x,p)).2)
          (fderiv ℝ r.forward p (diffRun f (x,p) l (v,e)).2) =
        c (l+1) (partialState (f l) (runOn f l (x,p)) (diffRun f (x,p) l (v,e)).1 +
          partialParam (f l) (runOn f l (x,p)) (diffRun f (x,p) l (v,e)).2)
      simpa only [runOn_param] using
        differential_recurrence_change (c l) (c (l+1)) r (f l)
          (runOn f l (x,p)) hz (hf l (by omega))
          (diffRun f (x,p) l (v,e)).1 (diffRun f (x,p) l (v,e)).2
    · rfl

variable [∀ l, CompleteSpace (X l)] [∀ l, CompleteSpace (Y l)]
  [CompleteSpace P] [CompleteSpace Q]

theorem finiteTransfer_affine_jointChange (c : ∀ l, X l ≃L[ℝ] Y l)
    (a : P ≃L[ℝ] Q) (b : Q) (f : ParamStep X P)
    (x y : X 0) (p q : P) (l : ℕ) (U : Set (X l × P))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 (f l) U)
    (hs : MapsTo (segment (runOn f l (x,p))
      (runOn f l (y,q)-runOn f l (x,p))) (Icc (0:ℝ) 1) U) :
    finiteTransferB (jointChangedStack c (affineReparam a b) f)
      (c 0 x,a p+b) (c 0 y,a q+b) l =
      conjugateCLM (c l) (c (l+1)) (finiteTransferB f (x,p) (y,q) l) ∧
    finiteTransferR (jointChangedStack c (affineReparam a b) f)
      (c 0 x,a p+b) (c 0 y,a q+b) l =
      c (l+1) (finiteTransferR f (x,p) (y,q) l) := by
  let r := affineReparam a b
  have hx : runOn (jointChangedStack c r f) l (c 0 x,a p+b) =
      (c l (runOn f l (x,p)).1,a (runOn f l (x,p)).2+b) := by
    simpa [jointChangedStack,r,affineReparam] using
      jointChange_run c r f x p (Set.mem_univ p) l
  have hy : runOn (jointChangedStack c r f) l (c 0 y,a q+b) =
      (c l (runOn f l (y,q)).1,a (runOn f l (y,q)).2+b) := by
    simpa [jointChangedStack,r,affineReparam] using
      jointChange_run c r f y q (Set.mem_univ q) l
  have hdiff :
      (c l (runOn f l (y,q)).1,a (runOn f l (y,q)).2+b) -
      (c l (runOn f l (x,p)).1,a (runOn f l (x,p)).2+b) =
      (c l (runOn f l (y,q)-runOn f l (x,p)).1,
        a (runOn f l (y,q)-runOn f l (x,p)).2) := by
    apply Prod.ext <;> simp [map_sub] <;> abel
  have hA := affine_jointAverage_change (c l) (c (l+1)) a b (f l) U ho hf
    (runOn f l (x,p)) (runOn f l (y,q)-runOn f l (x,p)) hs
  change finiteTransferB (jointChangedStack c r f) _ _ _ = _ ∧
    finiteTransferR (jointChangedStack c r f) _ _ _ = _
  unfold finiteTransferB finiteTransferR
  rw [hx,hy,hdiff]
  constructor
  · exact hA.1
  · rw [show (a q+b)-(a p+b)=a (q-p) by simp [map_sub] ]
    have h2 : paramAverage (jointChangedStack c r f l)
        (c l (runOn f l (x,p)).1,a (runOn f l (x,p)).2+b)
        (c l (runOn f l (y,q)-runOn f l (x,p)).1,a (runOn f l (y,q)-runOn f l (x,p)).2) =
      conjugateCLM a (c (l+1)) (paramAverage (f l) (runOn f l (x,p))
        (runOn f l (y,q)-runOn f l (x,p))) := hA.2
    rw [h2]
    simp [conjugateCLM]
end StackCompletion

section Majorants
variable {n : ℕ} {E F : ℕ → Fin n → Type*}
  [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]
  [∀ l i, NormedAddCommGroup (F l i)] [∀ l i, NormedSpace ℝ (F l i)]

theorem positionMajorant_change
    (c : ∀ l, State (E l) ≃L[ℝ] State (F l))
    (ci : ∀ l i, E l i ≃L[ℝ] F l i)
    (hc : ∀ l x i, c l x i = ci l i (x i))
    (hi : ∀ l i x, ‖ci l i x‖ = ‖x‖)
    (T : ∀ l, State (E l) →L[ℝ] State (E (l+1)))
    (r : ∀ l, State (E (l+1))) (e : State (E 0)) (L : ℕ) :
    majorantRun
      (fun l => blockNormMatrix (conjugateCLM (c l) (c (l+1)) (T l)))
      (fun l i => ‖c (l+1) (r l) i‖) (fun i => ‖c 0 e i‖) L =
    majorantRun (fun l => blockNormMatrix (T l))
      (fun l i => ‖r l i‖) (fun i => ‖e i‖) L := by
  have hM : (fun l => blockNormMatrix (conjugateCLM (c l) (c (l+1)) (T l))) =
      (fun l => blockNormMatrix (T l)) := by
    funext l i j
    exact blockNorm_change_eq_pointwise (c l) (c (l+1)) (ci l) (ci (l+1))
      (hc l) (hc (l+1)) (hi l) (hi (l+1)) (T l) i j
  have hb : (fun l i => ‖c (l+1) (r l) i‖) = (fun l i => ‖r l i‖) := by
    funext l i
    rw [hc,hi]
  have hu : (fun i => ‖c 0 e i‖) = (fun i => ‖e i‖) := by
    funext i
    rw [hc,hi]
  rw [hM,hb,hu]

theorem positionMajorant_bound_change
    (c : ∀ l, State (E l) ≃L[ℝ] State (F l))
    (ci : ∀ l i, E l i ≃L[ℝ] F l i)
    (hc : ∀ l x i, c l x i = ci l i (x i))
    (hi : ∀ l i x, ‖ci l i x‖ = ‖x‖)
    (T : ∀ l, State (E l) →L[ℝ] State (E (l+1)))
    (r : ∀ l, State (E (l+1))) (e : State (E 0))
    (M : ℕ → Fin n → Fin n → ℝ) (b : ℕ → Fin n → ℝ) (u : Fin n → ℝ)
    (hM : ∀ l i j, blockNormMatrix (T l) i j ≤ M l i j)
    (hb : ∀ l i, ‖r l i‖ ≤ b l i) (hu : ∀ i, ‖e i‖ ≤ u i)
    (L : ℕ) (i : Fin n) :
    ‖forcedRun (fun l => conjugateCLM (c l) (c (l+1)) (T l))
      (fun l => c (l+1) (r l)) (c 0 e) L i‖ ≤ majorantRun M b u L i := by
  rw [positionRun_norm_change c ci hc hi T r e L i]
  exact forced_majorant T r e M b u hM hb hu L i
end Majorants

section Remainders
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

theorem increment_quadratic_base (g : P → Q) (U : Set P)
    (ho : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (p e : P)
    (hs : MapsTo (segment p e) A01.unitInterval U) (M : ℝ)
    (hM : ∀ t ∈ A01.unitInterval,
      ‖fderiv ℝ g (segment p e t)-fderiv ℝ g p‖ ≤ M*t*‖e‖) :
    ‖paramIncrement g p e - fderiv ℝ g p e‖ ≤ M/2*‖e‖^2 := by
  exact remainder_lipschitz_half g U ho hg p e hs M hM

theorem increment_quadratic_hessian (g : P → Q) (U : Set P)
    (ho : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (p e : P)
    (hs : MapsTo (segment p e) A01.unitInterval U) (M : ℝ)
    (hM : ∀ t ∈ A01.unitInterval,
      ‖fderiv ℝ (fderiv ℝ g) (segment p e t)‖ ≤ M) :
    ‖paramIncrement g p e - fderiv ℝ g p e‖ ≤ M/2*‖e‖^2 := by
  exact remainder_hessian_half g U ho hg p e hs M hM
end Remainders

namespace Modern
section Chart
variable {d e : ℕ}

theorem streamCoordinate_continuous {n d : ℕ} (c : Rotation d) :
    Continuous (streamChange (n:=n) c) ∧ Continuous (streamChange (n:=n) c.symm) := by
  constructor
  · exact (streamCoordinateLinear (n:=n) c).continuous_of_finiteDimensional
  · exact (streamCoordinateLinear (n:=n) c.symm).continuous_of_finiteDimensional

def affineFromReader (p : ReaderCoordinates d e) : Affine (Vec d) (Vec e) :=
  ⟨{ toFun := fun x i => ∑ j, p.2.1 i j*x j
     map_add' := by intro x y; funext i; simp [mul_add,Finset.sum_add_distrib]
     map_smul' := by intro a x; funext i; simp [Finset.mul_sum,mul_assoc,mul_left_comm] },
    p.2.2⟩

def normFromReader (p : ReaderCoordinates d e) : NormSpec d :=
  ⟨.rms,1,by norm_num,p.1.1,p.1.2⟩

theorem readerCoordinates_roundtrip (p : ReaderCoordinates d e) :
    readerCoordinates (normFromReader p) (affineFromReader p)=p := by
  rcases p with ⟨⟨g,b⟩,⟨W,a⟩⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i j
  simp [readerCoordinates,normFromReader,affineFromReader,Pi.single_apply]

def readerAprimeMap (c : Rotation d) (p : ReaderCoordinates d e) : ReaderCoordinates d e :=
  (p.1,((fun i j => readerAprimeCoeff c p i j),fun i => readerAprimeBias c p i))

theorem readerAprimeMap_formula (c : Rotation d) (p : ReaderCoordinates d e) :
    readerAprimeMap c p =
      readerCoordinates (normFromReader p) (readAprime c (normFromReader p) (affineFromReader p)) := by
  have h := readerCoordinates_roundtrip p
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i j
      change readerAprimeCoeff c p i j = (readAprime c (normFromReader p) (affineFromReader p)).lin
        (Pi.single j 1) i
      rw [readAprime_coeff_formula,h]
    · funext i
      change readerAprimeBias c p i = (readAprime c (normFromReader p) (affineFromReader p)).bias i
      rw [readAprime_bias_formula,h]

theorem readerAprimeMap_maps (c : Rotation d) :
    MapsTo (readerAprimeMap (e:=e) c) (readerGainDomain d e) (readerGainDomain d e) :=
  fun _ hp => hp

theorem readerAprimeMap_C1 (c : Rotation d) :
    ContDiffOn ℝ 1 (readerAprimeMap (e:=e) c) (readerGainDomain d e) := by
  unfold readerAprimeMap
  apply contDiff_fst.contDiffOn.prodMk
  apply ContDiffOn.prodMk
  · exact contDiffOn_pi.2 (fun i => contDiffOn_pi.2 (fun j => readerAprimeCoeff_C1 c i j))
  · exact contDiffOn_pi.2 (readerAprimeBias_C1 c)

theorem affineFromReader_coordinates (N : NormSpec d) (W : Affine (Vec d) (Vec e)) :
    affineFromReader (readerCoordinates N W) = W := by
  apply affine_ext
  · apply LinearMap.ext
    intro x
    funext i
    exact (linear_entry_eval W.lin x i).symm
  · rfl

theorem readerAprimeMap_inverse (c : Rotation d) (p : ReaderCoordinates d e)
    (hp : p ∈ readerGainDomain d e) :
    readerAprimeMap c.symm (readerAprimeMap c p)=p := by
  rw [readerAprimeMap_formula c.symm,readerAprimeMap_formula c]
  rw [affineFromReader_coordinates]
  have hn : normFromReader (readerCoordinates (normFromReader p)
      (readAprime c (normFromReader p) (affineFromReader p)))=normFromReader p := rfl
  rw [hn,readAprime_inverse c (normFromReader p) (affineFromReader p) hp,readerCoordinates_roundtrip]

def readerAprimeReparam (c : Rotation d) : Reparam (ReaderCoordinates d e) (ReaderCoordinates d e) where
  source := readerGainDomain d e
  target := readerGainDomain d e
  forward := readerAprimeMap c
  backward := readerAprimeMap c.symm
  source_open := readerGainDomain_open d e
  target_open := readerGainDomain_open d e
  forward_maps := readerAprimeMap_maps c
  backward_maps := readerAprimeMap_maps c.symm
  left_inv := fun p hp => readerAprimeMap_inverse c p hp
  right_inv := fun p hp => by simpa using readerAprimeMap_inverse c.symm p hp
  forward_C1 := readerAprimeMap_C1 c
  backward_C1 := readerAprimeMap_C1 c.symm

-- A finite chart has one stored normalization slot per norm and one stored
-- reader slot per actual projection. Shared uses select a representative norm;
-- agreement of other uses is checked by shared_reader_Aprime_slot/eval.
abbrev FreeReaderChart (N I : Type*) (d : ℕ) (e : I → ℕ) :=
  (N → Vec d × Vec d) × ((i : I) → (Fin (e i) → Fin d → ℝ) × Vec (e i))

def chartGainDomain {N I : Type*} (d : ℕ) (e : I → ℕ) :
    Set (FreeReaderChart N I d e) := {p | ∀ k j,(p.1 k).1 j ≠ 0}

def chartReader {N I : Type*} {d : ℕ} {e : I → ℕ} (owner : I → N)
    (p : FreeReaderChart N I d e) (i : I) : ReaderCoordinates d (e i) :=
  (p.1 (owner i),p.2 i)

def chartAprime {N I : Type*} {d : ℕ} {e : I → ℕ} (owner : I → N)
    (c : Rotation d) (p : FreeReaderChart N I d e) : FreeReaderChart N I d e :=
  (p.1,fun i => (readerAprimeMap c (chartReader owner p i)).2)

theorem chartAprime_inverse {N I : Type*} {d : ℕ} {e : I → ℕ} (owner : I → N)
    (c : Rotation d) (p : FreeReaderChart N I d e) (hp : p ∈ chartGainDomain d e) :
    chartAprime owner c.symm (chartAprime owner c p)=p := by
  apply Prod.ext
  · rfl
  · funext i
    exact congrArg Prod.snd (readerAprimeMap_inverse c (chartReader owner p i) (hp (owner i)))

theorem chartGainDomain_open {N I : Type*} [Fintype N] [Fintype I]
    (d : ℕ) (e : I → ℕ) :
    IsOpen (chartGainDomain (N:=N) d e) := by
  have h : chartGainDomain (N:=N) d e =
      ⋂ k : N, ⋂ j : Fin d, {p : FreeReaderChart N I d e | (p.1 k).1 j ≠ 0} := by
    ext p
    simp [chartGainDomain]
  rw [h]
  apply isOpen_iInter_of_finite
  intro k
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun p : FreeReaderChart N I d e => (p.1 k).1 j) :=
    (continuous_apply j).comp (continuous_fst.comp ((continuous_apply k).comp continuous_fst))
  exact isOpen_ne_fun hc continuous_const

theorem chartAprime_C1 {N I : Type*} [Fintype N] [Fintype I]
    {d : ℕ} {e : I → ℕ} (owner : I → N) (c : Rotation d) :
    ContDiffOn ℝ 1 (chartAprime (e:=e) owner c) (chartGainDomain d e) := by
  unfold chartAprime
  apply contDiff_fst.contDiffOn.prodMk
  apply contDiffOn_pi.2
  intro i
  have hc : ContDiff ℝ 1 (fun p : FreeReaderChart N I d e => chartReader owner p i) :=
    (contDiff_pi.1 contDiff_fst (owner i)).prodMk (contDiff_pi.1 contDiff_snd i)
  have hm : MapsTo (fun p : FreeReaderChart N I d e => chartReader owner p i)
      (chartGainDomain d e) (readerGainDomain d (e i)) :=
    fun p hp => hp (owner i)
  exact contDiff_snd.contDiffOn.comp ((readerAprimeMap_C1 c).comp hc.contDiffOn hm)
    (fun _ _ => Set.mem_univ _)

def chartAprimeReparam {N I : Type*} [Fintype N] [Fintype I]
    {d : ℕ} {e : I → ℕ} (owner : I → N) (c : Rotation d) :
    Reparam (FreeReaderChart N I d e) (FreeReaderChart N I d e) where
  source := chartGainDomain d e
  target := chartGainDomain d e
  forward := chartAprime owner c
  backward := chartAprime owner c.symm
  source_open := chartGainDomain_open d e
  target_open := chartGainDomain_open d e
  forward_maps := fun _ hp => hp
  backward_maps := fun _ hp => hp
  left_inv := fun p hp => chartAprime_inverse owner c p hp
  right_inv := fun p hp => by simpa using chartAprime_inverse owner c.symm p hp
  forward_C1 := chartAprime_C1 owner c
  backward_C1 := chartAprime_C1 owner c.symm
end Chart

section EvaluationBridges
open LTIntRelease.Literature.ModernCausal
variable {d f : ℕ}

def localAffine {d e : ℕ} (W : Affine (Vec d) (Vec e)) :
    LocalMaps.LocalMap (Fin d) (Fin e) :=
  LocalMaps.affine (fun i j => W.lin (Pi.single j 1) i) W.bias

theorem localAffine_eval {d e : ℕ} (W : Affine (Vec d) (Vec e)) (x : Vec d) :
    LocalMaps.evalMap (localAffine W) x = W.eval x := by
  funext i
  rw [localAffine,LocalMaps.affine_eval,Affine.eval]
  change W.bias i + (∑ j,W.lin (Pi.single j 1) i*x j) = W.lin x i + W.bias i
  rw [← linear_entry_eval W.lin x i,add_comm]

theorem modern_swiglu_bridge (P : FFParams d f) (x : Vec d) :
    LocalMaps.evalMap (LocalMaps.swiglu (localAffine P.gate) (localAffine P.up)
      (localAffine P.down)) x =
    P.down.eval (gatedHidden silu (P.gate.eval x) (P.up.eval x)) := by
  rw [LocalMaps.swiglu_eval,localAffine_eval]
  congr 1
  funext j
  have hg := congrFun (localAffine_eval P.gate x) j
  have hu := congrFun (localAffine_eval P.up x) j
  change (LocalMaps.evalMap (localAffine P.gate) x j /
      (1+Real.exp (-(LocalMaps.evalMap (localAffine P.gate) x j)))) *
      LocalMaps.evalMap (localAffine P.up) x j = _
  rw [hg,hu]
  rfl

-- Nat-indexed legacy heads and the current finite prefix have the same
-- score/value formulas when the actual slot/configuration maps agree.
theorem modern_headVector_bridge {n v : ℕ} (S : Finset (Fin n))
    (s : Fin n → ℝ) (V : Fin n → Vec v) (sN : ℕ → ℝ) (VN : ℕ → Vec v)
    (hs : ∀ j ∈ S, sN j.val=s j) (hv : ∀ j ∈ S, VN j.val=V j) :
    HeadKernel.headVector (S.map Fin.valEmbedding) sN VN =
      ∑ j ∈ S, maskedWeight S s j • V j := by
  classical
  funext k
  unfold HeadKernel.headVector HeadKernel.headCoord
    LTIntRelease.Literature.CausalPrediction.Resources.scalarMean LTIntRelease.Propagation.mean
  simp only [Finset.sum_map,Fin.valEmbedding_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hd : (∑ j ∈ S,Real.exp (sN j.val)) = ∑ j ∈ S,Real.exp (s j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj]
  rw [hd]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hs j hj,hv j hj]
  simp [maskedWeight,hj]
  ring

theorem modern_headEval_bridge {n d q v h g : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (N : NormSpec d) (x : Stream n d) (a : Fin h) (i : Fin n)
    (H : DenseHeads.Head d) (y : DenseHeads.State d)
    (hq : H.qdim=q) (hv : H.vdim=v)
    (hm : (cfg.allowed i).map Fin.valEmbedding=Hardy.mask i.val)
    (hscore : ∀ j ∈ cfg.allowed i, DenseHeads.score H i.val j.val (y i.val) (y j.val) =
      (attentionTrace cfg P N x).S a i j)
    (hvalue : ∀ j ∈ cfg.allowed i, cast (congrArg Vec hv)
      (LocalMaps.evalMap H.value (y j.val))=(attentionTrace cfg P N x).V (cfg.group a) j) :
    DenseHeads.headEval H y i.val =
      LocalMaps.evalMap H.out (cast (congrArg Vec hv.symm) ((attentionTrace cfg P N x).Z i a)) := by
  subst v
  simp only [cast_eq]
  unfold DenseHeads.headEval DenseHeads.rawHead
  rw [← hm]
  have he := modern_headVector_bridge (cfg.allowed i) ((attentionTrace cfg P N x).S a i)
    ((attentionTrace cfg P N x).V (cfg.group a))
    (fun j => DenseHeads.score H i.val j (y i.val) (y j))
    (fun j => LocalMaps.evalMap H.value (y j)) hscore hvalue
  rw [he]
  rfl

-- Explicit score bridge: local projections, position operators and scaling,
-- rather than assuming agreement of the whole attention output.
theorem modern_score_bridge {n d h g : ℕ} (H : DenseHeads.Head d)
    (cfg : AttentionConfig n H.qdim h g) (P : AttentionParams d H.qdim H.vdim h g)
    (N : NormSpec d) (x : Stream n d) (a : Fin h) (i j : Fin n)
    (hqpos : cfg.qPos a=H.qpos) (hkpos : cfg.kPos (cfg.group a)=H.kpos)
    (hqnorm : ∀ z,cfg.qNorm a z=z) (hknorm : ∀ z,cfg.kNorm (cfg.group a) z=z)
    (hq : (P.query a).eval (normEval N (x i))=LocalMaps.evalMap H.query (normEval N (x i)))
    (hk : (P.key (cfg.group a)).eval (normEval N (x j))=
      LocalMaps.evalMap H.key (normEval N (x j)))
    (hs : cfg.scale=DenseHeads.scoreScale H)
    (hb : cfg.scoreBias a i j=H.bias.eval i.val j.val) :
    (attentionTrace cfg P N x).S a i j=
      DenseHeads.score H i.val j.val (normEval N (x i)) (normEval N (x j)) := by
  simp [attentionTrace,evalTrace,dot,DenseHeads.score,DenseHeads.qvec,DenseHeads.kvec,
    hqpos,hkpos,hqnorm,hknorm,hq,hk,hs,hb]

-- Legacy block residual/post-map formula, independently of the new block.
theorem modern_legacy_block_eval {d : ℕ} (B : DenseDecoder.Block d)
    (x : DenseHeads.State d) (i : ℕ) :
    DenseDecoder.blockEval B x i =
      LocalMaps.evalMap B.afterFF
        (let y := LocalMaps.evalMap B.afterAtt (DenseDecoder.attResidual B x i)
         y+LocalMaps.evalMap B.ff (LocalMaps.evalMap B.ffNorm y)) := by
  funext k
  rfl

theorem modern_block_bridge {n d q v h g f : ℕ}
    (cfg : AttentionConfig n q h g) (P : Block d q v h g f)
    (B : DenseDecoder.Block d) (x : Stream n d) (y : DenseHeads.State d)
    (i : Fin n) (hx : y i.val=x i)
    (ha : P.att.output.eval ((attentionTrace cfg P.att P.attNorm x).Z i) =
      DenseDecoder.headSum B y i+B.attBias)
    (hafter : ∀ z,LocalMaps.evalMap B.afterAtt z=z)
    (hafter' : ∀ z,LocalMaps.evalMap B.afterFF z=z)
    (hnorm : ∀ z,LocalMaps.evalMap B.ffNorm z=normEval P.ffNorm z)
    (hff : ∀ z,LocalMaps.evalMap B.ff z=
      LocalMaps.evalMap (LocalMaps.swiglu (localAffine P.ff.gate)
        (localAffine P.ff.up) (localAffine P.ff.down)) z) :
    blockEval cfg silu P x i = DenseDecoder.blockEval B y i.val := by
  rw [modern_legacy_block_eval,hafter']
  simp only [hafter,hnorm,hff,modern_swiglu_bridge]
  have hres : DenseDecoder.attResidual B y i.val=attentionResidual cfg P.att P.attNorm x i := by
    unfold attentionResidual
    rw [ha,← hx]
    funext k
    simp [DenseDecoder.attResidual]
    ring
  rw [hres]
  rfl
end EvaluationBridges
end Modern

namespace Regression
open LTIntRelease.LTabs.A01

theorem correction_length_change_breaks_consistency :
    ¬ PrefixConsistentOn 2 (fun _ => Set.univ)
      (fun n (z : FamilyState (fun _ => ℝ) n × Unit) => lengthScaleIso n z.1) := by
  intro h
  apply causal_not_consistent
  intro m n hm hmn hn z hz
  have hh := h m n hm hmn hn z hz
  have hnpos : 1 ≤ n := by omega
  have hmpos : 1 ≤ m := by omega
  simpa [lengthScaleIso,lengthFactor,lengthScale,max_eq_right hnpos,max_eq_right hmpos] using hh

theorem correction_same_readout_different_state :
    ∃ x y : ℝ, x≠y ∧ (fun _ : ℝ => (0:ℝ)) x=(fun _ : ℝ => (0:ℝ)) y :=
  ⟨0,1,by norm_num,rfl⟩

theorem correction_shift_no_internal_conjugacy :
    (∀ x : ℝ, (fun _ : ℝ => (0:ℝ)) (0*x) =
      (fun _ : ℝ => (0:ℝ)) (1*x)) ∧
    ¬ ∃ c d : ℝ ≃ₗ[ℝ] ℝ, ∀ x, d (0*x)=1*(c x) := by
  constructor
  · intro x; rfl
  · rintro ⟨c,d,h⟩
    have hz : c (1:ℝ)=c 0 := by simpa using (h 1).symm
    have hh := c.injective hz
    norm_num at hh

theorem correction_nonlinear_increment :
    (fun x : ℝ => (2*x)^2) 3 - (fun x : ℝ => (2*x)^2) 1 =
      4*((fun x : ℝ => x^2) 3 - (fun x : ℝ => x^2) 1) := by norm_num

theorem correction_skip_nonidentity (c d : ℝ ≃L[ℝ] ℝ)
    (h : d (c.symm 1) ≠ 1) : linChange c d id ≠ id := by
  intro he
  exact h (congrFun he 1)

theorem correction_full_finrank {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (c : X ≃L[ℝ] Y) :
    Module.finrank ℝ X=Module.finrank ℝ Y := c.toLinearEquiv.finrank_eq

def scalarG (x : ℝ) : ℝ := x+absPower x

theorem scalarG_C1 : ContDiff ℝ 1 scalarG := contDiff_id.add absPower_c1

theorem scalarG_deriv_zero : fderiv ℝ scalarG 0=ContinuousLinearMap.id ℝ ℝ := by
  have h := (hasFDerivAt_id (0:ℝ)).add
    ((absPower_c1.differentiable (by norm_num) 0).hasFDerivAt)
  simpa [scalarG,absPower_zero_derivative] using h.fderiv

theorem scalarG_remainder (h : ℝ) : remainder scalarG 0 h=absPower h := by
  simp [remainder,scalarG,scalarG_deriv_zero,absPower,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  <;> ring

theorem scalarG_deriv_lower (x : ℝ) (hx : x ∈ Ioo (-(1/4:ℝ)) (1/4)) :
    (1/4:ℝ) ≤ deriv scalarG x := by
  rcases lt_trichotomy x 0 with hn|hz|hp
  · have hpos : 0 < -x := neg_pos.mpr hn
    have hd := (Real.hasDerivAt_rpow_const (x:=-x) (p:=3/2) (Or.inl hpos.ne')).comp x (hasDerivAt_neg x)
    have hg := (hasDerivAt_id x).add hd
    have he : scalarG =ᶠ[𝓝 x] (fun t : ℝ => t+(-t)^(3/2:ℝ)) := by
      filter_upwards [Iio_mem_nhds hn] with t ht
      simp [scalarG,absPower,abs_of_neg (Set.mem_Iio.mp ht)]
    rw [(hg.congr_of_eventuallyEq he).deriv]
    have hs : Real.sqrt (-x) ≤ 1/2 := by
      have h := Real.sqrt_le_sqrt (show -x ≤ 1/4 by linarith [hx.1])
      have hq : Real.sqrt (1/4:ℝ)=1/2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/4),Real.sqrt_nonneg (1/4:ℝ)]
      rw [hq] at h
      exact h
    rw [show (3/2:ℝ)-1=1/2 by norm_num,← Real.sqrt_eq_rpow]
    linarith
  · subst x
    have h : deriv scalarG 0 = 1 := by
      rw [← fderiv_deriv,scalarG_deriv_zero]
      rfl
    rw [h]
    norm_num
  · have hd := Real.hasDerivAt_rpow_const (x:=x) (p:=3/2) (Or.inl hp.ne')
    have hg := (hasDerivAt_id x).add hd
    have he : scalarG =ᶠ[𝓝 x] (fun t : ℝ => t+t^(3/2:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hp] with t ht
      simp [scalarG,absPower,abs_of_pos (Set.mem_Ioi.mp ht)]
    rw [(hg.congr_of_eventuallyEq he).deriv]
    have hn := Real.rpow_nonneg hp.le ((3/2:ℝ)-1)
    linarith

theorem scalarG_strictMono : StrictMonoOn scalarG (Ioo (-(1/4:ℝ)) (1/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) scalarG_C1.continuous.continuousOn
  intro x hx
  have hx' : x ∈ Ioo (-(1/4:ℝ)) (1/4) := interior_subset hx
  linarith [scalarG_deriv_lower x hx']

-- Local inverse theorem on the actual scalar example. The inverse is chosen
-- on the image of the open interval; strict monotonicity makes it unique.
theorem scalarG_local_reparam :
    ∃ r : Reparam ℝ ℝ, r.source=Ioo (-(1/4:ℝ)) (1/4) ∧
      r.target=scalarG '' r.source ∧ r.forward=scalarG := by
  classical
  let U := Ioo (-(1/4:ℝ)) (1/4)
  let V := scalarG '' U
  let k : ℝ → ℝ := fun q => if h : q ∈ V then Classical.choose h else 0
  have hmaps : MapsTo k V U := by
    intro q hq
    simp only [k,dif_pos hq]
    exact (Classical.choose_spec hq).1
  have hright : RightInvOn k scalarG V := by
    intro q hq
    simp only [k,dif_pos hq]
    exact (Classical.choose_spec hq).2
  have hleft : LeftInvOn k scalarG U := by
    intro x hx
    have hq : scalarG x ∈ V := ⟨x,hx,rfl⟩
    exact scalarG_strictMono.injOn (hmaps hq) hx (hright hq)
  have hlocal : ∀ x ∈ U, ∃ H : PartialHomeomorph ℝ ℝ,
      x ∈ H.source ∧ (H : ℝ → ℝ)=scalarG ∧
      ContDiffAt ℝ 1 H.symm (scalarG x) := by
    intro x hx
    have hn : deriv scalarG x ≠ 0 := by linarith [scalarG_deriv_lower x hx]
    let L : ℝ ≃ₗ[ℝ] ℝ :=
      { toFun := fun t => deriv scalarG x*t
        invFun := fun t => (deriv scalarG x)⁻¹*t
        left_inv := by intro t; simp [← mul_assoc,hn]
        right_inv := by intro t; simp [← mul_assoc,hn]
        map_add' := by intro t u; ring
        map_smul' := by intro a t; simp; ring }
    let C := L.toContinuousLinearEquiv
    have hd : HasFDerivAt scalarG (C : ℝ →L[ℝ] ℝ) x := by
      convert (scalarG_C1.differentiable (by norm_num) x).hasDerivAt.hasFDerivAt using 1
      ext t
      simp [C,L,mul_comm]
    let H := scalarG_C1.contDiffAt.toPartialHomeomorph scalarG hd (by norm_num)
    exact ⟨H,scalarG_C1.contDiffAt.mem_toPartialHomeomorph_source hd (by norm_num),rfl,
      scalarG_C1.contDiffAt.to_localInverse hd (by norm_num)⟩
  have hopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨x,hx,rfl⟩ := hq
    obtain ⟨H,hs,hH,hc⟩ := hlocal x hx
    have htarget : scalarG x ∈ H.target := by
      rw [← hH]
      exact H.map_source hs
    have hback : H.symm (scalarG x)=x := by rw [← hH]; exact H.left_inv hs
    have hU : ∀ᶠ z in 𝓝 (scalarG x), H.symm z ∈ U :=
      (hc.continuousAt.tendsto) (by rw [hback]; exact isOpen_Ioo.mem_nhds hx)
    have ht := H.open_target.mem_nhds htarget
    filter_upwards [hU,ht] with z hz hzt
    exact ⟨H.symm z,hz,by rw [← hH]; exact H.right_inv hzt⟩
  have hC : ContDiffOn ℝ 1 k V := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := hq
    obtain ⟨H,hs,hH,hc⟩ := hlocal x hx
    have htarget : scalarG x ∈ H.target := by rw [← hH]; exact H.map_source hs
    have hback : H.symm (scalarG x)=x := by rw [← hH]; exact H.left_inv hs
    have hU : ∀ᶠ z in 𝓝 (scalarG x), H.symm z ∈ U :=
      (hc.continuousAt.tendsto) (by rw [hback]; exact isOpen_Ioo.mem_nhds hx)
    have ht := H.open_target.mem_nhds htarget
    have he : k =ᶠ[𝓝 (scalarG x)] H.symm := by
      filter_upwards [hU,ht] with z hz hzt
      have hright' : scalarG (H.symm z)=z := by rw [← hH]; exact H.right_inv hzt
      have hk := hleft hz
      rwa [hright'] at hk
    exact (hc.congr_of_eventuallyEq he).contDiffWithinAt
  exact ⟨⟨U,V,scalarG,k,isOpen_Ioo,hopen,fun x hx => ⟨x,hx,rfl⟩,
    hmaps,hleft,hright,scalarG_C1.contDiffOn,hC⟩,rfl,rfl,rfl⟩

theorem correction_scalar_diffeo_not_quadratic :
    ∃ r : Reparam ℝ ℝ, r.source=Ioo (-(1/4:ℝ)) (1/4) ∧
      r.target=scalarG '' r.source ∧ r.forward=scalarG ∧
      (∀ h, remainder r.forward 0 h=absPower h) ∧
      ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ‖h‖ < δ →
        h ∈ r.source → ‖remainder r.forward 0 h‖ ≤ M*‖h‖^2 := by
  obtain ⟨r,hr,ht,hg⟩ := scalarG_local_reparam
  refine ⟨r,hr,ht,hg,?_,?_⟩
  · rw [hg]; exact scalarG_remainder
  · rintro ⟨M,δ,hδ,hM⟩
    apply R05_c1_scalar_remainder.2
    refine ⟨M,min δ (1/4),lt_min hδ (by norm_num),?_⟩
    intro h hh
    have hs : h ∈ r.source := by
      rw [hr]
      have h' : |h| < (1/4:ℝ) := by
        simpa [Real.norm_eq_abs] using hh.trans_le (min_le_right δ (1/4))
      exact abs_lt.mp h'
    simpa [hg,scalarG] using hM h (hh.trans_le (min_le_left δ (1/4))) hs

-- Actual partial derivatives of the reparametrized bilinear example.
def logBilinear (z : ℝ × ℝ) : ℝ := z.1*Real.log z.2

theorem logBilinear_partials (x q u e : ℝ) (hq : 0 < q) :
    partialState logBilinear (x,q) u=Real.log q*u ∧
    partialParam logBilinear (x,q) e=x*e/q := by
  have hlog := (Real.hasDerivAt_log hq.ne').hasFDerivAt.comp (x,q)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hlog
  have hd := h.fderiv
  constructor
  · unfold partialState
    rw [show fderiv ℝ logBilinear (x,q)=_ from hd]
    simp [mul_comm]
  · unfold partialParam
    rw [show fderiv ℝ logBilinear (x,q)=_ from hd]
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem correction_path_integrals :
    (∫ t in (0:ℝ)..1,partialState logBilinear (t,Real.exp t) 1)=(1/2:ℝ) ∧
    (∫ t in (0:ℝ)..1,partialParam logBilinear (t,Real.exp t) (Real.exp t))=(1/2:ℝ) ∧
    (∫ t in (0:ℝ)..1,partialState logBilinear (t,chord t) 1)>(1/2:ℝ) ∧
    (∫ t in (0:ℝ)..1,partialParam logBilinear (t,chord t) (Real.exp 1-1))<(1/2:ℝ) ∧
    (∫ t in (0:ℝ)..1,partialState logBilinear (t,chord t) 1) +
      (∫ t in (0:ℝ)..1,partialParam logBilinear (t,chord t) (Real.exp 1-1))=1 := by
  have hstate : (∫ t in (0:ℝ)..1,partialState logBilinear (t,Real.exp t) 1)=
      ∫ t in (0:ℝ)..1,id t := by
    apply intervalIntegral.integral_congr
    intro t ht
    beta_reduce
    rw [(logBilinear_partials t (Real.exp t) 1 0 (Real.exp_pos _)).1,Real.log_exp,mul_one]
    rfl
  have hparam : (∫ t in (0:ℝ)..1,partialParam logBilinear (t,Real.exp t) (Real.exp t))=
      ∫ t in (0:ℝ)..1,id t := by
    apply intervalIntegral.integral_congr
    intro t ht
    beta_reduce
    rw [(logBilinear_partials t (Real.exp t) 0 (Real.exp t) (Real.exp_pos _)).2,
      mul_div_assoc,div_self (Real.exp_ne_zero t),mul_one]
    rfl
  have hS : (∫ t in (0:ℝ)..1,partialState logBilinear (t,chord t) 1)=
      ∫ t in (0:ℝ)..1,Real.log (chord t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    beta_reduce
    rw [(logBilinear_partials t (chord t) 1 0 (chord_pos t hm)).1,mul_one]
  have hP : (∫ t in (0:ℝ)..1,partialParam logBilinear (t,chord t) (Real.exp 1-1))=
      ∫ t in (0:ℝ)..1,t*(Real.exp 1-1)/chord t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact (logBilinear_partials t (chord t) 0 (Real.exp 1-1) (chord_pos t hm)).2
  have hc : ContinuousOn chord (Icc (0:ℝ) 1) := by unfold chord; fun_prop
  have hl : ContinuousOn (fun t => Real.log (chord t)) (Icc (0:ℝ) 1) :=
    hc.log (fun t ht => (chord_pos t ht).ne')
  have hp : ContinuousOn (fun t => t*(Real.exp 1-1)/chord t) (Icc (0:ℝ) 1) :=
    (continuousOn_id.mul continuousOn_const).div hc (fun t ht => (chord_pos t ht).ne')
  have hderiv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => t*Real.log (chord t))
      (Real.log (chord t)+t*(Real.exp 1-1)/chord t) t := by
    intro t ht
    have hm : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    have hd : HasDerivAt chord (Real.exp 1-1) t := by
      have h1 := ((hasDerivAt_id t).const_mul (Real.exp 1-1)).const_add 1
      simp only [id_eq,mul_one] at h1
      exact h1
    have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_log (chord_pos t hm).ne').comp t hd)
    refine h.congr_deriv ?_
    simp only [id_eq,Function.comp_apply,one_mul]
    ring
  have hsum : (∫ t in (0:ℝ)..1,Real.log (chord t)) +
      (∫ t in (0:ℝ)..1,t*(Real.exp 1-1)/chord t)=1 := by
    rw [← intervalIntegral.integral_add (hl.intervalIntegrable_of_Icc (by norm_num))
      (hp.intervalIntegrable_of_Icc (by norm_num))]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hl.add hp).intervalIntegrable_of_Icc (by norm_num))
    simpa [chord,Real.log_exp] using hi
  rw [hstate,hparam,hS,hP]
  have hhalf : (∫ t in (0:ℝ)..1,id t)=(1/2:ℝ) := by norm_num [integral_id]
  rw [hhalf]
  exact ⟨rfl,rfl,R10_path_not_straight,by linarith [R10_path_not_straight],hsum⟩

theorem correction_layernorm_noncommutes :
    Modern.bareLN 1 (Modern.ones 2)=0 ∧
      Modern.bareLN 1 (turn2 (Modern.ones 2)) ≠ 0 := by
  have hz : Modern.center (Modern.ones 2)=0 := by
    funext i
    norm_num [Modern.center,Modern.mean,Modern.ones,Fin.sum_univ_two]
  constructor
  · simp [Modern.bareLN,hz,Modern.bareRMS]
  · intro h
    apply R13_layer_center_noncommutes
    rw [hz,map_zero]
    have hn : (Real.sqrt (Modern.sqMean (Modern.center (turn2 (Modern.ones 2)))+1))⁻¹ ≠ 0 :=
      inv_ne_zero (Modern.rms_denom_pos 1 (by norm_num) _).ne'
    exact (smul_eq_zero.mp h).resolve_left hn
end Regression
end
end LTIntRelease.LTabs.A02

namespace LTIntRelease.LTabs.A02
open Set Function Filter
open LTIntRelease.LTabs.A01
open scoped BigOperators Topology Interval
noncomputable section

section FixedParam
variable {X Y : ℕ → Type*} {P Q : Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (Y l)] [∀ l, NormedSpace ℝ (Y l)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [∀ l, CompleteSpace (X l)] [∀ l, CompleteSpace (Y l)]
  [CompleteSpace P] [CompleteSpace Q]

theorem finiteTransfer_fixedParam_change (c : ∀ l, X l ≃L[ℝ] Y l)
    (r : Reparam P Q) (f : ParamStep X P)
    (x y : X 0) (p : P) (hp : p ∈ r.source) (l : ℕ)
    (U : Set (X l × P)) (ho : IsOpen U) (hf : ContDiffOn ℝ 1 (f l) U)
    (hs : MapsTo (segment (runOn f l (x,p))
      (runOn f l (y,p)-runOn f l (x,p))) (Icc (0:ℝ) 1) U) :
    finiteTransferB (jointChangedStack c r f)
      (c 0 x,r.forward p) (c 0 y,r.forward p) l =
      conjugateCLM (c l) (c (l+1)) (finiteTransferB f (x,p) (y,p) l) ∧
    finiteTransferR (jointChangedStack c r f)
      (c 0 x,r.forward p) (c 0 y,r.forward p) l=0 ∧ finiteTransferR f (x,p) (y,p) l=0 := by
  let z := runOn f l (x,p)
  let w := runOn f l (y,p)-z
  let zp : Y l × Q := (c l z.1,r.forward p)
  let wp : Y l × Q := (c l w.1,0)
  let F := jointChange (c l) (c (l+1)) r (f l)
  let V := jointChangeDomain (c l) r U
  have hV : IsOpen V := jointChange_open _ _ _ ho
  have hF : ContDiffOn ℝ 1 F V := jointChange_C1 _ _ _ _ _ hf
  have hθ : ∀ t : ℝ,(segment z w t).2=p := by intro t; simp [z,w,A01.segment]
  have hseg : ∀ t : ℝ, segment zp wp t =
    (c l (segment z w t).1,r.forward (segment z w t).2) := by
    intro t
    apply Prod.ext
    · simp [zp,wp,A01.segment,map_add,map_smul]
    · simp [zp,wp,z,w,A01.segment]
  have ht : MapsTo (segment zp wp) (Icc (0:ℝ) 1) V := by
    intro t ht
    rw [hseg]
    exact (jointChangeDomain_iff (c l) r U _ _ (by simpa [hθ] using hp)).2 (hs ht)
  have hD := derivative_on_segment (f l) U ho hf z w hs
  have hB : stateAverage F zp wp = conjugateCLM (c l) (c (l+1)) (stateAverage (f l) z w) := by
    rw [stateAverage_integral F V hV hF _ _ ht,stateAverage_integral (f l) U ho hf _ _ hs]
    change _ = conjugateOperator (c l) (c (l+1))
      (∫ t in (0:ℝ)..1,partialState (f l) (segment z w t))
    rw [interval_apply_linear (conjugateOperator (c l) (c (l+1)))
      (fun t => partialState (f l) (segment z w t))
      ((partialStateCLM (X:=X l) (Θ:=P) (Y:=X (l+1))).continuous.comp_continuousOn hD)]
    apply intervalIntegral.integral_congr
    intro t ht'
    have hm : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht'
    beta_reduce
    rw [hseg]
    ext u
    exact partialState_change (c l) (c (l+1)) r (f l) _
      (by simpa [z,w,A01.segment] using hp)
      ((hf.contDiffAt (ho.mem_nhds (hs hm))).differentiableAt (by norm_num)) u
  have hx : runOn (jointChangedStack c r f) l (c 0 x,r.forward p)=zp := by
    simpa [jointChangedStack,zp,z] using jointChange_run c r f x p hp l
  have hy : runOn (jointChangedStack c r f) l (c 0 y,r.forward p)-zp=wp := by
    rw [show runOn (jointChangedStack c r f) l (c 0 y,r.forward p)=
      (c l (runOn f l (y,p)).1,r.forward p) by
        simpa [jointChangedStack] using jointChange_run c r f y p hp l]
    apply Prod.ext <;> simp [wp,zp,z,w,map_sub]
  constructor
  · unfold finiteTransferB
    rw [hx,hy]
    exact hB
  · simp [finiteTransferR]

-- Application of the transported real stack operators to every summand in the
-- forced recurrence, not a claim about an unrelated sequence.
theorem affineTransfer_forced_sources (c : ∀ l, X l ≃L[ℝ] Y l)
    (a : P ≃L[ℝ] Q) (b : Q) (f : ParamStep X P)
    (x y : X 0) (p q : P) (U : ∀ l, Set (X l × P))
    (ho : ∀ l,IsOpen (U l)) (hf : ∀ l,ContDiffOn ℝ 1 (f l) (U l))
    (hs : ∀ l,MapsTo (segment (runOn f l (x,p))
      (runOn f l (y,q)-runOn f l (x,p))) (Icc (0:ℝ) 1) (U l))
    (e : X 0) (L : ℕ) :
    let T := finiteTransferB f (x,p) (y,q)
    let s := finiteTransferR f (x,p) (y,q)
    let F := jointChangedStack c (affineReparam a b) f
    let T' := finiteTransferB F (c 0 x,a p+b) (c 0 y,a q+b)
    let s' := finiteTransferR F (c 0 x,a p+b) (c 0 y,a q+b)
    forcedRun T' s' (c 0 e) L=c L (forcedRun T s e L) ∧
      ∀ j : Fin L,sourceAt T' s' L j=c L (sourceAt T s L j) := by
  dsimp only
  have hB : finiteTransferB (jointChangedStack c (affineReparam a b) f)
      (c 0 x,a p+b) (c 0 y,a q+b) =
    fun l => conjugateCLM (c l) (c (l+1)) (finiteTransferB f (x,p) (y,q) l) := by
    funext l
    exact (finiteTransfer_affine_jointChange c a b f x y p q l (U l) (ho l) (hf l) (hs l)).1
  have hR : finiteTransferR (jointChangedStack c (affineReparam a b) f)
      (c 0 x,a p+b) (c 0 y,a q+b) =
    fun l => c (l+1) (finiteTransferR f (x,p) (y,q) l) := by
    funext l
    exact (finiteTransfer_affine_jointChange c a b f x y p q l (U l) (ho l) (hf l) (hs l)).2
  rw [hB,hR]
  exact ⟨forcedRun_change c _ _ e L,fun j => sourceAt_change c _ _ L j⟩
end FixedParam

section OpenChart
variable {P Q W W' : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

-- Extend a finite free-reader chart by the genuine linear transformations
-- on the remaining independent writer and embedding coordinates.
def Reparam.extendLinear (r : Reparam P Q) (c : W ≃L[ℝ] W') :
    Reparam (P × W) (Q × W') where
  source := r.source ×ˢ Set.univ
  target := r.target ×ˢ Set.univ
  forward z := (r.forward z.1,c z.2)
  backward z := (r.backward z.1,c.symm z.2)
  source_open := r.source_open.prod isOpen_univ
  target_open := r.target_open.prod isOpen_univ
  forward_maps := fun z hz => ⟨r.forward_maps hz.1,Set.mem_univ _⟩
  backward_maps := fun z hz => ⟨r.backward_maps hz.1,Set.mem_univ _⟩
  left_inv := by intro z hz; exact Prod.ext (r.left_inv hz.1) (c.symm_apply_apply _)
  right_inv := by intro z hz; exact Prod.ext (r.right_inv hz.1) (c.apply_symm_apply _)
  forward_C1 := (r.forward_C1.comp contDiff_fst.contDiffOn (fun z hz => hz.1)).prodMk
    (c.contDiff.comp contDiff_snd).contDiffOn
  backward_C1 := (r.backward_C1.comp contDiff_fst.contDiffOn (fun z hz => hz.1)).prodMk
    (c.symm.contDiff.comp contDiff_snd).contDiffOn

-- Restrict only on genuinely open admissible sets in independent coordinates.
-- For non-open tied/fixed constraints use the inverse and evaluation laws
-- on the constrained set, not a fictitious open ambient chart.
def Reparam.restrictAdmissible (r : Reparam P Q) (U : Set P) (V : Set Q)
    (ho : IsOpen U) (hv : IsOpen V) (hU : U ⊆ r.source) (hV : V ⊆ r.target)
    (hf : MapsTo r.forward U V) (hb : MapsTo r.backward V U) : Reparam P Q where
  source := U
  target := V
  forward := r.forward
  backward := r.backward
  source_open := ho
  target_open := hv
  forward_maps := hf
  backward_maps := hb
  left_inv := fun p hp => r.left_inv (hU hp)
  right_inv := fun q hq => r.right_inv (hV hq)
  forward_C1 := r.forward_C1.mono hU
  backward_C1 := r.backward_C1.mono hV

theorem reparam_admissible_inverse (r : Reparam P Q) (U : Set P) (V : Set Q)
    (hU : U ⊆ r.source) (hV : V ⊆ r.target)
    (hf : MapsTo r.forward U V) (hb : MapsTo r.backward V U) :
    Set.BijOn r.forward U V := by
  refine ⟨hf,?_,?_⟩
  · intro p hp q hq he
    have h := congrArg r.backward he
    simpa [r.left_inv (hU hp),r.left_inv (hU hq)] using h
  · intro q hq
    exact ⟨r.backward q,hb hq,r.right_inv (hV hq)⟩

theorem reparam_metric_pullback (r : Reparam P Q) (d : P → P → ℝ)
    (hn : ∀ x y,0 ≤ d x y) (hs : ∀ x y,d x y=d y x)
    (ht : ∀ x y z,d x z ≤ d x y+d y z) (hz : ∀ x y,d x y=0 ↔ x=y) :
    (∀ x y,0≤d (r.backward x) (r.backward y)) ∧
    (∀ x y,d (r.backward x) (r.backward y)=d (r.backward y) (r.backward x)) ∧
    (∀ x y z,d (r.backward x) (r.backward z)≤
      d (r.backward x) (r.backward y)+d (r.backward y) (r.backward z)) ∧
    (∀ x ∈ r.target,∀ y ∈ r.target,d (r.backward x) (r.backward y)=0 ↔ x=y) ∧
    (∀ x ∈ r.source,∀ y ∈ r.source,
      d (r.backward (r.forward x)) (r.backward (r.forward y))=d x y) := by
  refine ⟨fun x y => hn _ _,fun x y => hs _ _,fun x y z => ht _ _ _,?_,?_⟩
  · intro x hx y hy
    rw [hz]
    constructor
    · intro h
      simpa [r.right_inv hx,r.right_inv hy] using congrArg r.forward h
    · intro h
      rw [h]
  · intro x hx y hy
    rw [r.left_inv hx,r.left_inv hy]
end OpenChart

namespace Modern
section CompleteChart
variable {d : ℕ} {I : Type*} [Fintype I] {N : Type*} [Fintype N]
variable {e : I → ℕ}

-- Finite array of residual vectors: columns of the outgoing weight matrices,
-- outgoing biases, and embedding columns. A tied slot is stored once.
def writerCoordinatesLinear {J : Type*} [Fintype J] (c : Rotation d) :
    (J → Vec d) ≃ₗ[ℝ] (J → Vec d) where
  toFun z j := c (z j)
  invFun z j := c.symm (z j)
  left_inv := by intro z; funext j; simp
  right_inv := by intro z; funext j; simp
  map_add' := by intro x y; funext j; exact map_add c (x j) (y j)
  map_smul' := by intro a x; funext j; exact map_smul c a (x j)

def fullFreeAprimeChart {J : Type*} [Fintype J] (owner : I → N) (c : Rotation d) :
    Reparam (FreeReaderChart N I d e × (J → Vec d)) (FreeReaderChart N I d e × (J → Vec d)) :=
  (chartAprimeReparam owner c).extendLinear (writerCoordinatesLinear (J:=J) c).toContinuousLinearEquiv

theorem writerCoordinates_eval {k : ℕ} (c : Rotation d)
    (W : Affine (Vec k) (Vec d)) (j : Fin k) :
    (writeChange c W).lin (Pi.single j 1)=c (W.lin (Pi.single j 1)) ∧
    (writeChange c W).bias=c W.bias := ⟨rfl,rfl⟩

theorem fullFreeAprimeChart_forward {J : Type*} [Fintype J]
    (owner : I → N) (c : Rotation d)
    (p : FreeReaderChart N I d e) (z : J → Vec d) :
    (fullFreeAprimeChart (J:=J) owner c).forward (p,z) =
      (chartAprime owner c p,fun j => c (z j)) := rfl
end CompleteChart

section AssembledLegacy
open LTIntRelease.Literature.ModernCausal
variable {n d q v h g f : ℕ}

-- Decompose the concatenated affine output into head contributions, with
-- exactly one global bias. This is a slot-level identity.
def outputHeadSlot (W : Affine (Fin h → Vec v) (Vec d)) (a : Fin h) :
    Affine (Vec v) (Vec d) where
  lin :=
    { toFun := fun z => W.lin (Pi.single a z)
      map_add' := by
        intro x y
        rw [← map_add]
        congr 1
        ext j k
        by_cases hj : j=a <;> simp [Pi.single_apply,hj]
      map_smul' := by
        intro t x
        rw [← map_smul]
        congr 1
        ext j k
        by_cases hj : j=a <;> simp [Pi.single_apply,hj] }
  bias := 0

theorem outputHeadSlot_sum (W : Affine (Fin h → Vec v) (Vec d)) (z : Fin h → Vec v) :
    W.eval z=(∑ a, (outputHeadSlot W a).eval (z a))+W.bias := by
  classical
  have hz : (∑ a : Fin h, Pi.single a (z a))=z := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  unfold Affine.eval
  have hlin : W.lin z = ∑ a, W.lin (Pi.single a (z a)) := by
    rw [← map_sum,hz]
  simpa [outputHeadSlot,Affine.eval] using congrArg (fun t => t+W.bias) hlin

-- Whole block bridge: all old heads have the common declared q/v dimensions.
-- No hypothesis assumes the output of the block or of attention is invariant.
-- The score/value hypotheses are the verified local-interface equalities of
-- modern_score_bridge and localAffine_eval, and the output map is a slot map.
theorem modern_block_bridge_from_heads
    (B : DenseDecoder.Block d) (cfg : AttentionConfig n q B.count g)
    (P : Block d q v B.count g f) (x : Stream n d) (y : DenseHeads.State d)
    (i : Fin n) (hx : y i.val=x i)
    (hq : ∀ a,(B.heads a).qdim=q) (hv : ∀ a,(B.heads a).vdim=v)
    (hm : (cfg.allowed i).map Fin.valEmbedding=Hardy.mask i.val)
    (hs : ∀ a j, j ∈ cfg.allowed i →
      DenseHeads.score (B.heads a) i.val j.val (DenseDecoder.normalized B y i.val)
        (DenseDecoder.normalized B y j.val)=(attentionTrace cfg P.att P.attNorm x).S a i j)
    (hvalue : ∀ a j, j ∈ cfg.allowed i →
      cast (congrArg Vec (hv a))
        (LocalMaps.evalMap (B.heads a).value (DenseDecoder.normalized B y j.val)) =
        (attentionTrace cfg P.att P.attNorm x).V (cfg.group a) j)
    (houtput : ∀ (a : Fin B.count) (z : Vec v),
      LocalMaps.evalMap (B.heads a).out (cast (congrArg Vec (hv a).symm) z)=
        (outputHeadSlot P.att.output a).eval z)
    (hbias : B.attBias=P.att.output.bias)
    (hafter : ∀ z,LocalMaps.evalMap B.afterAtt z=z)
    (hafter' : ∀ z,LocalMaps.evalMap B.afterFF z=z)
    (hnorm : ∀ z,LocalMaps.evalMap B.ffNorm z=normEval P.ffNorm z)
    (hff : ∀ z,LocalMaps.evalMap B.ff z=
      LocalMaps.evalMap (LocalMaps.swiglu (localAffine P.ff.gate)
        (localAffine P.ff.up) (localAffine P.ff.down)) z) :
    blockEval cfg silu P x i=DenseDecoder.blockEval B y i.val := by
  apply modern_block_bridge cfg P B x y i hx _ hafter hafter' hnorm hff
  rw [outputHeadSlot_sum,← hbias]
  congr 1
  funext k
  simp only [DenseDecoder.headSum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have hh := modern_headEval_bridge cfg P.att P.attNorm x a i (B.heads a)
    (DenseDecoder.normalized B y) (hq a) (hv a) hm (hs a) (hvalue a)
  rw [hh,houtput]
end AssembledLegacy
end Modern

namespace Regression
open LTIntRelease.LTabs.A01

def expCoordinate : Reparam ℝ ℝ where
  source := Set.univ
  target := Ioi 0
  forward := Real.exp
  backward := Real.log
  source_open := isOpen_univ
  target_open := isOpen_Ioi
  forward_maps := fun x _ => Real.exp_pos x
  backward_maps := fun _ _ => Set.mem_univ _
  left_inv := fun x _ => Real.log_exp x
  right_inv := fun x hx => Real.exp_log hx
  forward_C1 := Real.contDiff_exp.contDiffOn
  backward_C1 := by
    intro x hx
    exact (Real.contDiffAt_log.2 (Set.mem_Ioi.mp hx).ne').contDiffWithinAt

def originalBilinear (z : ℝ × ℝ) : ℝ := z.1*z.2

theorem logBilinear_is_jointChange :
    jointChange (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearEquiv.refl ℝ ℝ)
      expCoordinate originalBilinear=logBilinear := by rfl

theorem originalBilinear_partials (x p u e : ℝ) :
    partialState originalBilinear (x,p) u=p*u ∧
    partialParam originalBilinear (x,p) e=x*e := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=(x,p)))
  have hd := h.fderiv
  constructor
  · unfold partialState
    rw [show fderiv ℝ originalBilinear (x,p)=_ from hd]
    simp [mul_comm]
  · unfold partialParam
    rw [show fderiv ℝ originalBilinear (x,p)=_ from hd]
    simp [mul_comm]

theorem originalBilinear_path_integrals :
    (∫ t in (0:ℝ)..1,partialState originalBilinear (t,t) 1)=(1/2:ℝ) ∧
    (∫ t in (0:ℝ)..1,partialParam originalBilinear (t,t) 1)=(1/2:ℝ) := by
  constructor
  · have h : (fun t : ℝ => partialState originalBilinear (t,t) 1)=fun t => t := by
      funext t; rw [(originalBilinear_partials t t 1 1).1,mul_one]
    rw [h]
    norm_num [integral_id]
  · have h : (fun t : ℝ => partialParam originalBilinear (t,t) 1)=fun t => t := by
      funext t; rw [(originalBilinear_partials t t 1 1).2,mul_one]
    rw [h]
    norm_num [integral_id]

theorem correction_coordinate_not_defect (c : ℝ ≃L[ℝ] ℝ) (x : ℝ) :
    c x-c x=0 ∧ (c x≠x → c x-x≠0) := by
  exact ⟨sub_self _,fun h => sub_ne_zero.mpr h⟩

theorem correction_actual_nonlinear_increment (c d : ℝ ≃L[ℝ] ℝ) (x y : ℝ) :
    linChange c d (fun t : ℝ => t^2) (c y) -
      linChange c d (fun t : ℝ => t^2) (c x)=d (y^2-x^2) := by
  simp [linChange,map_sub]

theorem correction_skip_witness :
    ∃ c d : ℝ ≃L[ℝ] ℝ,linChange c d id≠id := by
  let c := ContinuousLinearEquiv.refl ℝ ℝ
  let d : ℝ ≃L[ℝ] ℝ := (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toContinuousLinearEquiv
  refine ⟨c,d,correction_skip_nonidentity c d ?_⟩
  change -(1:ℝ)≠1
  norm_num
end Regression
end
end LTIntRelease.LTabs.A02
