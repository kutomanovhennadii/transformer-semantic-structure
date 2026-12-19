/- Shared formal support for the paper results.
Related numbered paper statements: 8. -/
import LTIntRelease.Support.LTabs.A06.Operations
import LTIntRelease.Support.LTabs.A06.Quantitative
import LTIntRelease.Support.LTabs.A02.Modern
import LTIntRelease.Support.LTabs.A04.Modern
import Mathlib

namespace LTIntRelease.LTabs.A06
open scoped BigOperators RealInnerProductSpace InnerProductSpace
open A02.Modern
noncomputable section

-- Actual pre-norm composition and actual readout.
/- Paper statement 8 (partial). -/
theorem actual_block_composition {n d q v h g f : ℕ}
    (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (x : Stream n d) (i : Fin n) :
    blockEval cfg act B x i =
      ffResidual act B.ff B.ffNorm (attentionResidual cfg B.att B.attNorm x i) := rfl

theorem actual_post_composition {n d q v h g f : ℕ}
    (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (afterAtt afterFF : Option (NormSpec d))
    (x : Stream n d) (i : Fin n) :
    blockWithPost cfg act B afterAtt afterFF x i =
      postNormEval afterFF (ffResidual act B.ff B.ffNorm
        (postNormEval afterAtt (attentionResidual cfg B.att B.attNorm x i))) := rfl

-- Actual homogeneous head concatenation is a finite direct sum.
theorem head_basis {h v : ℕ} (z : Fin h → Vec v) :
    (∑ a : Fin h, Pi.single a (z a))=z := by
  classical
  funext a j
  simp [Finset.sum_apply,Pi.single_apply,ite_apply,Pi.zero_apply,Finset.sum_ite_eq,Finset.sum_ite_eq']

/- Paper statement 8 (partial). -/
theorem actual_attention_sum {n d q v h g : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (N : NormSpec d) (x : Stream n d) (i : Fin n) :
    attentionResidual cfg P N x i =
      x i+P.output.bias+
        ∑ a : Fin h, P.output.lin (Pi.single a ((attentionTrace cfg P N x).Z i a)) := by
  unfold attentionResidual Affine.eval
  rw [← map_sum,head_basis]
  abel

-- Keep the output bias once. Retained heads live on an actual subtype,
-- zero insertion is only an interface bridge, not a new internal trace.
def keepInsert {J V : Type*} [DecidableEq J] [Zero V]
    (S : Finset J) (z : {a // a ∈ S} → V) : J → V :=
  fun a => if ha : a ∈ S then z ⟨a,ha⟩ else 0

theorem keepInsert_kept {J V : Type*} [DecidableEq J] [Zero V]
    (S : Finset J) (z : {a // a ∈ S} → V) (a : J) (ha : a ∈ S) :
    keepInsert S z a=z ⟨a,ha⟩ := by simp [keepInsert,ha]

theorem keepInsert_removed {J V : Type*} [DecidableEq J] [Zero V]
    (S : Finset J) (z : {a // a ∈ S} → V) (a : J) (ha : a ∉ S) :
    keepInsert S z a=0 := by simp [keepInsert,ha]

theorem actual_attention_keep {n d q v h g : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (N : NormSpec d) (x : Stream n d) (i : Fin n) (S : Finset (Fin h))
    (z : {a // a ∈ S} → Vec v)
    (hz : ∀ a, z a=(attentionTrace cfg P N x).Z i a.val) :
    x i+P.output.eval (keepInsert S z)=x i+P.output.bias+
      ∑ a ∈ S,P.output.lin (Pi.single a ((attentionTrace cfg P N x).Z i a)) := by
  classical
  have he : keepInsert S z=∑ a ∈ S,Pi.single a ((attentionTrace cfg P N x).Z i a) := by
    funext a j
    by_cases ha : a ∈ S
    · simp [keepInsert,ha,hz,Finset.sum_apply,Pi.single_apply,ite_apply,Pi.zero_apply,
        Finset.sum_ite_eq,Finset.sum_ite_eq']
    · simp [keepInsert,ha,Finset.sum_apply,Pi.single_apply,ite_apply,Pi.zero_apply,
        Finset.sum_ite_eq,Finset.sum_ite_eq']
  rw [he,Affine.eval,map_sum]
  abel

theorem shared_slot_retained {J G : Type*} (group : J → G)
    (S : Set J) (g : G) (h : ∀ a ∈ S,group a≠g) :
    ∀ a ∈ S, group a ∈ ({g} : Set G)ᶜ := by
  intro a ha
  simpa using h a ha

-- Arbitrary activation, exact gated hidden definition.
theorem actual_ff_sum {d f : ℕ} (act : ℝ → ℝ) (P : FFParams d f)
    (N : NormSpec d) (x : Vec d) :
    ffResidual act P N x =
      x+P.down.bias+∑ j : Fin f,
        (act (P.gate.eval (normEval N x) j)*P.up.eval (normEval N x) j) •
          P.down.lin (Pi.single j 1) := by
  let a := gatedHidden act (P.gate.eval (normEval N x)) (P.up.eval (normEval N x))
  change x+P.down.eval a = _
  unfold Affine.eval
  have he := A02.Modern.linear_basis_sum a
  rw [← he,map_sum]
  simp only [map_smul]
  change x+((∑ j : Fin f, (act (P.gate.eval (normEval N x) j)*
    P.up.eval (normEval N x) j) • P.down.lin (Pi.single j 1))+P.down.bias)=_
  simp only [Affine.eval]
  abel

theorem actual_mlp_sum {d f : ℕ} (act : ℝ → ℝ)
    (W : Affine (Vec d) (Vec f)) (D : Affine (Vec f) (Vec d))
    (N : NormSpec d) (x : Vec d) :
    mlpResidual act W D N x =
      x+D.bias+∑ j : Fin f,act (W.eval (normEval N x) j) • D.lin (Pi.single j 1) := by
  let a : Vec f := fun j => act (W.eval (normEval N x) j)
  change x+D.eval a=_
  unfold Affine.eval
  have he := A02.Modern.linear_basis_sum a
  rw [← he,map_sum]
  simp only [map_smul]
  change x+((∑ j : Fin f,act (W.eval (normEval N x) j) • D.lin (Pi.single j 1))+D.bias)=_
  simp only [Affine.eval]
  abel

theorem zero_preactivation (act : ℝ → ℝ) (h : act 0=0) (u : ℝ) :
    act 0*u=0 := by simp [h]

theorem zero_up_preactivation (act : ℝ → ℝ) (g : ℝ) :
    act g*0=0 := mul_zero _

theorem actual_ff_keep {d f : ℕ} (act : ℝ → ℝ) (P : FFParams d f)
    (N : NormSpec d) (x : Vec d) (S : Finset (Fin f)) :
    x+P.down.eval (keepInsert S (fun j =>
      act (P.gate.eval (normEval N x) j.val)*P.up.eval (normEval N x) j.val)) =
      x+P.down.bias+∑ j ∈ S,
        (act (P.gate.eval (normEval N x) j)*P.up.eval (normEval N x) j) •
          P.down.lin (Pi.single j 1) := by
  classical
  have he : keepInsert S (fun j =>
      act (P.gate.eval (normEval N x) j.val)*P.up.eval (normEval N x) j.val)=
      ∑ j ∈ S,(act (P.gate.eval (normEval N x) j)*P.up.eval (normEval N x) j) •
        (Pi.single j 1 : Vec f) := by
    funext j
    by_cases hj : j ∈ S
    · simp [keepInsert,hj,Finset.sum_apply,Pi.single_apply]
    · simp [keepInsert,hj,Finset.sum_apply,Pi.single_apply]
  rw [he,Affine.eval,map_sum]
  simp only [map_smul]
  abel

theorem rms_width_scalar_witness (eps : ℝ) (he : 0<eps) :
    (Real.sqrt (1/2+eps))⁻¹ ≠ (Real.sqrt (1+eps))⁻¹ := by
  have hp : 0<Real.sqrt (1/2+eps) := Real.sqrt_pos.2 (by linarith)
  have hq : 0<Real.sqrt (1+eps) := Real.sqrt_pos.2 (by linarith)
  intro h
  have hh := inv_injective h
  have hs := Real.sq_sqrt (show 0≤1/2+eps by linarith)
  have ht := Real.sq_sqrt (show 0≤1+eps by linarith)
  rw [hh] at hs
  linarith

theorem full_pre_branches_off {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A C N M : X → X) (x : X) :
    let y := x+(0:ℝ) • A (N x)
    y+(0:ℝ) • C (M y)=x := by simp


section Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialScale (d eps : ℝ) (u : E) : ℝ := Real.sqrt (‖u‖^2/d+eps)
def radialMap (d eps : ℝ) (u : E) : E := (radialScale d eps u)⁻¹ • u

theorem radialScale_pos (d eps : ℝ) (hd : 0<d) (he : 0<eps) (u : E) :
    0<radialScale d eps u := by
  unfold radialScale
  exact Real.sqrt_pos.2 (by positivity)

theorem radialScale_sq (d eps : ℝ) (hd : 0<d) (he : 0<eps) (u : E) :
    radialScale d eps u ^ 2=‖u‖^2/d+eps := by
  unfold radialScale
  exact Real.sq_sqrt (by positivity)

def radialD (d eps : ℝ) (u : E) : E→L[ℝ] E :=
  (radialScale d eps u)⁻¹ • ContinuousLinearMap.id ℝ E -
    (d*(radialScale d eps u)^3)⁻¹ • (innerSL ℝ u).smulRight u

theorem radialD_apply (d eps : ℝ) (u v : E) :
    radialD d eps u v=(radialScale d eps u)⁻¹ • v-
      (d*(radialScale d eps u)^3)⁻¹ • (⟪u,v⟫_ℝ • u) := by simp [radialD]

theorem radial_hasDeriv (d eps : ℝ) (hd : 0<d) (he : 0<eps) (u : E) :
    HasFDerivAt (radialMap d eps) (radialD d eps u) u := by
  have hq : HasFDerivAt (fun v : E=>‖v‖^2/d+eps)
      ((2/d) • innerSL ℝ u) u := by
    have h := (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    convert (h.mul_const d⁻¹).add_const eps using 1
    ext v
    simp [div_eq_mul_inv]
    ring
  have hs := hq.sqrt (ne_of_gt (show 0<‖u‖^2/d+eps by positivity))
  have hp := radialScale_pos d eps hd he u
  have hinv := (hasFDerivAt_inv (ne_of_gt hp)).comp u hs
  have h := hinv.smul (hasFDerivAt_id u)
  convert h using 1
  ext v
  have hsqrt : Real.sqrt (‖u‖^2/d+eps)=radialScale d eps u := rfl
  rw [radialD_apply]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_smul',Pi.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp',Function.comp_apply,ContinuousLinearMap.one_apply,
    innerSL_apply,smul_eq_mul,id_eq,hsqrt]
  rw [smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  ring

theorem radial_contDiff (d eps : ℝ) (hd : 0<d) (he : 0<eps) :
    ContDiff ℝ 1 (radialMap d eps : E→E) := by
  have hq : ContDiff ℝ 1 (fun u : E=>‖u‖^2/d+eps) :=
    ((contDiff_norm_sq ℝ).div_const d).add contDiff_const
  have hs := hq.sqrt (fun u=>ne_of_gt (show 0<‖u‖^2/d+eps by positivity))
  have hinv := hs.inv (fun u=>ne_of_gt (radialScale_pos d eps hd he u))
  exact hinv.smul contDiff_id

theorem rankOne_contraction (u v : E) (t : ℝ)
    (ht : 0≤t) (h : t*‖u‖^2≤1) :
    ‖v-(t*⟪u,v⟫_ℝ) • u‖≤‖v‖ := by
  have hs : ‖v-(t*⟪u,v⟫_ℝ) • u‖^2≤‖v‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,real_inner_comm u v]
    have h0 : 0≤t*⟪u,v⟫_ℝ^2 := mul_nonneg ht (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left h h0
    nlinarith
  nlinarith [norm_nonneg (v-(t*⟪u,v⟫_ℝ) • u),norm_nonneg v]

theorem radialD_norm (d eps : ℝ) (hd : 0<d) (he : 0<eps) (u : E) :
    ‖radialD d eps u‖≤(Real.sqrt eps)⁻¹ := by
  let s := radialScale d eps u
  have hs : 0<s := radialScale_pos d eps hd he u
  have hsq : s^2=‖u‖^2/d+eps := radialScale_sq d eps hd he u
  have he' : 0<Real.sqrt eps := Real.sqrt_pos.2 he
  have hse : Real.sqrt eps≤s := by
    nlinarith [Real.sq_sqrt he.le,div_nonneg (sq_nonneg ‖u‖) hd.le]
  let t := (d*s^2)⁻¹
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t*‖u‖^2≤1 := by
    dsimp [t]
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity : 0<d*s^2)]
    have hds := congrArg (fun a:ℝ=>d*a) hsq
    field_simp [ne_of_gt hd] at hds
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have heq : radialD d eps u v=s⁻¹ • (v-(t*⟪u,v⟫_ℝ) • u) := by
    rw [radialD_apply,smul_sub,smul_smul,smul_smul]
    congr 1
    congr 1
    dsimp only [s,t]
    ring
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hs)]
  calc
    _ ≤ s⁻¹*‖v‖ := mul_le_mul_of_nonneg_left (rankOne_contraction u v t ht ht1) (by positivity)
    _ ≤ (Real.sqrt eps)⁻¹*‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (inv_le_inv₀ hs he').2 hse

theorem radial_radius (d eps : ℝ) (hd : 0<d) (he : 0<eps) (u : E) :
    ‖radialMap d eps u‖≤Real.sqrt d := by
  let s := radialScale d eps u
  have hs : 0<s := radialScale_pos d eps hd he u
  have hsq : s^2=‖u‖^2/d+eps := radialScale_sq d eps hd he u
  change ‖s⁻¹ • u‖≤Real.sqrt d
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hs),← div_eq_inv_mul,
    div_le_iff₀ hs]
  have hds := congrArg (fun a:ℝ=>d*a) hsq
  field_simp [ne_of_gt hd] at hds
  have hsd := Real.sq_sqrt hd.le
  have h2 : ‖u‖^2≤(Real.sqrt d*s)^2 := by
    rw [mul_pow,hsd]
    nlinarith [mul_pos hd he]
  nlinarith [norm_nonneg u,Real.sqrt_nonneg d,mul_nonneg (Real.sqrt_nonneg d) hs.le]

def radialNorm (d eps : ℝ) (P G : E→L[ℝ] E) (b : E) (x : E) : E :=
  G (radialMap d eps (P x))+b

theorem radialNorm_deriv_bound (d eps : ℝ) (hd : 0<d) (he : 0<eps)
    (P G : E→L[ℝ] E) (b x : E) (K : ℝ)
    (hP : ‖P‖≤1) (hG : ‖G‖≤K) :
    ‖fderiv ℝ (radialNorm d eps P G b) x‖≤K*(Real.sqrt eps)⁻¹ := by
  have h := ((G.hasFDerivAt.comp x ((radial_hasDeriv d eps hd he (P x)).comp x
    P.hasFDerivAt))).add_const b
  rw [(show HasFDerivAt (radialNorm d eps P G b) _ x from h).fderiv]
  have hD := radialD_norm d eps hd he (P x)
  have hDP : ‖(radialD d eps (P x)).comp P‖≤(Real.sqrt eps)⁻¹ := by
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    simpa using mul_le_mul hD hP (norm_nonneg _) (by positivity : 0≤(Real.sqrt eps)⁻¹)
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul hG hDP (norm_nonneg _) (le_trans (norm_nonneg _) hG))

theorem radialNorm_radius (d eps : ℝ) (hd : 0<d) (he : 0<eps)
    (P G : E→L[ℝ] E) (b x : E) (K : ℝ) (hG : ‖G‖≤K) :
    ‖radialNorm d eps P G b x‖≤K*Real.sqrt d+‖b‖ := by
  unfold radialNorm
  refine le_trans (norm_add_le _ _) (add_le_add_right ?_ _)
  exact le_trans (G.le_opNorm _) (mul_le_mul hG (radial_radius d eps hd he _)
    (norm_nonneg _) (le_trans (norm_nonneg _) hG))
end Radial

theorem actual_rms_width_witness (eps : ℝ) (he : 0<eps) :
    bareRMS eps (![1,0] : Vec 2) 0 ≠ bareRMS eps (![1] : Vec 1) 0 := by
  have h := rms_width_scalar_witness eps he
  simpa [bareRMS,sqMean,A02.Modern.dot,Fin.sum_univ_two,Fin.sum_univ_one] using h

theorem actual_ln_one (eps : ℝ) :
    bareLN eps (![1] : Vec 1) 0=0 := by
  simp [bareLN,bareRMS,center,mean,Fin.sum_univ_one]

theorem bias_not_gate : (0:ℝ)*0+1≠0 := by norm_num

theorem actual_readout {d o : ℕ} (W : Affine (Vec d) (Vec o))
    (N : NormSpec d) (x : Vec d) :
    W.eval (normEval N x)=W.lin (normEval N x)+W.bias := rfl


-- Transfer the actual Vec formulas to the Euclidean norm.
abbrev L2Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
def l2vec {d : ℕ} (x : Vec d) : L2Vec d := (WithLp.equiv 2 _).symm x

def liftVecLinear {d : ℕ} (L : Vec d→ₗ[ℝ] Vec d) : L2Vec d→L[ℝ] L2Vec d :=
  (((WithLp.linearEquiv 2 ℝ (Vec d)).symm.toLinearMap).comp
    (L.comp (WithLp.linearEquiv 2 ℝ (Vec d)).toLinearMap)).toContinuousLinearMap

theorem liftVecLinear_apply {d : ℕ} (L : Vec d→ₗ[ℝ] Vec d) (x : Vec d) :
    liftVecLinear L (l2vec x)=l2vec (L x) := by
  simp [liftVecLinear,l2vec]

def centerLinear (d : ℕ) : Vec d→ₗ[ℝ] Vec d where
  toFun := center
  map_add' x y := by
    funext i
    change x i+y i-mean (x+y)=x i-mean x+(y i-mean y)
    simp [mean,Finset.sum_add_distrib,add_div]
    ring
  map_smul' a x := by
    funext i
    change a*x i-mean (a • x)=a*(x i-mean x)
    simp [mean,Finset.mul_sum,← Finset.mul_sum]
    ring

theorem l2vec_sq {d : ℕ} (x : Vec d) : ‖l2vec x‖^2=∑ i,x i^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [l2vec,Real.norm_eq_abs,sq_abs]

theorem center_l2_norm {d : ℕ} (hd : 0<d) (x : Vec d) :
    ‖l2vec (center x)‖≤‖l2vec x‖ := by
  have hdn : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hm : (∑ i,x i)=(d:ℝ)*mean x := by
    unfold mean
    field_simp [hdn]
  have hs : (∑ i,(center x i)^2)=
      (∑ i,x i^2)-(d:ℝ)*(mean x)^2 := by
    unfold center
    simp_rw [sub_sq]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.sum_mul,← Finset.mul_sum,hm]
    ring
  have h1 := l2vec_sq (center x)
  have h2 := l2vec_sq x
  rw [hs,← h2] at h1
  nlinarith [norm_nonneg (l2vec (center x)),norm_nonneg (l2vec x),
    mul_nonneg (show 0≤(d:ℝ) by positivity) (sq_nonneg (mean x))]

theorem center_op_norm {d : ℕ} (hd : 0<d) :
    ‖liftVecLinear (centerLinear d)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let v := (WithLp.equiv 2 (Vec d)) x
  have hx : l2vec v=x := (WithLp.equiv 2 (Vec d)).symm_apply_apply x
  rw [← hx,liftVecLinear_apply,one_mul]
  exact center_l2_norm hd v

theorem gain_op_norm {d : ℕ} (a : Vec d) (K : ℝ) (hK : 0≤K)
    (h : ∀ i,|a i|≤K) : ‖liftVecLinear (diagL a)‖≤K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  let v := (WithLp.equiv 2 (Vec d)) x
  have hx : l2vec v=x := (WithLp.equiv 2 (Vec d)).symm_apply_apply x
  rw [← hx,liftVecLinear_apply]
  apply euclidean_coordinate_bound _ _ K hK
  intro i
  change |a i*v i|≤K*|v i|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem actual_radial_bridge {d : ℕ} (eps : ℝ) (x : Vec d) :
    l2vec (bareRMS eps x)=radialMap (d:ℝ) eps (l2vec x) := by
  have hs : sqMean x=‖l2vec x‖^2/(d:ℝ) := by
    rw [l2vec_sq]
    simp [sqMean,A02.Modern.dot,pow_two]
  ext i
  simp [bareRMS,hs,radialMap,radialScale,l2vec]

theorem actual_rms_norm_bridge {d : ℕ} (N : NormSpec d) (x : Vec d)
    (hk : N.kind=.rms) :
    l2vec (normEval N x)=radialNorm (d:ℝ) N.eps
      (ContinuousLinearMap.id ℝ (L2Vec d)) (liftVecLinear (diagL N.gain))
      (l2vec N.bias) (l2vec x) := by
  unfold normEval bare
  rw [hk]
  unfold radialNorm
  simp only [ContinuousLinearMap.id_apply,← actual_radial_bridge,liftVecLinear_apply]
  ext i
  rfl

theorem actual_layer_norm_bridge {d : ℕ} (N : NormSpec d) (x : Vec d)
    (hk : N.kind=.layer) :
    l2vec (normEval N x)=radialNorm (d:ℝ) N.eps
      (liftVecLinear (centerLinear d)) (liftVecLinear (diagL N.gain))
      (l2vec N.bias) (l2vec x) := by
  unfold normEval bare
  rw [hk]
  unfold radialNorm
  rw [liftVecLinear_apply]
  change l2vec (diagL N.gain (bareRMS N.eps (center x))+N.bias)=_
  rw [← actual_radial_bridge,liftVecLinear_apply]
  ext i
  rfl

theorem radialNorm_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (d eps : ℝ) (hd : 0<d) (he : 0<eps)
    (P G : E→L[ℝ] E) (b x y : E) (K : ℝ)
    (hP : ‖P‖≤1) (hG : ‖G‖≤K) :
    ‖radialNorm d eps P G b y-radialNorm d eps P G b x‖≤
      (K*(Real.sqrt eps)⁻¹)*‖y-x‖ := by
  have hc : ContDiff ℝ 1 (radialNorm d eps P G b) := by
    unfold radialNorm
    exact (G.contDiff.comp ((radial_contDiff d eps hd he).comp P.contDiff)).add contDiff_const
  exact A01.convex_bound _ Set.univ Set.univ isOpen_univ hc.contDiffOn
    (Set.Subset.refl _) (convex_univ) _ (fun z _=>radialNorm_deriv_bound d eps hd he P G b z K hP hG)
    x y (Set.mem_univ _) (Set.mem_univ _)

theorem actual_norm_lipschitz {d : ℕ} (hd : 0<d) (N : NormSpec d)
    (hk : N.kind=.rms ∨ N.kind=.layer) (x y : Vec d) (K : ℝ)
    (hK : 0≤K) (h : ∀ i,|N.gain i|≤K) :
    ‖l2vec (normEval N y)-l2vec (normEval N x)‖≤
      (K*(Real.sqrt N.eps)⁻¹)*‖l2vec y-l2vec x‖ := by
  have hdn : 0<(d:ℝ) := by exact_mod_cast hd
  have hG := gain_op_norm N.gain K hK h
  rcases hk with hk|hk
  · rw [actual_rms_norm_bridge N y hk,actual_rms_norm_bridge N x hk]
    exact radialNorm_lipschitz _ _ hdn N.eps_pos _ _ _ _ _ K
      ContinuousLinearMap.norm_id_le hG
  · rw [actual_layer_norm_bridge N y hk,actual_layer_norm_bridge N x hk]
    exact radialNorm_lipschitz _ _ hdn N.eps_pos _ _ _ _ _ K (center_op_norm hd) hG

theorem actual_norm_radius {d : ℕ} (hd : 0<d) (N : NormSpec d)
    (hk : N.kind=.rms ∨ N.kind=.layer) (x : Vec d) (K : ℝ)
    (hK : 0≤K) (h : ∀ i,|N.gain i|≤K) :
    ‖l2vec (normEval N x)‖≤K*Real.sqrt (d:ℝ)+‖l2vec N.bias‖ := by
  have hdn : 0<(d:ℝ) := by exact_mod_cast hd
  have hG := gain_op_norm N.gain K hK h
  rcases hk with hk|hk
  · rw [actual_rms_norm_bridge N x hk]
    exact radialNorm_radius _ _ hdn N.eps_pos _ _ _ _ K hG
  · rw [actual_layer_norm_bridge N x hk]
    exact radialNorm_radius _ _ hdn N.eps_pos _ _ _ _ K hG

-- Explicit agreement for actual heads. The retained trace may use another
-- head index type; it is compared only through the declared injection.
theorem actual_mask_support {n : ℕ} (M N : Finset (Fin n))
    (s t : Fin n→ℝ) (j : Fin n) (hM : j∉M) (hN : j∉N) :
    A02.Modern.maskedWeight M s j-A02.Modern.maskedWeight N t j=0 := by
  rw [A02.Modern.maskedWeight_forbidden _ _ _ hM,A02.Modern.maskedWeight_forbidden _ _ _ hN,
    sub_self]

theorem actual_gqa_slot {n d q v h g : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (N : NormSpec d) (x : Stream n d) (a b : Fin h)
    (hab : cfg.group a=cfg.group b) :
    (attentionTrace cfg P N x).K (cfg.group a)=
      (attentionTrace cfg P N x).K (cfg.group b) ∧
    (attentionTrace cfg P N x).V (cfg.group a)=
      (attentionTrace cfg P N x).V (cfg.group b) :=
  ⟨A04.trace_shared_key cfg P N x a b hab,A04.trace_shared_value cfg P N x a b hab⟩


-- Physical restriction along an injection, with the actual reduced affine
-- maps. Retained head computations are a separate hypothesis.
def insertAlong {J K V : Type*} [Fintype J] [DecidableEq K] [AddCommGroup V]
    [Module ℝ V] (e : J↪K) : (J→V)→ₗ[ℝ] (K→V) where
  toFun z k := ∑ j,if e j=k then z j else 0
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply,RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp

theorem insertAlong_at {J K V : Type*} [Fintype J] [DecidableEq K] [AddCommGroup V]
    [Module ℝ V] (e : J↪K) (z : J→V) (j : J) :
    insertAlong e z (e j)=z j := by
  classical
  change (∑ k,if e k=e j then z k else 0)=z j
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hne
    simp [show e k≠e j from fun h=>hne (e.injective h)]
  · simp

theorem insertAlong_sum {J K V : Type*} [Fintype J] [DecidableEq K] [AddCommGroup V]
    [Module ℝ V] (e : J↪K) (z : J→V) :
    insertAlong e z=∑ j,Pi.single (e j) (z j) := by
  classical
  funext k
  simp [insertAlong,Finset.sum_apply,Pi.single_apply,@eq_comm _ k]

theorem actual_attention_restricted {n d q v h g h' g' : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (cfg' : AttentionConfig n q h' g') (P' : AttentionParams d q v h' g')
    (N : NormSpec d) (x : Stream n d) (i : Fin n) (e : Fin h'↪Fin h)
    (hz : ∀ a,(attentionTrace cfg' P' N x).Z i a=
      (attentionTrace cfg P N x).Z i (e a))
    (hO : P'.output.lin=P.output.lin.comp (insertAlong e))
    (hb : P'.output.bias=P.output.bias) :
    attentionResidual cfg' P' N x i =
      x i+P.output.bias+∑ a : Fin h',
        P.output.lin (Pi.single (e a) ((attentionTrace cfg P N x).Z i (e a))) := by
  unfold attentionResidual Affine.eval
  rw [hO,hb,LinearMap.comp_apply,insertAlong_sum,map_sum]
  simp_rw [hz]
  abel

-- No remaining query consumes a removed K/V slot; regularity of a target
-- grouping is a separate admissibility requirement, not a consequence.
theorem actual_group_restriction {n q h g h' g' : ℕ}
    (cfg : AttentionConfig n q h g) (cfg' : AttentionConfig n q h' g')
    (e : Fin h'↪Fin h) (k : Fin g'↪Fin g)
    (hgrp : ∀ a,cfg.group (e a)=k (cfg'.group a)) (r : Fin g)
    (hr : r∉Set.range k) :
    ∀ a,cfg.group (e a)≠r := by
  intro a ha
  apply hr
  exact ⟨cfg'.group a,by rw [← hgrp,ha]⟩

theorem actual_ff_restricted {d f f' : ℕ} (act : ℝ→ℝ)
    (P : FFParams d f) (P' : FFParams d f') (N : NormSpec d)
    (x : Vec d) (e : Fin f'↪Fin f)
    (hg : ∀ j,P'.gate.eval (normEval N x) j=P.gate.eval (normEval N x) (e j))
    (hu : ∀ j,P'.up.eval (normEval N x) j=P.up.eval (normEval N x) (e j))
    (hd : P'.down.lin=P.down.lin.comp (insertAlong e))
    (hb : P'.down.bias=P.down.bias) :
    ffResidual act P' N x=x+P.down.bias+
      ∑ j : Fin f', (act (P.gate.eval (normEval N x) (e j))*
        P.up.eval (normEval N x) (e j)) • P.down.lin (Pi.single (e j) 1) := by
  rw [actual_ff_sum,hd,hb]
  simp_rw [hg,hu,LinearMap.comp_apply]
  have he : ∀ j : Fin f',insertAlong e (Pi.single j (1:ℝ))=Pi.single (e j) 1 := by
    intro j
    rw [insertAlong_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hne
      simp [Pi.single_apply,hne]
    · simp
  simp_rw [he]

section RadialEigen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem radialD_orthogonal (d eps : ℝ) (u v : E)
    (h : ⟪u,v⟫_ℝ=0) :
    radialD d eps u v=(radialScale d eps u)⁻¹ • v := by
  simp [radialD_apply,h]

theorem radialD_parallel (d eps : ℝ) (hd : 0<d) (he : 0<eps) (u : E) :
    radialD d eps u u=(eps/(radialScale d eps u)^3) • u := by
  rw [radialD_apply,real_inner_self_eq_norm_sq,smul_smul,← sub_smul]
  congr 1
  let s := radialScale d eps u
  have hs : 0<s := radialScale_pos d eps hd he u
  have hsq : s^2=‖u‖^2/d+eps := radialScale_sq d eps hd he u
  change s⁻¹-(d*s^3)⁻¹*‖u‖^2=eps/s^3
  field_simp [ne_of_gt hd,ne_of_gt hs]
  have h := congrArg (fun t:ℝ=>d*t) hsq
  field_simp [ne_of_gt hd] at h
  have hu : ‖u‖^2=d*s^2-eps*d := by linarith
  rw [hu]
  ring
end RadialEigen


theorem radialD_origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d eps : ℝ) (v : E) :
    radialD d eps (0:E) v=(Real.sqrt eps)⁻¹ • v := by
  simp [radialD_apply,radialScale]

def identityNorm (d : ℕ) : NormSpec d :=
  ⟨.identity,1,by norm_num,ones d,0⟩

theorem identityNorm_eval {d : ℕ} (x : Vec d) :
    normEval (identityNorm d) x=x := by simp [identityNorm,normEval,bare]

def rawAttentionResidual {n d q v h g : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (x : Stream n d) : Stream n d :=
  fun i=>x i+P.output.eval ((evalTrace cfg
    (fun a j=>(P.query a).eval (x j))
    (fun a j=>(P.key a).eval (x j))
    (fun a j=>(P.value a).eval (x j))).Z i)

theorem identity_att_raw {n d q v h g : ℕ}
    (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (x : Stream n d) :
    attentionResidual cfg P (identityNorm d) x=rawAttentionResidual cfg P x := by
  funext i
  simp [attentionResidual,attentionTrace,rawAttentionResidual,identityNorm_eval]

def rawFFResidual {d f : ℕ} (act : ℝ→ℝ) (P : FFParams d f) (x : Vec d) : Vec d :=
  x+P.down.eval (gatedHidden act (P.gate.eval x) (P.up.eval x))

theorem identity_ff_raw {d f : ℕ} (act : ℝ→ℝ) (P : FFParams d f) (x : Vec d) :
    ffResidual act P (identityNorm d) x=rawFFResidual act P x := by
  simp [ffResidual,rawFFResidual,identityNorm_eval]

theorem actual_true_postNorm {n d q v h g f : ℕ}
    (cfg : AttentionConfig n q h g) (act : ℝ→ℝ)
    (P : AttentionParams d q v h g) (Q : FFParams d f)
    (N M : NormSpec d) (x : Stream n d) (i : Fin n) :
    blockWithPost cfg act ⟨identityNorm d,P,identityNorm d,Q⟩
      (some N) (some M) x i =
      normEval M (rawFFResidual act Q (normEval N (rawAttentionResidual cfg P x i))) := by
  simp [blockWithPost,postNormEval,identity_att_raw,identity_ff_raw]

theorem actual_optional_readout {d o : ℕ} (W : Affine (Vec d) (Vec o))
    (N : Option (NormSpec d)) (x : Vec d) :
    W.eval (postNormEval N x)=W.lin (postNormEval N x)+W.bias := rfl

theorem actual_restricted_trace {n d q v h g h' g' : ℕ}
    (cfg : AttentionConfig n q h g) (cfg' : AttentionConfig n q h' g')
    (P : AttentionParams d q v h g) (P' : AttentionParams d q v h' g')
    (N : NormSpec d) (x : Stream n d) (e : Fin h' ↪ Fin h) (k : Fin g' ↪ Fin g)
    (hgroup : ∀ a,k (cfg'.group a)=cfg.group (e a))
    (hallowed : cfg'.allowed=cfg.allowed) (hscale : cfg'.scale=cfg.scale)
    (hQ : ∀ a i,(attentionTrace cfg' P' N x).Q a i=(attentionTrace cfg P N x).Q (e a) i)
    (hK : ∀ b i,(attentionTrace cfg' P' N x).K b i=(attentionTrace cfg P N x).K (k b) i)
    (hV : ∀ b i,(attentionTrace cfg' P' N x).V b i=(attentionTrace cfg P N x).V (k b) i)
    (hBias : ∀ a i j,cfg'.scoreBias a i j=cfg.scoreBias (e a) i j)
    (a : Fin h') (i : Fin n) :
    (attentionTrace cfg' P' N x).Z i a=(attentionTrace cfg P N x).Z i (e a) := by
  have hS : ∀ j,(attentionTrace cfg' P' N x).S a i j=(attentionTrace cfg P N x).S (e a) i j := by
    intro j
    change cfg'.scale*dot ((attentionTrace cfg' P' N x).Q a i)
      ((attentionTrace cfg' P' N x).K (cfg'.group a) j)+cfg'.scoreBias a i j =
      cfg.scale*dot ((attentionTrace cfg P N x).Q (e a) i)
      ((attentionTrace cfg P N x).K (cfg.group (e a)) j)+cfg.scoreBias (e a) i j
    rw [hscale,hQ,hK,hgroup,hBias]
  have hSf : (attentionTrace cfg' P' N x).S a i=(attentionTrace cfg P N x).S (e a) i := funext hS
  change (∑ j ∈ cfg'.allowed i,A02.Modern.maskedWeight (cfg'.allowed i)
      ((attentionTrace cfg' P' N x).S a i) j •
      (attentionTrace cfg' P' N x).V (cfg'.group a) j)=
    (∑ j ∈ cfg.allowed i,A02.Modern.maskedWeight (cfg.allowed i)
      ((attentionTrace cfg P N x).S (e a) i) j •
      (attentionTrace cfg P N x).V (cfg.group (e a)) j)
  rw [hallowed,hSf]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hV,hgroup]

theorem actual_mlp_restricted {d f f' : ℕ}
    (act : ℝ→ℝ) (W : Affine (Vec d) (Vec f)) (D : Affine (Vec f) (Vec d))
    (W' : Affine (Vec d) (Vec f')) (D' : Affine (Vec f') (Vec d))
    (N : NormSpec d) (e : Fin f' ↪ Fin f) (x : Vec d)
    (hw : ∀ a,W'.eval (normEval N x) a=W.eval (normEval N x) (e a))
    (hd : D'.lin=D.lin.comp (insertAlong e)) (hb : D'.bias=D.bias) :
    mlpResidual act W' D' N x=x+D.bias+
      ∑ a : Fin f',act (W.eval (normEval N x) (e a)) • D.lin (Pi.single (e a) 1) := by
  rw [actual_mlp_sum,hd,hb]
  simp_rw [hw,LinearMap.comp_apply]
  have he : ∀ a : Fin f',insertAlong e (Pi.single a (1:ℝ))=Pi.single (e a) 1 := by
    intro a
    rw [insertAlong_sum,Finset.sum_eq_single a]
    · simp
    · intro b hb hne
      simp [Pi.single_apply,hne]
    · simp
  simp_rw [he]

end
end LTIntRelease.LTabs.A06
