/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A02.Norms
import LTIntRelease.Support.Literature.ModernLocalMaps
import LTIntRelease.Support.Literature.ModernDenseHeads
import LTIntRelease.Support.Literature.ModernDenseDecoder

namespace LTIntRelease.LTabs.A02.Modern
open Set Function
open scoped BigOperators
noncomputable section
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Stream (n d : ℕ) := Fin n → Vec d
abbrev Rotation (d : ℕ) := Vec d ≃ₗ[ℝ] Vec d

def dot {d : ℕ} (x y : Vec d) : ℝ := ∑ i, x i*y i
def Orthogonal {d : ℕ} (c : Rotation d) : Prop := ∀ x y, dot (c x) (c y)=dot x y

def sqMean {d : ℕ} (x : Vec d) : ℝ := dot x x / (d:ℝ)
def mean {d : ℕ} (x : Vec d) : ℝ := (∑ i,x i)/(d:ℝ)
def center {d : ℕ} (x : Vec d) : Vec d := fun i => x i-mean x

def bareRMS {d : ℕ} (eps : ℝ) (x : Vec d) : Vec d :=
  (Real.sqrt (sqMean x+eps))⁻¹ • x
def bareLN {d : ℕ} (eps : ℝ) (x : Vec d) : Vec d := bareRMS eps (center x)

theorem sqMean_nonneg {d : ℕ} (x : Vec d) : 0 ≤ sqMean x := by
  unfold sqMean dot
  exact div_nonneg (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))) (by positivity)

theorem rms_denom_pos {d : ℕ} (eps : ℝ) (he : 0 < eps) (x : Vec d) :
    0 < Real.sqrt (sqMean x+eps) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sqMean_nonneg x) he)

theorem bareRMS_equivariant {d : ℕ} (c : Rotation d) (hc : Orthogonal c)
    (eps : ℝ) (x : Vec d) :
    bareRMS eps (c x)=c (bareRMS eps x) := by
  unfold bareRMS sqMean
  rw [hc x x,map_smul]

theorem bareLN_equivariant {d : ℕ} (c : Rotation d) (hc : Orthogonal c)
    (hcenter : ∀ x, center (c x)=c (center x)) (eps : ℝ) (x : Vec d) :
    bareLN eps (c x)=c (bareLN eps x) := by
  unfold bareLN
  rw [hcenter,bareRMS_equivariant c hc]

-- Compatibility with centering can be checked without assuming LN equivariance.
def ones (d : ℕ) : Vec d := fun _ => 1

theorem dot_ones {d : ℕ} (x : Vec d) : dot (ones d) x=∑ i,x i := by simp [dot,ones]

theorem center_eq {d : ℕ} (x : Vec d) : center x=x-mean x • ones d := by
  funext i
  simp [center,ones]

theorem center_equivariant_of_ones {d : ℕ} (c : Rotation d) (hc : Orthogonal c)
    (s : ℝ) (hs : s*s=1) (h : c (ones d)=s • ones d) (x : Vec d) :
    center (c x)=c (center x) := by
  have hd : s * (∑ i, c x i) = ∑ i,x i := by
    have hp := hc (ones d) x
    rw [h,dot_ones] at hp
    simpa [dot,ones,Finset.mul_sum,mul_assoc] using hp
  have hm : mean (c x)=s*mean x := by
    unfold mean
    have hsum : (∑ i, c x i)=s*(∑ i,x i) := by
      calc
        _ = (s*s)*(∑ i,c x i) := by rw [hs,one_mul]
        _ = s*(s*(∑ i,c x i)) := by ring
        _ = _ := by rw [hd]
    rw [hsum,mul_div_assoc]
  rw [center_eq,center_eq,map_sub,map_smul,h,hm]
  -- after smul_smul both sides carry the same scalar up to commutativity
  rw [smul_smul,mul_comm s (mean x)]

inductive NormKind | identity | rms | layer
  deriving DecidableEq

structure NormSpec (d : ℕ) where
  kind : NormKind
  eps : ℝ
  eps_pos : 0 < eps
  gain : Vec d
  bias : Vec d

def bare {d : ℕ} (N : NormSpec d) (x : Vec d) : Vec d :=
  match N.kind with
  | .identity => x
  | .rms => bareRMS N.eps x
  | .layer => bareLN N.eps x

def diagL {d : ℕ} (a : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun x i := a i*x i
  map_add' x y := by funext i; change a i*(x i+y i)=a i*x i+a i*y i; ring
  map_smul' r x := by funext i; change a i*(r*x i)=r*(a i*x i); ring

@[simp] theorem diagL_apply {d : ℕ} (a x : Vec d) (i : Fin d) :
    diagL a x i=a i*x i := rfl
@[simp] theorem diagL_ones {d : ℕ} (x : Vec d) : diagL (ones d) x=x := by
  funext i
  simp [ones]

def normEval {d : ℕ} (N : NormSpec d) (x : Vec d) : Vec d := diagL N.gain (bare N x)+N.bias

def bareAdmissible {d : ℕ} (c : Rotation d) (N : NormSpec d) : Prop :=
  Orthogonal c ∧ (N.kind = .layer → ∀ x, center (c x)=c (center x))

theorem bare_equivariant {d : ℕ} (c : Rotation d) (N : NormSpec d)
    (h : bareAdmissible c N) (x : Vec d) : bare N (c x)=c (bare N x) := by
  unfold bare
  cases hk : N.kind with
  | identity => rfl
  | rms => exact bareRMS_equivariant c h.1 N.eps x
  | layer => exact bareLN_equivariant c h.1 (h.2 hk) N.eps x

def normA {d : ℕ} (N : NormSpec d) : NormSpec d :=
  { N with gain := ones d, bias := 0 }

def normB {d : ℕ} (c : Rotation d) (N : NormSpec d) (a : Vec d) : NormSpec d :=
  { N with gain := a, bias := c N.bias }

theorem normA_eval {d : ℕ} (N : NormSpec d) (x : Vec d) :
    normEval (normA N) x=bare N x := by
  have h : bare (normA N) x = bare N x := by cases N.kind <;> rfl
  -- use h before normA is unfolded by simp
  unfold normEval
  rw [h]
  simp [normA]

theorem normB_eval {d : ℕ} (c : Rotation d) (N : NormSpec d) (a : Vec d)
    (hc : bareAdmissible c N)
    (ha : ∀ z, diagL a (c z)=c (diagL N.gain z)) (x : Vec d) :
    normEval (normB c N a) (c x)=c (normEval N x) := by
  have h : bare (normB c N a) (c x)=bare N (c x) := by cases N.kind <;> rfl
  unfold normEval
  rw [h,bare_equivariant c N hc, map_add]
  exact congrArg (fun z => z+c N.bias) (ha (bare N x))

def permLinear {d : ℕ} (p : Equiv.Perm (Fin d)) : Rotation d where
  toFun x i := x (p.symm i)
  invFun x i := x (p i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := rfl
  map_smul' a x := rfl

@[simp] theorem permLinear_apply {d : ℕ} (p : Equiv.Perm (Fin d)) (x : Vec d) (i : Fin d) :
    permLinear p x i=x (p.symm i) := rfl

theorem perm_orthogonal {d : ℕ} (p : Equiv.Perm (Fin d)) : Orthogonal (permLinear p) := by
  intro x y
  unfold dot
  simp only [permLinear_apply]
  exact Equiv.sum_comp p.symm (fun i => x i*y i)

theorem perm_center {d : ℕ} (p : Equiv.Perm (Fin d)) (x : Vec d) :
    center (permLinear p x)=permLinear p (center x) := by
  apply center_equivariant_of_ones (permLinear p) (perm_orthogonal p) 1 (by norm_num)
  funext i
  simp [ones]

theorem perm_gain {d : ℕ} (p : Equiv.Perm (Fin d)) (a x : Vec d) :
    diagL (permLinear p a) (permLinear p x)=permLinear p (diagL a x) := by
  funext i
  rfl

theorem perm_norm {d : ℕ} (p : Equiv.Perm (Fin d)) (N : NormSpec d) (x : Vec d) :
    normEval (normB (permLinear p) N (permLinear p N.gain)) (permLinear p x)=
      permLinear p (normEval N x) :=
  normB_eval _ _ _ ⟨perm_orthogonal p,fun _ => perm_center p⟩ (perm_gain p N.gain) x

theorem perm_norm_inverse {d : ℕ} (p : Equiv.Perm (Fin d)) (N : NormSpec d) :
    normB (permLinear p.symm) (normB (permLinear p) N (permLinear p N.gain))
      (permLinear p.symm (permLinear p N.gain))=N := by
  cases N
  simp [normB,permLinear]

section Affine
variable {X Y Z : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

structure Affine (X Y : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] where
  lin : X →ₗ[ℝ] Y
  bias : Y

def Affine.eval (W : Affine X Y) (x : X) : Y := W.lin x+W.bias

def readB (c : X ≃ₗ[ℝ] X) (W : Affine X Y) : Affine X Y :=
  ⟨W.lin.comp c.symm.toLinearMap,W.bias⟩

def writeChange (c : Y ≃ₗ[ℝ] Y) (W : Affine X Y) : Affine X Y :=
  ⟨c.toLinearMap.comp W.lin,c W.bias⟩

theorem readB_eval (c : X ≃ₗ[ℝ] X) (W : Affine X Y) (x : X) :
    (readB c W).eval (c x)=W.eval x := by simp [readB,Affine.eval]

theorem write_eval (c : Y ≃ₗ[ℝ] Y) (W : Affine X Y) (x : X) :
    (writeChange c W).eval x=c (W.eval x) := by simp [writeChange,Affine.eval,map_add]

theorem readB_inverse (c : X ≃ₗ[ℝ] X) (W : Affine X Y) :
    readB c.symm (readB c W)=W := by
  cases W
  simp only [readB,Affine.mk.injEq,and_true]
  ext x
  simp

theorem write_inverse (c : Y ≃ₗ[ℝ] Y) (W : Affine X Y) :
    writeChange c.symm (writeChange c W)=W := by
  cases W
  simp only [writeChange,Affine.mk.injEq]
  refine ⟨?_,?_⟩
  · ext x
    simp
  · simp
end Affine

section Gain
variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

def readA (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y) : Affine (Vec d) Y :=
  ⟨W.lin.comp ((diagL N.gain).comp c.symm.toLinearMap), W.bias+W.lin N.bias⟩

theorem readA_eval (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y)
    (hc : bareAdmissible c N) (x : Vec d) :
    (readA c N W).eval (normEval (normA N) (c x))=W.eval (normEval N x) := by
  rw [normA_eval,bare_equivariant c N hc]
  simp [readA,Affine.eval,normEval,map_add] <;> abel

theorem readA_bias_free (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y)
    (hb : W.bias=0) (h : W.lin N.bias=0) : (readA c N W).bias=0 := by
  simp [readA,hb,h]

def invGain {d : ℕ} (a : Vec d) : Vec d := fun i => (a i)⁻¹

theorem gain_inv_left (a x : Vec d) (ha : ∀ i,a i≠0) :
    diagL (invGain a) (diagL a x)=x := by
  funext i
  simp [invGain,← mul_assoc,inv_mul_cancel₀ (ha i)]

theorem gain_inv_right (a x : Vec d) (ha : ∀ i,a i≠0) :
    diagL a (diagL (invGain a) x)=x := by
  funext i
  simp [invGain,← mul_assoc,mul_inv_cancel₀ (ha i)]

def readAprime (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y) : Affine (Vec d) Y :=
  let L := W.lin.comp ((diagL N.gain).comp (c.symm.toLinearMap.comp (diagL (invGain N.gain))))
  ⟨L,W.bias+W.lin N.bias-L N.bias⟩

theorem readAprime_linear (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y)
    (ha : ∀ i,N.gain i≠0) (z : Vec d) :
    (readAprime c N W).lin (diagL N.gain (c z))=W.lin (diagL N.gain z) := by
  simp [readAprime,gain_inv_left N.gain (c z) ha]

theorem readAprime_eval (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y)
    (hc : bareAdmissible c N) (ha : ∀ i,N.gain i≠0) (x : Vec d) :
    (readAprime c N W).eval (normEval N (c x))=W.eval (normEval N x) := by
  unfold Affine.eval normEval
  rw [bare_equivariant c N hc,map_add,readAprime_linear c N W ha,map_add]
  change _ + _ + (W.bias+W.lin N.bias-(readAprime c N W).lin N.bias) = _
  abel

theorem readAprime_inverse (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y)
    (ha : ∀ i,N.gain i≠0) : readAprime c.symm N (readAprime c N W)=W := by
  have hL : (readAprime c.symm N (readAprime c N W)).lin=W.lin := by
    -- ext on Fin d → ℝ would pass to basis vectors; compare values on all x
    refine LinearMap.ext (fun x => ?_)
    change W.lin (diagL N.gain (c.symm (diagL (invGain N.gain)
      (diagL N.gain (c (diagL (invGain N.gain) x))))))=W.lin x
    rw [gain_inv_left _ _ ha,c.symm_apply_apply,gain_inv_right _ _ ha]
  have hb : (readAprime c.symm N (readAprime c N W)).bias=W.bias := by
    change (W.bias+W.lin N.bias-(readAprime c N W).lin N.bias)+
      (readAprime c N W).lin N.bias-(readAprime c.symm N (readAprime c N W)).lin N.bias=W.bias
    rw [hL]
    abel
  cases h1 : readAprime c.symm N (readAprime c N W) with
  | mk l b =>
    cases W with
    | mk w a =>
      rw [h1] at hL hb
      simp only [Affine.lin,Affine.bias] at hL hb
      rw [hL,hb]

theorem readAprime_bias_free (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) Y)
    (hb : W.bias=0) (hn : N.bias=0) : (readAprime c N W).bias=0 := by
  simp [readAprime,hb,hn]

theorem readB_norm_eval (c : Rotation d) (N : NormSpec d) (a : Vec d)
    (W : Affine (Vec d) Y) (hc : bareAdmissible c N)
    (ha : ∀ z,diagL a (c z)=c (diagL N.gain z)) (x : Vec d) :
    (readB c W).eval (normEval (normB c N a) (c x))=W.eval (normEval N x) := by
  rw [normB_eval c N a hc ha,readB_eval]
end Gain

section Attention
variable {n d q v h g f : ℕ}

-- Positional maps, score bias, group assignment and allowed mask are part of the
-- fixed profile, not transformed weights. RoPE uses the existing PositionOp.
structure AttentionConfig (n q h g : ℕ) where
  group : Fin h → Fin g
  allowed : Fin n → Finset (Fin n)
  allowed_nonempty : ∀ i,(allowed i).Nonempty
  allowed_causal : ∀ i j,j ∈ allowed i → j ≤ i
  qPos : Fin h → LTIntRelease.Literature.ModernCausal.DenseHeads.PositionOp q
  kPos : Fin g → LTIntRelease.Literature.ModernCausal.DenseHeads.PositionOp q
  qNorm : Fin h → Vec q → Vec q
  kNorm : Fin g → Vec q → Vec q
  scale : ℝ
  scoreBias : Fin h → Fin n → Fin n → ℝ

structure AttentionParams (d q v h g : ℕ) where
  query : Fin h → Affine (Vec d) (Vec q)
  key : Fin g → Affine (Vec d) (Vec q)
  value : Fin g → Affine (Vec d) (Vec v)
  output : Affine (Fin h → Vec v) (Vec d)

structure AttentionTrace (n q v h g : ℕ) where
  Q : Fin h → Fin n → Vec q
  K : Fin g → Fin n → Vec q
  V : Fin g → Fin n → Vec v
  S : Fin h → Fin n → Fin n → ℝ
  A : Fin h → Fin n → Fin n → ℝ
  Z : Fin n → Fin h → Vec v

def maskedWeight (mask : Finset (Fin n)) (s : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ mask then Real.exp (s j)/(∑ k ∈ mask,Real.exp (s k)) else 0

theorem masked_denom_pos (mask : Finset (Fin n)) (hm : mask.Nonempty) (s : Fin n → ℝ) :
    0 < ∑ k ∈ mask,Real.exp (s k) :=
  Finset.sum_pos (fun k _ => Real.exp_pos _) hm

theorem maskedWeight_forbidden (mask : Finset (Fin n)) (s : Fin n → ℝ) (j : Fin n)
    (hj : j ∉ mask) : maskedWeight mask s j=0 := by simp [maskedWeight,hj]

def evalTrace (cfg : AttentionConfig n q h g)
    (Q0 : Fin h → Fin n → Vec q) (K0 : Fin g → Fin n → Vec q)
    (V0 : Fin g → Fin n → Vec v) : AttentionTrace n q v h g :=
  let Q := fun a i => LTIntRelease.Literature.ModernCausal.DenseHeads.posEval (cfg.qPos a)
    i.val (cfg.qNorm a (Q0 a i))
  let K := fun a i => LTIntRelease.Literature.ModernCausal.DenseHeads.posEval (cfg.kPos a)
    i.val (cfg.kNorm a (K0 a i))
  let S := fun a i j => cfg.scale*dot (Q a i) (K (cfg.group a) j)+cfg.scoreBias a i j
  let A := fun a i j => maskedWeight (cfg.allowed i) (S a i) j
  ⟨Q,K,V0,S,A,fun i a => ∑ j ∈ cfg.allowed i, A a i j • V0 (cfg.group a) j⟩

def attentionTrace (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (N : NormSpec d) (x : Stream n d) : AttentionTrace n q v h g :=
  evalTrace cfg
    (fun a i => (P.query a).eval (normEval N (x i)))
    (fun a i => (P.key a).eval (normEval N (x i)))
    (fun a i => (P.value a).eval (normEval N (x i)))

def streamChange (c : Rotation d) (x : Stream n d) : Stream n d := fun i => c (x i)

def attentionResidual (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
    (N : NormSpec d) (x : Stream n d) : Stream n d :=
  fun i => x i+P.output.eval ((attentionTrace cfg P N x).Z i)

def changeAttention (c : Rotation d) (P : AttentionParams d q v h g)
    (Q : Fin h → Affine (Vec d) (Vec q)) (K : Fin g → Affine (Vec d) (Vec q))
    (V : Fin g → Affine (Vec d) (Vec v)) : AttentionParams d q v h g :=
  ⟨Q,K,V,writeChange c P.output⟩

theorem trace_change (c : Rotation d) (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N N' : NormSpec d)
    (Q : Fin h → Affine (Vec d) (Vec q)) (K : Fin g → Affine (Vec d) (Vec q))
    (V : Fin g → Affine (Vec d) (Vec v))
    (hQ : ∀ a x,(Q a).eval (normEval N' (c x))=(P.query a).eval (normEval N x))
    (hK : ∀ a x,(K a).eval (normEval N' (c x))=(P.key a).eval (normEval N x))
    (hV : ∀ a x,(V a).eval (normEval N' (c x))=(P.value a).eval (normEval N x))
    (x : Stream n d) :
    attentionTrace cfg (changeAttention c P Q K V) N' (streamChange c x)=attentionTrace cfg P N x := by
  unfold attentionTrace changeAttention streamChange
  congr 1
  · funext a i; exact hQ a (x i)
  · funext a i; exact hK a (x i)
  · funext a i; exact hV a (x i)

theorem attention_residual_change (c : Rotation d) (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N N' : NormSpec d)
    (Q : Fin h → Affine (Vec d) (Vec q)) (K : Fin g → Affine (Vec d) (Vec q))
    (V : Fin g → Affine (Vec d) (Vec v))
    (hQ : ∀ a x,(Q a).eval (normEval N' (c x))=(P.query a).eval (normEval N x))
    (hK : ∀ a x,(K a).eval (normEval N' (c x))=(P.key a).eval (normEval N x))
    (hV : ∀ a x,(V a).eval (normEval N' (c x))=(P.value a).eval (normEval N x))
    (x : Stream n d) :
    attentionResidual cfg (changeAttention c P Q K V) N' (streamChange c x)=
      streamChange c (attentionResidual cfg P N x) := by
  have ht := trace_change c cfg P N N' Q K V hQ hK hV x
  funext i
  -- rewrite the trace with ht before changeAttention is unfolded
  simp only [attentionResidual,ht,streamChange]
  simp only [changeAttention,write_eval,map_add]

-- Equality of the entire trace, not only the head output, makes every interface available.
theorem trace_interfaces {T U : AttentionTrace n q v h g} (he : T=U) :
    T.Q=U.Q ∧ T.K=U.K ∧ T.V=U.V ∧ T.S=U.S ∧ T.A=U.A ∧ T.Z=U.Z := by subst U; simp

theorem traceA (c : Rotation d) (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (hc : bareAdmissible c N) (x : Stream n d) :
    attentionTrace cfg (changeAttention c P (fun a => readA c N (P.query a))
      (fun a => readA c N (P.key a)) (fun a => readA c N (P.value a)))
      (normA N) (streamChange c x)=attentionTrace cfg P N x :=
  trace_change c cfg P N (normA N) _ _ _ (fun a => readA_eval c N _ hc)
    (fun a => readA_eval c N _ hc) (fun a => readA_eval c N _ hc) x

theorem traceAprime (c : Rotation d) (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (hc : bareAdmissible c N)
    (ha : ∀ i,N.gain i≠0) (x : Stream n d) :
    attentionTrace cfg (changeAttention c P (fun a => readAprime c N (P.query a))
      (fun a => readAprime c N (P.key a)) (fun a => readAprime c N (P.value a)))
      N (streamChange c x)=attentionTrace cfg P N x :=
  trace_change c cfg P N N _ _ _ (fun a => readAprime_eval c N _ hc ha)
    (fun a => readAprime_eval c N _ hc ha) (fun a => readAprime_eval c N _ hc ha) x

theorem traceB (p : Equiv.Perm (Fin d)) (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d) :
    attentionTrace cfg (changeAttention (permLinear p) P
      (fun a => readB (permLinear p) (P.query a)) (fun a => readB (permLinear p) (P.key a))
      (fun a => readB (permLinear p) (P.value a)))
      (normB (permLinear p) N (permLinear p N.gain)) (streamChange (permLinear p) x)=
      attentionTrace cfg P N x := by
  apply trace_change
  all_goals intro a z; rw [perm_norm,readB_eval]
end Attention

section FF
variable {d f : ℕ}

structure FFParams (d f : ℕ) where
  gate : Affine (Vec d) (Vec f)
  up : Affine (Vec d) (Vec f)
  down : Affine (Vec f) (Vec d)

def silu (x : ℝ) : ℝ := x/(1+Real.exp (-x))

def gatedHidden (act : ℝ → ℝ) (G U : Vec f) : Vec f := fun j => act (G j)*U j

def ffResidual (act : ℝ → ℝ) (P : FFParams d f) (N : NormSpec d) (x : Vec d) : Vec d :=
  x+P.down.eval (gatedHidden act (P.gate.eval (normEval N x)) (P.up.eval (normEval N x)))

def changeFF (c : Rotation d) (P : FFParams d f) (G U : Affine (Vec d) (Vec f)) : FFParams d f :=
  ⟨G,U,writeChange c P.down⟩

theorem ff_residual_change (c : Rotation d) (act : ℝ → ℝ) (P : FFParams d f)
    (N N' : NormSpec d) (G U : Affine (Vec d) (Vec f))
    (hG : ∀ x,G.eval (normEval N' (c x))=P.gate.eval (normEval N x))
    (hU : ∀ x,U.eval (normEval N' (c x))=P.up.eval (normEval N x)) (x : Vec d) :
    ffResidual act (changeFF c P G U) N' (c x)=c (ffResidual act P N x) := by
  simp only [ffResidual,changeFF,hG,hU,write_eval,map_add]

def mlpResidual (act : ℝ → ℝ) (W : Affine (Vec d) (Vec f))
    (D : Affine (Vec f) (Vec d)) (N : NormSpec d) (x : Vec d) : Vec d :=
  x+D.eval (fun j => act (W.eval (normEval N x) j))

theorem mlp_residual_change (c : Rotation d) (act : ℝ → ℝ)
    (W W' : Affine (Vec d) (Vec f)) (D : Affine (Vec f) (Vec d))
    (N N' : NormSpec d)
    (h : ∀ x,W'.eval (normEval N' (c x))=W.eval (normEval N x)) (x : Vec d) :
    mlpResidual act W' (writeChange c D) N' (c x)=c (mlpResidual act W D N x) := by
  simp only [mlpResidual,h,write_eval,map_add]
end FF

section Block
variable {n d q v h g f : ℕ}
structure Block (d q v h g f : ℕ) where
  attNorm : NormSpec d
  att : AttentionParams d q v h g
  ffNorm : NormSpec d
  ff : FFParams d f

def blockEval (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (x : Stream n d) : Stream n d :=
  fun i => ffResidual act B.ff B.ffNorm (attentionResidual cfg B.att B.attNorm x i)

def blockA (c : Rotation d) (B : Block d q v h g f) : Block d q v h g f :=
  ⟨normA B.attNorm,changeAttention c B.att
    (fun a => readA c B.attNorm (B.att.query a))
    (fun a => readA c B.attNorm (B.att.key a)) (fun a => readA c B.attNorm (B.att.value a)),
    normA B.ffNorm,changeFF c B.ff (readA c B.ffNorm B.ff.gate) (readA c B.ffNorm B.ff.up)⟩

def blockAprime (c : Rotation d) (B : Block d q v h g f) : Block d q v h g f :=
  ⟨B.attNorm,changeAttention c B.att
    (fun a => readAprime c B.attNorm (B.att.query a))
    (fun a => readAprime c B.attNorm (B.att.key a)) (fun a => readAprime c B.attNorm (B.att.value a)),
    B.ffNorm,changeFF c B.ff (readAprime c B.ffNorm B.ff.gate) (readAprime c B.ffNorm B.ff.up)⟩

def blockB (p : Equiv.Perm (Fin d)) (B : Block d q v h g f) : Block d q v h g f :=
  let c := permLinear p
  ⟨normB c B.attNorm (c B.attNorm.gain),changeAttention c B.att
    (fun a => readB c (B.att.query a)) (fun a => readB c (B.att.key a)) (fun a => readB c (B.att.value a)),
    normB c B.ffNorm (c B.ffNorm.gain),changeFF c B.ff (readB c B.ff.gate) (readB c B.ff.up)⟩

theorem blockA_eval (c : Rotation d) (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (ha : bareAdmissible c B.attNorm) (hf : bareAdmissible c B.ffNorm)
    (x : Stream n d) : blockEval cfg act (blockA c B) (streamChange c x)=streamChange c (blockEval cfg act B x) := by
  have hatt := attention_residual_change c cfg B.att B.attNorm (normA B.attNorm)
    (fun a => readA c B.attNorm (B.att.query a)) (fun a => readA c B.attNorm (B.att.key a))
    (fun a => readA c B.attNorm (B.att.value a)) (fun a => readA_eval c B.attNorm _ ha)
    (fun a => readA_eval c B.attNorm _ ha) (fun a => readA_eval c B.attNorm _ ha) x
  funext i
  simp only [blockEval,blockA,hatt,streamChange]
  exact ff_residual_change c act B.ff B.ffNorm (normA B.ffNorm) _ _
    (readA_eval c B.ffNorm _ hf) (readA_eval c B.ffNorm _ hf) _

theorem blockAprime_eval (c : Rotation d) (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (ha : bareAdmissible c B.attNorm) (hf : bareAdmissible c B.ffNorm)
    (hna : ∀ i,B.attNorm.gain i≠0) (hnf : ∀ i,B.ffNorm.gain i≠0)
    (x : Stream n d) : blockEval cfg act (blockAprime c B) (streamChange c x)=streamChange c (blockEval cfg act B x) := by
  have hatt := attention_residual_change c cfg B.att B.attNorm B.attNorm
    (fun a => readAprime c B.attNorm (B.att.query a)) (fun a => readAprime c B.attNorm (B.att.key a))
    (fun a => readAprime c B.attNorm (B.att.value a)) (fun a => readAprime_eval c B.attNorm _ ha hna)
    (fun a => readAprime_eval c B.attNorm _ ha hna) (fun a => readAprime_eval c B.attNorm _ ha hna) x
  funext i
  simp only [blockEval,blockAprime,hatt,streamChange]
  exact ff_residual_change c act B.ff B.ffNorm B.ffNorm _ _
    (readAprime_eval c B.ffNorm _ hf hnf) (readAprime_eval c B.ffNorm _ hf hnf) _

theorem blockB_eval (p : Equiv.Perm (Fin d)) (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (x : Stream n d) :
    blockEval cfg act (blockB p B) (streamChange (permLinear p) x)=
      streamChange (permLinear p) (blockEval cfg act B x) := by
  -- permLinear p is written out: simp does not match a let-bound abbreviation
  -- against the unfolded blockB.
  have hatt := attention_residual_change (permLinear p) cfg B.att B.attNorm
    (normB (permLinear p) B.attNorm (permLinear p B.attNorm.gain))
    (fun a => readB (permLinear p) (B.att.query a)) (fun a => readB (permLinear p) (B.att.key a))
    (fun a => readB (permLinear p) (B.att.value a))
    (fun a z => by rw [perm_norm,readB_eval])
    (fun a z => by rw [perm_norm,readB_eval])
    (fun a z => by rw [perm_norm,readB_eval]) x
  funext i
  simp only [blockEval,blockB,hatt,streamChange]
  exact ff_residual_change (permLinear p) act B.ff B.ffNorm
    (normB (permLinear p) B.ffNorm (permLinear p B.ffNorm.gain))
    (readB (permLinear p) B.ff.gate) (readB (permLinear p) B.ff.up)
    (fun z => by rw [perm_norm,readB_eval]) (fun z => by rw [perm_norm,readB_eval]) _

def postNormEval (N : Option (NormSpec d)) (x : Vec d) : Vec d :=
  match N with
  | none => x
  | some M => normEval M x

def postNormB (p : Equiv.Perm (Fin d)) (N : Option (NormSpec d)) : Option (NormSpec d) :=
  N.map (fun M => normB (permLinear p) M (permLinear p M.gain))

theorem postNormB_eval (p : Equiv.Perm (Fin d)) (N : Option (NormSpec d)) (x : Vec d) :
    postNormEval (postNormB p N) (permLinear p x)=permLinear p (postNormEval N x) := by
  cases N with
  | none => rfl
  | some M => exact perm_norm p M x

def blockWithPost (cfg : AttentionConfig n q h g) (act : ℝ → ℝ) (B : Block d q v h g f)
    (afterAtt afterFF : Option (NormSpec d)) (x : Stream n d) : Stream n d :=
  fun i => postNormEval afterFF (ffResidual act B.ff B.ffNorm
    (postNormEval afterAtt (attentionResidual cfg B.att B.attNorm x i)))

theorem blockWithPost_B (p : Equiv.Perm (Fin d)) (cfg : AttentionConfig n q h g) (act : ℝ → ℝ)
    (B : Block d q v h g f) (afterAtt afterFF : Option (NormSpec d)) (x : Stream n d) :
    blockWithPost cfg act (blockB p B) (postNormB p afterAtt) (postNormB p afterFF)
      (streamChange (permLinear p) x)=streamChange (permLinear p)
        (blockWithPost cfg act B afterAtt afterFF x) := by
  -- as in blockB_eval: permLinear p written out instead of a let-bound c
  have hatt := attention_residual_change (permLinear p) cfg B.att B.attNorm
    (normB (permLinear p) B.attNorm (permLinear p B.attNorm.gain))
    (fun a => readB (permLinear p) (B.att.query a)) (fun a => readB (permLinear p) (B.att.key a))
    (fun a => readB (permLinear p) (B.att.value a))
    (fun a z => by rw [perm_norm,readB_eval])
    (fun a z => by rw [perm_norm,readB_eval])
    (fun a z => by rw [perm_norm,readB_eval]) x
  funext i
  simp only [blockWithPost,blockB,hatt,streamChange,postNormB_eval]
  rw [ff_residual_change (permLinear p) act B.ff B.ffNorm
    (normB (permLinear p) B.ffNorm (permLinear p B.ffNorm.gain))
    (readB (permLinear p) B.ff.gate) (readB (permLinear p) B.ff.up)
    (fun z => by rw [perm_norm,readB_eval]) (fun z => by rw [perm_norm,readB_eval]),postNormB_eval]
end Block

section Model
variable {n d : ℕ} {A O : Type*}

def embedInput (E : A → Vec d) (pos : Stream n d) (tokens : Fin n → A) : Stream n d :=
  fun i => E (tokens i)+pos i

theorem embedding_change (c : Rotation d) (E : A → Vec d) (pos : Stream n d) (tokens : Fin n → A) :
    embedInput (fun a => c (E a)) (streamChange c pos) tokens =
      streamChange c (embedInput E pos tokens) := by funext i; simp [embedInput,streamChange,map_add]

theorem embedding_fixed_features (c : Rotation d) (E : A → Vec d) (pos : Stream n d)
    (hp : ∀ i,c (pos i)=pos i) (tokens : Fin n → A) :
    embedInput (fun a => c (E a)) pos tokens=streamChange c (embedInput E pos tokens) := by
  have hh : streamChange c pos=pos := funext hp
  calc
    _ = embedInput (fun a => c (E a)) (streamChange c pos) tokens := by rw [hh]
    _ = _ := embedding_change c E pos tokens

-- Each layer can have different q/v/h/g/f; fixed config includes actual mask,
-- RoPE, group map and activation, shared between both parameter instances.
def modelRun (q v h g f : ℕ → ℕ) (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l))
    (act : ℕ → ℝ → ℝ) (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l))
    (L : ℕ) (x : Stream n d) : Stream n d :=
  LTIntRelease.LTabs.A01.simpleRun (X:=fun _ => Stream n d)
    (fun l => blockEval (cfg l) (act l) (B l)) L x

theorem modelRun_change (c : Rotation d) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B B' : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ)
    (hc : ∀ l < L, ∀ x, blockEval (cfg l) (act l) (B' l) (streamChange c x)=
      streamChange c (blockEval (cfg l) (act l) (B l) x)) (x : Stream n d) :
    modelRun q v h g f cfg act B' L (streamChange c x)=streamChange c (modelRun q v h g f cfg act B L x) := by
  symm
  apply LTIntRelease.LTabs.A01.commute_run
  intro l hl
  exact (hc l hl _).symm

theorem modelRun_A (c : Rotation d) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ)
    (ha : ∀ l < L,bareAdmissible c (B l).attNorm)
    (hf : ∀ l < L,bareAdmissible c (B l).ffNorm) (x : Stream n d) :
    modelRun q v h g f cfg act (fun l => blockA c (B l)) L (streamChange c x)=
      streamChange c (modelRun q v h g f cfg act B L x) :=
  modelRun_change c q v h g f cfg act B _ L
    (fun l hl => blockA_eval c (cfg l) (act l) (B l) (ha l hl) (hf l hl)) x

theorem modelRun_Aprime (c : Rotation d) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ)
    (ha : ∀ l < L,bareAdmissible c (B l).attNorm)
    (hf : ∀ l < L,bareAdmissible c (B l).ffNorm)
    (hna : ∀ l < L,∀ i,(B l).attNorm.gain i≠0) (hnf : ∀ l < L,∀ i,(B l).ffNorm.gain i≠0)
    (x : Stream n d) :
    modelRun q v h g f cfg act (fun l => blockAprime c (B l)) L (streamChange c x)=
      streamChange c (modelRun q v h g f cfg act B L x) :=
  modelRun_change c q v h g f cfg act B _ L
    (fun l hl => blockAprime_eval c (cfg l) (act l) (B l) (ha l hl) (hf l hl) (hna l hl) (hnf l hl)) x

theorem modelRun_B (p : Equiv.Perm (Fin d)) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ) (x : Stream n d) :
    modelRun q v h g f cfg act (fun l => blockB p (B l)) L (streamChange (permLinear p) x)=
      streamChange (permLinear p) (modelRun q v h g f cfg act B L x) :=
  modelRun_change (permLinear p) q v h g f cfg act B _ L
    (fun l _ => blockB_eval p (cfg l) (act l) (B l)) x

-- Tied head is computed from the SAME embedding table, not a separate parameter.
def tiedLogit (E : A → Vec d) (bias : A → ℝ) (N : NormSpec d) (x : Vec d) (a : A) : ℝ :=
  dot (E a) (normEval N x)+bias a

theorem tied_readout_B (p : Equiv.Perm (Fin d)) (E : A → Vec d)
    (bias : A → ℝ) (N : NormSpec d) (x : Vec d) (a : A) :
    tiedLogit (fun a => permLinear p (E a)) bias (normB (permLinear p) N (permLinear p N.gain))
      (permLinear p x) a=tiedLogit E bias N x a := by
  unfold tiedLogit
  rw [perm_norm,perm_orthogonal p]

theorem full_logits_B (p : Equiv.Perm (Fin d)) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ)
    (E : A → Vec d) (pos : Stream n d) (tokens : Fin n → A) (bias : A → ℝ)
    (N : NormSpec d) (i : Fin n) (a : A) :
    tiedLogit (fun a => permLinear p (E a)) bias (normB (permLinear p) N (permLinear p N.gain))
      (modelRun q v h g f cfg act (fun l => blockB p (B l)) L
        (embedInput (fun a => permLinear p (E a)) (streamChange (permLinear p) pos) tokens) i) a =
    tiedLogit E bias N (modelRun q v h g f cfg act B L (embedInput E pos tokens) i) a := by
  rw [embedding_change,modelRun_B]
  exact tied_readout_B p E bias N _ a

theorem full_logits_A (c : Rotation d) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ)
    (ha : ∀ l < L,bareAdmissible c (B l).attNorm) (hf : ∀ l < L,bareAdmissible c (B l).ffNorm)
    (E : A → Vec d) (pos : Stream n d) (tokens : Fin n → A)
    [AddCommGroup O] [Module ℝ O] (W : Affine (Vec d) O) (N : NormSpec d)
    (hn : bareAdmissible c N) (i : Fin n) :
    (readA c N W).eval (normEval (normA N)
      (modelRun q v h g f cfg act (fun l => blockA c (B l)) L
        (embedInput (fun a => c (E a)) (streamChange c pos) tokens) i)) =
    W.eval (normEval N (modelRun q v h g f cfg act B L (embedInput E pos tokens) i)) := by
  rw [embedding_change,modelRun_A c q v h g f cfg act B L ha hf]
  exact readA_eval c N W hn _

theorem full_logits_Aprime (c : Rotation d) (q v h g f : ℕ → ℕ)
    (cfg : ∀ l, AttentionConfig n (q l) (h l) (g l)) (act : ℕ → ℝ → ℝ)
    (B : ∀ l, Block d (q l) (v l) (h l) (g l) (f l)) (L : ℕ)
    (ha : ∀ l < L,bareAdmissible c (B l).attNorm) (hf : ∀ l < L,bareAdmissible c (B l).ffNorm)
    (hna : ∀ l < L,∀ i,(B l).attNorm.gain i≠0) (hnf : ∀ l < L,∀ i,(B l).ffNorm.gain i≠0)
    (E : A → Vec d) (pos : Stream n d) (tokens : Fin n → A)
    [AddCommGroup O] [Module ℝ O] (W : Affine (Vec d) O) (N : NormSpec d)
    (hn : bareAdmissible c N) (hng : ∀ i,N.gain i≠0) (i : Fin n) :
    (readAprime c N W).eval (normEval N
      (modelRun q v h g f cfg act (fun l => blockAprime c (B l)) L
        (embedInput (fun a => c (E a)) (streamChange c pos) tokens) i)) =
    W.eval (normEval N (modelRun q v h g f cfg act B L (embedInput E pos tokens) i)) := by
  rw [embedding_change,modelRun_Aprime c q v h g f cfg act B L ha hf hna hnf]
  exact readAprime_eval c N W hn hng _
end Model

-- Existing verified local-map formulas: a semantic bridge for the normalizers.
theorem modern_rms_bridge {d : ℕ} (N : NormSpec d) (x : Vec d)
    (hk : N.kind = .rms) (hb : N.bias=0) :
    normEval N x = LTIntRelease.Literature.ModernCausal.LocalMaps.evalMap
      (LTIntRelease.Literature.ModernCausal.LocalMaps.rms N.gain N.eps N.eps_pos) x := by
  funext i
  rw [LTIntRelease.Literature.ModernCausal.LocalMaps.rms_eval]
  simp [normEval,bare,hk,hb,bareRMS,sqMean,dot,Fintype.card_fin,pow_two,div_eq_mul_inv]
  ring

theorem modern_layer_bridge {d : ℕ} (N : NormSpec d) (x : Vec d)
    (hk : N.kind = .layer) :
    normEval N x = LTIntRelease.Literature.ModernCausal.LocalMaps.evalMap
      (LTIntRelease.Literature.ModernCausal.LocalMaps.layerNorm N.gain N.bias N.eps N.eps_pos) x := by
  have hc : LTIntRelease.Literature.ModernCausal.LocalMaps.evalMap
      (LTIntRelease.Literature.ModernCausal.LocalMaps.center (I:=Fin d)) x=center x := by
    funext j
    rw [LTIntRelease.Literature.ModernCausal.LocalMaps.center_eval]
    simp [center,mean,Fintype.card_fin]
  funext i
  rw [LTIntRelease.Literature.ModernCausal.LocalMaps.layerNorm_eval,hc]
  simp [normEval,bare,hk,bareLN,bareRMS,sqMean,dot,Fintype.card_fin,pow_two,div_eq_mul_inv]
  ring

section InverseAndResources
variable {n d q v h g f : ℕ}

theorem permLinear_inverse (p : Equiv.Perm (Fin d)) : (permLinear p).symm=permLinear p.symm := by
  ext x i
  rfl

theorem affine_ext {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (W W' : Affine X Y) (hL : W.lin=W'.lin) (hb : W.bias=W'.bias) : W=W' := by
  cases W
  cases W'
  simp_all

theorem changeAttention_inverse (p : Equiv.Perm (Fin d)) (P : AttentionParams d q v h g) :
    let c := permLinear p
    let P' := changeAttention c P (fun a => readB c (P.query a))
      (fun a => readB c (P.key a)) (fun a => readB c (P.value a))
    changeAttention c.symm P' (fun a => readB c.symm (P'.query a))
      (fun a => readB c.symm (P'.key a)) (fun a => readB c.symm (P'.value a))=P := by
  cases P
  simp [changeAttention,readB_inverse,write_inverse]

theorem blockB_inverse (p : Equiv.Perm (Fin d)) (B : Block d q v h g f) :
    blockB p.symm (blockB p B)=B := by
  -- perm_norm_inverse restated with (permLinear p).symm, the form produced by
  -- ← permLinear_inverse, which readB_inverse and write_inverse need
  have hN : ∀ N : NormSpec d,
      normB (permLinear p).symm (normB (permLinear p) N (permLinear p N.gain))
        ((permLinear p).symm (normB (permLinear p) N (permLinear p N.gain)).gain) = N := by
    intro N
    rw [permLinear_inverse]
    exact perm_norm_inverse p N
  cases B
  simp [blockB,← permLinear_inverse,changeAttention,changeFF,hN,
    readB_inverse,write_inverse]

theorem blockAprime_inverse (c : Rotation d) (B : Block d q v h g f)
    (ha : ∀ i,B.attNorm.gain i≠0) (hf : ∀ i,B.ffNorm.gain i≠0) :
    blockAprime c.symm (blockAprime c B)=B := by
  cases B
  simp [blockAprime,changeAttention,changeFF,readAprime_inverse _ _ _ ha,
    readAprime_inverse _ _ _ hf,write_inverse]

-- Every layer retains its typed slots. Bias restrictions can be carried as
-- equalities; no new slot is introduced by the transformations.
def affineSlots (din dout : ℕ) (hasBias : Bool) : ℕ :=
  din*dout + if hasBias then dout else 0

def attentionSlots (d q v h g : ℕ) (bias : Bool) : ℕ :=
  h*affineSlots d q bias + g*affineSlots d q bias + g*affineSlots d v bias +
    affineSlots (h*v) d bias

theorem attentionSlots_shared {d q v h g : ℕ} (cfg : AttentionConfig n q h g)
    (bias : Bool) (P : AttentionParams d q v h g) :
    attentionSlots d q v h g bias =
      h*affineSlots d q bias + g*affineSlots d q bias + g*affineSlots d v bias +
        affineSlots (h*v) d bias := rfl

theorem readB_bias_preserved {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (c : Rotation d) (W : Affine (Vec d) Y) : (readB c W).bias=W.bias := rfl

theorem write_zero_bias {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : Rotation d) (W : Affine X (Vec d)) (hb : W.bias=0) :
    (writeChange c W).bias=0 := by simp [writeChange,hb]

theorem shared_reader_A {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (c : Rotation d) (N : NormSpec d) (W W' : Affine (Vec d) Y) (h : W=W') :
    readA c N W=readA c N W' := congrArg (readA c N) h

theorem shared_reader_Aprime {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (c : Rotation d) (N : NormSpec d) (W W' : Affine (Vec d) Y) (h : W=W') :
    readAprime c N W=readAprime c N W' := congrArg (readAprime c N) h

theorem shared_reader_B {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (c : Rotation d) (W W' : Affine (Vec d) Y) (h : W=W') :
    readB c W=readB c W' := congrArg (readB c) h
end InverseAndResources

section MatrixCoordinates
variable {d e : ℕ}

-- The continuous parameter coordinates of one reader, not extra model slots.
abbrev ReaderCoordinates (d e : ℕ) := (Vec d × Vec d) × ((Fin e → Fin d → ℝ) × Vec e)
def readerGainDomain (d e : ℕ) : Set (ReaderCoordinates d e) :=
  {p | ∀ j, p.1.1 j ≠ 0}

def readerAprimeCoeff (c : Rotation d) (p : ReaderCoordinates d e) (i : Fin e) (j : Fin d) : ℝ :=
  (∑ k, p.2.1 i k * p.1.1 k * c.symm (Pi.single j 1) k) * (p.1.1 j)⁻¹

def readerAprimeBias (c : Rotation d) (p : ReaderCoordinates d e) (i : Fin e) : ℝ :=
  p.2.2 i + (∑ k, p.2.1 i k*p.1.2 k) -
    ∑ k, readerAprimeCoeff c p i k*p.1.2 k

def readerCoordinates (N : NormSpec d) (W : Affine (Vec d) (Vec e)) : ReaderCoordinates d e :=
  ((N.gain,N.bias),((fun i j => W.lin (Pi.single j 1) i),W.bias))

theorem linear_basis_sum (x : Vec d) : (∑ j : Fin d, x j • (Pi.single j (1:ℝ) : Vec d))=x := by
  classical
  funext k
  simp [Finset.sum_apply,Pi.single_apply]

theorem linear_entry_eval (W : Vec d →ₗ[ℝ] Vec e) (x : Vec d) (i : Fin e) :
    W x i=∑ j, W (Pi.single j 1) i*x j := by
  calc
    _ = W (∑ j : Fin d, x j • (Pi.single j (1:ℝ) : Vec d)) i := by rw [linear_basis_sum]
    _ = _ := by simp [map_sum,map_smul,Finset.sum_apply,mul_comm]

theorem readAprime_coeff_formula (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) (Vec e))
    (i : Fin e) (j : Fin d) :
    (readAprime c N W).lin (Pi.single j 1) i=readerAprimeCoeff c (readerCoordinates N W) i j := by
  classical
  have h : diagL (invGain N.gain) (Pi.single j 1)=(N.gain j)⁻¹ • (Pi.single j (1:ℝ) : Vec d) := by
    funext k
    by_cases hk : k=j
    · subst k; simp [invGain]
    · simp [Pi.single_apply,hk,Ne.symm hk,invGain]
  change W.lin (diagL N.gain (c.symm (diagL (invGain N.gain) (Pi.single j 1)))) i=_
  rw [h,map_smul,map_smul,map_smul,Pi.smul_apply,linear_entry_eval]
  simp [readerAprimeCoeff,readerCoordinates,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem readAprime_bias_formula (c : Rotation d) (N : NormSpec d) (W : Affine (Vec d) (Vec e)) (i : Fin e) :
    (readAprime c N W).bias i=readerAprimeBias c (readerCoordinates N W) i := by
  change W.bias i+W.lin N.bias i-(readAprime c N W).lin N.bias i=_
  rw [linear_entry_eval W.lin,linear_entry_eval (readAprime c N W).lin]
  simp [readerAprimeBias,readerCoordinates,readAprime_coeff_formula]

-- Smoothness on the actual open nonzero-gain coordinates; C is fixed.
theorem readerAprimeCoeff_C1 (c : Rotation d) (i : Fin e) (j : Fin d) :
    ContDiffOn ℝ 1 (fun p : ReaderCoordinates d e => readerAprimeCoeff c p i j)
      (readerGainDomain d e) := by
  -- fun_prop of this Mathlib has no rules for coordinate evaluation and Finset.sum;
  -- the same smoothness is assembled from contDiff_apply and ContDiffOn.sum.
  have hgain : ContDiffOn ℝ 1 (fun p : ReaderCoordinates d e => p.1.1 j) (readerGainDomain d e) :=
    ((contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  have hInv := hgain.inv (fun p hp => hp j)
  unfold readerAprimeCoeff
  apply ContDiffOn.mul _ hInv
  apply ContDiffOn.sum
  intro k _
  exact ((((contDiff_apply_apply ℝ ℝ i k).comp (contDiff_fst.comp contDiff_snd)).mul
    ((contDiff_apply ℝ ℝ k).comp (contDiff_fst.comp contDiff_fst))).mul contDiff_const).contDiffOn

theorem readerAprimeBias_C1 (c : Rotation d) (i : Fin e) :
    ContDiffOn ℝ 1 (fun p : ReaderCoordinates d e => readerAprimeBias c p i)
      (readerGainDomain d e) := by
  have h : ∀ j, ContDiffOn ℝ 1 (fun p : ReaderCoordinates d e => readerAprimeCoeff c p i j)
      (readerGainDomain d e) := fun j => readerAprimeCoeff_C1 c i j
  unfold readerAprimeBias
  -- assembled explicitly for the same reason as in readerAprimeCoeff_C1
  apply ContDiffOn.sub
  · apply ContDiffOn.add
    · exact ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    · apply ContDiffOn.sum
      intro k _
      exact (((contDiff_apply_apply ℝ ℝ i k).comp (contDiff_fst.comp contDiff_snd)).mul
        ((contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_fst))).contDiffOn
  · apply ContDiffOn.sum
    intro k _
    exact (h k).mul ((contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
end MatrixCoordinates

end
end LTIntRelease.LTabs.A02.Modern
