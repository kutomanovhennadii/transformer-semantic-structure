/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernAnchorSimulation

namespace LTIntRelease.Literature.ModernCausal.ReferenceBlocks
open scoped BigOperators
open Classical LocalMaps HeadKernel DenseHeads DenseDecoder AnchorSimulation
noncomputable section

def zeroMatrix (I J : Type*) : J→I→ℝ := fun _ _=>0
def zeros (I : Type*) : I→ℝ := fun _=>0

def zeroFF (d : ℕ) : FFSpec d :=
  ⟨1,zeroMatrix (Fin d) (Fin 1),zeros (Fin 1),zeroMatrix (Fin 1) (Fin d)⟩
def zeroMean (d : ℕ) : MeanSpec d :=
  ⟨zeroMatrix (Fin d) (Fin d),zeros (Fin d)⟩

theorem idealFF_zero (d : ℕ) (u : V d) : idealFF (zeroFF d) u=0 := by
  funext j
  simp [idealFF,zeroFF,zeroMatrix]
theorem decodedFF_zero (d : ℕ) (ε s k : ℝ) (u : V d) :
    decodedFF (zeroFF d) ε s k u=0 := by
  funext j
  simp [decodedFF,zeroFF,zeroMatrix]
theorem idealMean_zero (d : ℕ) (u : State d) (i : ℕ) : idealMean (zeroMean d) u i=0 := by
  funext j
  simp [idealMean,zeroMean,affineValue,zeroMatrix,zeros,Hardy.mean]
theorem decodedMean_zero (d : ℕ) (ε s : ℝ) (u : State d) (i : ℕ) :
    decodedMean (zeroMean d) ε s u i=0 := by
  funext j
  simp [decodedMean,zeroMean,affineValue,zeroMatrix,zeros,Hardy.mean]

def identity_eval {I : Type*} [Fintype I] (x : I→ℝ) : evalMap identity x=x := rfl

-- Exactly one ordinary full-prefix attention head. Q,K are zero affine
-- projections; the actual fixed two-dimensional rotary operators remain.
-- Value and output projections are affine, with zero anchor output.
def uniformHead {d : ℕ} (F : MeanSpec d) (ε s : ℝ) : Head (d+1) where
  qdim := 2
  qdim_pos := by decide
  vdim := d
  query := affine (zeroMatrix (Fin (d+1)) (Fin 2)) (zeros (Fin 2))
  key := affine (zeroMatrix (Fin (d+1)) (Fin 2)) (zeros (Fin 2))
  value := liftRead s (baseDen d ε) F.W F.bias
  qpos := rope 2 (fun _=>true) (fun _=>1)
  kpos := rope 2 (fun _=>true) (fun _=>1)
  bias := zeroBias
  out := affine (fun i=>Fin.cases (fun _=>0) (fun j k=>if k=j then s else 0) i)
    (zeros (Fin (d+1)))

theorem uniform_score {d : ℕ} (F : MeanSpec d) (ε s : ℝ) (i j : ℕ)
    (x y : V (d+1)) : score (uniformHead F ε s) i j x y=0 := by
  unfold score qvec kvec posEval uniformHead scoreScale
  simp [affine_eval,zeroMatrix,zeros,zeroBias]

theorem constant_score_mean (i : ℕ) (f : ℕ→ℝ) :
    headCoord (Hardy.mask i) (fun _=>0) f=Hardy.mean i f := by
  unfold headCoord Hardy.mean
    LTIntRelease.Literature.CausalPrediction.Resources.scalarMean LTIntRelease.Propagation.mean
  simp [Hardy.card_mask,Real.exp_zero]

theorem uniform_raw {d : ℕ} (F : MeanSpec d) (ε s : ℝ) (he:0<ε) (hs:0<s)
    (u : State d) (i : ℕ) :
    rawHead (uniformHead F ε s) (fun j=>normPack ε he s (u j)) i=decodedMean F ε s u i := by
  funext j
  unfold rawHead headVector
  simp_rw [uniform_score]
  rw [constant_score_mean]
  unfold decodedMean
  congr 1
  funext t
  exact liftRead_eval ε he s hs F.W F.bias (u t) j

theorem uniform_output {d : ℕ} (F : MeanSpec d) (ε s : ℝ) (he:0<ε) (hs:0<s)
    (u : State d) (i : ℕ) :
    headEval (uniformHead F ε s) (fun j=>normPack ε he s (u j)) i=
      Fin.cases 0 (fun j=>s*decodedMean F ε s u i j) := by
  unfold headEval
  rw [uniform_raw F ε s he hs u i]
  funext j
  change evalMap (affine (fun j=>Fin.cases (fun _=>0)
    (fun l k=>if k=l then s else 0) j) (zeros (Fin (d+1)))) _ j=_
  rw [affine_eval]
  refine Fin.cases ?_ (fun j=>?_) j
  · simp [zeros]
  · simp [zeros,Finset.sum_ite_eq',ite_mul]

-- Genuine pre-RMSNorm residual block; both branches are ordinary finite
-- attention/SwiGLU modules. Inactive branch is obtained by zero weights.
def referenceBlock {d : ℕ} (F : MeanSpec d) (G : FFSpec d)
    (ε s k : ℝ) (he:0<ε) : Block (d+1) where
  count := 1
  heads := fun _=>uniformHead F ε s
  attNorm := rms (fun _=>1) ε he
  attBias := zeros (Fin (d+1))
  afterAtt := identity
  ffNorm := rms (fun _=>1) ε he
  ff := actualFF G ε s k
  afterFF := identity

def afterMean {d : ℕ} (F : MeanSpec d) (ε s : ℝ) (u : State d) : State d :=
  fun i j=>u i j+decodedMean F ε s u i j
def afterFF {d : ℕ} (G : FFSpec d) (ε s k : ℝ) (u : State d) : State d :=
  fun i j=>u i j+decodedFF G ε s k (u i) j

theorem packed_att {d : ℕ} (F : MeanSpec d) (G : FFSpec d)
    (ε s k : ℝ) (he:0<ε) (hs:0<s) (u : State d) (i : ℕ) :
    attResidual (referenceBlock F G ε s k he) (fun t=>pack s (u t)) i=
      pack s (afterMean F ε s u i) := by
  have hh := uniform_output F ε s he hs u i
  funext j
  unfold attResidual headSum normalized referenceBlock
  simp only [Fin.sum_univ_one,zeros,add_zero]
  change pack s (u i) j+headEval (uniformHead F ε s) (fun t=>normPack ε he s (u t)) i j=_
  rw [hh]
  refine Fin.cases ?_ (fun j=>?_) j
  · simp [pack]
  · simp [pack,afterMean]; ring

theorem packed_block {d : ℕ} (F : MeanSpec d) (G : FFSpec d)
    (ε s k : ℝ) (he:0<ε) (hs:0<s) (hk:0<k) (u : State d) (i : ℕ) :
    blockEval (referenceBlock F G ε s k he) (fun t=>pack s (u t)) i=
      pack s (afterFF G ε s k (afterMean F ε s u) i) := by
  unfold blockEval
  rw [packed_att F G ε s k he hs u i]
  let v := afterMean F ε s u i
  have hh := actualFF_formula G ε s k he hs hk v
  funext j
  change pack s v j+evalMap (actualFF G ε s k) (normPack ε he s v) j=_
  rw [hh]
  refine Fin.cases ?_ (fun j=>?_) j
  · simp [pack]
  · simp [pack,afterFF,decodedFF,v]; ring

inductive Op (d : ℕ)
  | mean (F : MeanSpec d)
  | ff (F : FFSpec d)

def idealStep {d : ℕ} (op : Op d) (u : State d) : State d :=
  match op with
  | .mean F=>fun i j=>u i j+idealMean F u i j
  | .ff F=>fun i j=>u i j+idealFF F (u i) j

def actualStep {d : ℕ} (op : Op d) (ε s k : ℝ) (u : State d) : State d :=
  match op with
  | .mean F=>afterMean F ε s u
  | .ff F=>afterFF F ε s k u

def compileOp {d : ℕ} (op : Op d) (ε s k : ℝ) (he:0<ε) : Block (d+1) :=
  match op with
  | .mean F=>referenceBlock F (zeroFF d) ε s k he
  | .ff F=>referenceBlock (zeroMean d) F ε s k he

theorem compileOp_exact {d : ℕ} (op : Op d) (ε s k : ℝ)
    (he:0<ε) (hs:0<s) (hk:0<k) (u : State d) :
    blockEval (compileOp op ε s k he) (fun t=>pack s (u t))=
      fun i=>pack s (actualStep op ε s k u i) := by
  funext i
  cases op with
  | mean F=>
    rw [compileOp,packed_block F (zeroFF d) ε s k he hs hk u i]
    have hff : afterFF (zeroFF d) ε s k (afterMean F ε s u) i=afterMean F ε s u i := by
      funext j
      show afterMean F ε s u i j+decodedFF (zeroFF d) ε s k (afterMean F ε s u i) j=_
      rw [decodedFF_zero]
      simp
    rw [hff]
    rfl
  | ff F=>
    rw [compileOp,packed_block (zeroMean d) F ε s k he hs hk u i]
    have heq : afterMean (zeroMean d) ε s u=u := by
      funext t j; simp [afterMean,decodedMean_zero]
    rw [heq]
    rfl

def opError {d : ℕ} (op : Op d) (ε s k R : ℝ) (j : Fin d) : ℝ :=
  match op with
  | .mean F=>rhoError d ε s R*affineRadius (F.W j) (F.bias j) R
  | .ff F=>ffError F ε s k R j

theorem op_error {d : ℕ} (op : Op d) (ε s k R : ℝ) (he:0<ε) (hk:0<k) (hR:0≤R)
    (u : State d) (hu:∀ i,Cube R (u i)) (i : ℕ) (j : Fin d) :
    |actualStep op ε s k u i j-idealStep op u i j|≤opError op ε s k R j := by
  cases op with
  | mean F=>
    simp only [actualStep,afterMean,idealStep,opError,add_sub_add_left_eq_sub]
    exact decodedMean_error F ε s R he hR u hu i j
  | ff F=>
    simp only [actualStep,afterFF,idealStep,opError,add_sub_add_left_eq_sub]
    exact decodedFF_error F ε s k R he hk hR (u i) (hu i) j

-- Positive final normalization is common to every output logit.
def finalReadout {d : ℕ} {O : Type*} (r : O→Fin d) (ε s : ℝ) (he:0<ε) :
    LocalMap (Fin (d+1)) O :=
  compose (affine (fun a=>Fin.cases 0 (fun j=>if j=r a then 1/s else 0))
    (fun _=>0)) (rms (fun _=>1) ε he)

theorem finalReadout_eval {d : ℕ} {O : Type*} (r : O→Fin d)
    (ε s : ℝ) (he:0<ε) (hs:0<s) (u : V d) (a : O) :
    evalMap (finalReadout r ε s he) (pack s u) a=u (r a)/den ε s u := by
  change evalMap (affine (fun a=>Fin.cases 0 (fun j=>if j=r a then 1/s else 0))
    (fun _=>0)) (normPack ε he s u) a=_
  rw [affine_eval,Fin.sum_univ_succ]
  simp only [zero_add,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]
  simp_rw [normPack_formula,pack_succ,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  field_simp [ne_of_gt hs,ne_of_gt (den_pos ε s he u)]

theorem finalReadout_margin {d : ℕ} {O : Type*} (r : O→Fin d)
    (ε s : ℝ) (he:0<ε) (hs:0<s) (u : V d) (a : O) (γ : ℝ)
    (hγ:0<γ) (hg:∀ b,b≠a→γ≤u (r a)-u (r b)) :
    Margin (evalMap (finalReadout r ε s he) (pack s u)) a (γ/den ε s u) := by
  intro b hb
  rw [finalReadout_eval r ε s he hs u a,finalReadout_eval r ε s he hs u b,←sub_div]
  exact div_le_div_of_nonneg_right (hg b hb) (den_pos ε s he u).le

end
end LTIntRelease.Literature.ModernCausal.ReferenceBlocks
