/- Shared formal support for the paper results.
In the paper: Section 1.2.
Related paper statements: Proposition 21. -/
import LTIntRelease.Support.LTabs.A03.Homogeneity
import LTIntRelease.Support.LTabs.A03.RoPE

namespace LTIntRelease.LTabs.A03
open scoped BigOperators
open LTIntRelease.LTabs.A02.Modern
noncomputable section

def basisVec {d : ℕ} (a : Fin d) : Vec d := fun j=>if j=a then 1 else 0

def witnessNorm (d : ℕ) (eps : ℝ) (he : 0<eps) : NormSpec d :=
  ⟨.rms,eps,he,fun _=>1,0⟩

def witnessDen (d : ℕ) (eps : ℝ) : ℝ := Real.sqrt (1/(d:ℝ)+eps)

theorem witnessDen_pos (d : ℕ) (eps : ℝ) (he : 0<eps) : 0<witnessDen d eps := by
  unfold witnessDen
  positivity

theorem basis_norm (d : ℕ) (eps : ℝ) (he : 0<eps) (a : Fin d) (j : Fin d) :
    normEval (witnessNorm d eps he) (basisVec a) j =
      (basisVec a j)/witnessDen d eps := by
  have h := congrFun (modern_rms_bridge (witnessNorm d eps he) (basisVec a) rfl rfl) j
  rw [h,LTIntRelease.Literature.ModernCausal.LocalMaps.rms_eval]
  simp [witnessNorm,basisVec,witnessDen]

def zeroAffine (X Y : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] : Affine X Y := ⟨0,0⟩

@[simp] theorem zeroAffine_eval {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (x : X) : (zeroAffine X Y).eval x=0 := by
  simp [zeroAffine,Affine.eval]

def bosValue {d : ℕ} (bos : Fin d) (eps : ℝ) : Affine (Vec d) (Vec 1) :=
  ⟨{ toFun := fun x _=>witnessDen d eps*x bos
     map_add' := by intro x y; funext k; change _ = _; simp [mul_add]
     map_smul' := by intro c x; funext k; simp; ring },0⟩

def scratchOutput {d : ℕ} (scratch : Fin d) : Affine (Fin 1 → Vec 1) (Vec d) :=
  ⟨{ toFun := fun x j=>x 0 0*basisVec scratch j
     map_add' := by intro x y; funext k; simp [add_mul]
     map_smul' := by intro c x; funext k; simp; ring },0⟩

def witnessConfig (n : ℕ) : AttentionConfig n 1 1 1 :=
  { group := fun _=>0
    allowed := fun i=>Finset.Iic i
    allowed_nonempty := fun i=>⟨i,Finset.mem_Iic.mpr le_rfl⟩
    allowed_causal := fun i j hj=>Finset.mem_Iic.mp hj
    qPos := fun _=>LTIntRelease.Literature.ModernCausal.DenseHeads.posIdentity 1
    kPos := fun _=>LTIntRelease.Literature.ModernCausal.DenseHeads.posIdentity 1
    qNorm := fun _=>id
    kNorm := fun _=>id
    scale := 1
    scoreBias := fun _ _ _=>0 }

def witnessBlock {d : ℕ} (bos scratch : Fin d) (eps : ℝ) (he : 0<eps) :
    Block d 1 1 1 1 1 :=
  ⟨witnessNorm d eps he,
    ⟨fun _=>zeroAffine _ _,fun _=>zeroAffine _ _,fun _=>bosValue bos eps,
      scratchOutput scratch⟩,
    witnessNorm d eps he,⟨zeroAffine _ _,zeroAffine _ _,zeroAffine _ _⟩⟩

theorem witness_value {d : ℕ} (bos a : Fin d) (eps : ℝ) (he : 0<eps) (k : Fin 1) :
    (bosValue bos eps).eval (normEval (witnessNorm d eps he) (basisVec a)) k =
      if a=bos then 1 else 0 := by
  change witnessDen d eps * normEval (witnessNorm d eps he) (basisVec a) bos + 0 = _
  rw [basis_norm]
  have hn := ne_of_gt (witnessDen_pos d eps he)
  by_cases h:a=bos <;> simp [basisVec,h,Ne.symm,hn] <;> field_simp

theorem witness_scores {n d : ℕ} (bos scratch : Fin d) (eps : ℝ) (he : 0<eps)
    (a : Fin n → Fin d) (i j : Fin n) :
    (attentionTrace (witnessConfig n) (witnessBlock bos scratch eps he).att
      (witnessNorm d eps he) (fun i=>basisVec (a i))).S 0 i j=0 := by
  have hz : ∀ m : ℕ, LTIntRelease.Literature.ModernCausal.DenseHeads.posEval
      (LTIntRelease.Literature.ModernCausal.DenseHeads.posIdentity 1) m 0 = 0 := by
    intro m; funext b
    unfold LTIntRelease.Literature.ModernCausal.DenseHeads.posEval
    simp
  have hd : ∀ x : Vec 1, LTIntRelease.LTabs.A02.Modern.dot 0 x = 0 := by
    intro x; unfold LTIntRelease.LTabs.A02.Modern.dot; simp
  simp [attentionTrace,evalTrace,witnessConfig,witnessBlock,hz,hd]

theorem full_mask_card {n : ℕ} (i : Fin n) : (Finset.Iic i).card=i.val+1 := by
  first | exact Fin.card_Iic i | simp

theorem witness_weight {n d : ℕ} (bos scratch : Fin d) (eps : ℝ) (he : 0<eps)
    (a : Fin n → Fin d) (i j : Fin n) (hj : j ≤ i) :
    (attentionTrace (witnessConfig n) (witnessBlock bos scratch eps he).att
      (witnessNorm d eps he) (fun i=>basisVec (a i))).A 0 i j=1/((i.val:ℝ)+1) := by
  change LTIntRelease.LTabs.A02.Modern.maskedWeight (Finset.Iic i)
    (fun k => (attentionTrace (witnessConfig n) (witnessBlock bos scratch eps he).att
      (witnessNorm d eps he) (fun i=>basisVec (a i))).S 0 i k) j=_
  simp [LTIntRelease.LTabs.A02.Modern.maskedWeight,Finset.mem_Iic.mpr hj,witness_scores,
    full_mask_card]

theorem witness_aggregate {n d : ℕ} (hn : 0<n) (bos scratch : Fin d)
    (eps : ℝ) (he : 0<eps) (a : Fin n → Fin d)
    (ha : ∀ j,a j=bos ↔ j.val=0) (i : Fin n) (k : Fin 1) :
    (attentionTrace (witnessConfig n) (witnessBlock bos scratch eps he).att
      (witnessNorm d eps he) (fun i=>basisVec (a i))).Z i 0 k=1/((i.val:ℝ)+1) := by
  let z : Fin n := ⟨0,hn⟩
  let T := attentionTrace (witnessConfig n) (witnessBlock bos scratch eps he).att
      (witnessNorm d eps he) (fun i=>basisVec (a i))
  have hv : ∀ j, T.V 0 j k=(if j=z then 1 else 0) := by
    intro j
    change (bosValue bos eps).eval (normEval (witnessNorm d eps he) (basisVec (a j))) k=_
    rw [witness_value]
    have h : a j=bos ↔ j=z := (ha j).trans ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
    by_cases hj : j=z
    · rw [if_pos (h.2 hj),if_pos hj]
    · rw [if_neg (fun e=>hj (h.1 e)),if_neg hj]
  change (∑ j ∈ Finset.Iic i,T.A 0 i j • T.V 0 j) k=_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv]
  have hz : z ≤ i := by change 0 ≤ i.val; omega
  calc
    _ = T.A 0 i z := by simp [Finset.mem_Iic.mpr hz]
    _ = _ := witness_weight bos scratch eps he a i z hz

/- Paper: Proposition 21 "Positional signal of the start token" (Section 1.2). -/
theorem actual_bos_scratch {n d : ℕ} (hn : 0<n) (bos scratch : Fin d)
    (eps : ℝ) (he : 0<eps) (a : Fin n → Fin d)
    (ha : ∀ j,a j=bos ↔ j.val=0) (hs : ∀ j,a j≠scratch) (i : Fin n) :
    blockEval (witnessConfig n) silu (witnessBlock bos scratch eps he)
      (fun i=>basisVec (a i)) i scratch=1/((i.val:ℝ)+1) := by
  have hagg := witness_aggregate hn bos scratch eps he a ha i (0:Fin 1)
  have hz : (basisVec (a i)) scratch=0 := by simp [basisVec,Ne.symm (hs i)]
  -- The feed-forward residual of the witness block is the identity (zero down projection).
  have hff : ∀ y : Vec d, ffResidual silu (witnessBlock bos scratch eps he).ff
      (witnessBlock bos scratch eps he).ffNorm y = y := by
    intro y
    simp [ffResidual,witnessBlock]
  change ffResidual silu (witnessBlock bos scratch eps he).ff
      (witnessBlock bos scratch eps he).ffNorm
      (attentionResidual (witnessConfig n) (witnessBlock bos scratch eps he).att
        (witnessBlock bos scratch eps he).attNorm (fun i=>basisVec (a i)) i) scratch = _
  rw [hff]
  -- Normalize the remaining residual and the exact existing trace.
  change (basisVec (a i)) scratch+
    ((attentionTrace (witnessConfig n) (witnessBlock bos scratch eps he).att
      (witnessNorm d eps he) (fun i=>basisVec (a i))).Z i 0 0 * basisVec scratch scratch + 0)=_
  rw [hz,zero_add,hagg]
  simp [basisVec]

/- Paper: Proposition 21 "Positional signal of the start token" (Section 1.2). -/
theorem actual_bos_distinguishes {n d : ℕ} (hn : 0<n) (bos scratch : Fin d)
    (eps : ℝ) (he : 0<eps) (a : Fin n → Fin d)
    (ha : ∀ j,a j=bos ↔ j.val=0) (hs : ∀ j,a j≠scratch) :
    Function.Injective (fun i => blockEval (witnessConfig n) silu
      (witnessBlock bos scratch eps he) (fun i=>basisVec (a i)) i scratch) := by
  intro i j h
  beta_reduce at h
  rw [actual_bos_scratch hn bos scratch eps he a ha hs i,
    actual_bos_scratch hn bos scratch eps he a ha hs j] at h
  have hi : (i.val+1:ℝ)≠0 := by positivity
  have hj : (j.val+1:ℝ)≠0 := by positivity
  push_cast at h
  field_simp [hi,hj] at h
  exact Fin.ext h.symm

theorem implicit_relative_score (i j : ℝ) :
    (1:ℝ)*j+(-i)*1=j-i := by ring

end
end LTIntRelease.LTabs.A03
