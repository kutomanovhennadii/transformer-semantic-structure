/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexRisk

import LTIntRelease.Support.Literature.ModernReferenceBlocks

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps AnchorSimulation HeadKernel

open scoped BigOperators

noncomputable section

structure IndexAffineHead (d : ℕ) where
  qdim : ℕ
  qpos : 0<qdim
  vdim : ℕ
  Q : Fin qdim→Fin d→ℝ
  K : Fin qdim→Fin d→ℝ
  bQ : Fin qdim→ℝ
  bK : Fin qdim→ℝ
  W : Fin vdim→Fin d→ℝ
  bV : Fin vdim→ℝ
  O : Fin d→Fin vdim→ℝ

def idealIndexScore {d : ℕ} (H : IndexAffineHead d) (x y : V d) : ℝ :=
  (1/Real.sqrt (H.qdim:ℝ))*
    ∑ j,affineValue (H.Q j) (H.bQ j) x*affineValue (H.K j) (H.bK j) y

def physicalIndexHead {d : ℕ} (H : IndexAffineHead d) (eps s : ℝ) :
    Head (d+1) where
  qdim := H.qdim
  qdim_pos := H.qpos
  vdim := H.vdim
  query := liftRead s (baseDen d eps) H.Q H.bQ
  key := liftRead s (baseDen d eps) H.K H.bK
  value := liftRead s (baseDen d eps) H.W H.bV
  qpos := posIdentity H.qdim
  kpos := posIdentity H.qdim
  bias := zeroBias
  out := affine (fun i=>Fin.cases (fun _=>0) (fun j k=>s*H.O j k) i)
    (fun _=>0)

theorem index_pos_identity_eval {d : ℕ} (i : ℕ) (x : V d) :
    posEval (posIdentity d) i x=x := by
  funext a
  unfold posEval posIdentity
  simp [ite_mul]

theorem lifted_index_score_exact {d : ℕ} (H : IndexAffineHead d)
    (eps s : ℝ) (he : 0<eps) (hs : 0<s) (i j : ℕ) (x y : V d) :
    score (physicalIndexHead H eps s) i j
      (normPack eps he s x) (normPack eps he s y)=
      rho eps s x*rho eps s y*idealIndexScore H x y := by
  unfold score qvec kvec scoreScale physicalIndexHead
  simp only [index_pos_identity_eval,zeroBias,add_zero]
  simp_rw [liftRead_eval eps he s hs]
  unfold idealIndexScore
  have h : (∑ k:Fin H.qdim,
      (rho eps s x*affineValue (H.Q k) (H.bQ k) x)*
        (rho eps s y*affineValue (H.K k) (H.bK k) y))=
      (rho eps s x*rho eps s y)*
        ∑ k:Fin H.qdim,affineValue (H.Q k) (H.bQ k) x*
          affineValue (H.K k) (H.bK k) y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h]
  ring

def decodedIndexHead {d : ℕ} (H : IndexAffineHead d) (eps s : ℝ)
    (u : State d) (i : ℕ) : V H.vdim :=
  headVector (Hardy.mask i)
    (fun j=>rho eps s (u i)*rho eps s (u j)*idealIndexScore H (u i) (u j))
    (fun j c=>rho eps s (u j)*affineValue (H.W c) (H.bV c) (u j))

theorem lifted_index_raw_exact {d : ℕ} (H : IndexAffineHead d)
    (eps s : ℝ) (he : 0<eps) (hs : 0<s) (u : State d) (i : ℕ) :
    rawHead (physicalIndexHead H eps s) (fun j=>normPack eps he s (u j)) i=
      decodedIndexHead H eps s u i := by
  unfold rawHead decodedIndexHead
  have hscore := funext (fun j=>lifted_index_score_exact H eps s he hs i j (u i) (u j))
  rw [hscore]
  have hval : (fun j=>evalMap (physicalIndexHead H eps s).value (normPack eps he s (u j))) =
      (fun j c=>rho eps s (u j)*affineValue (H.W c) (H.bV c) (u j)) :=
    funext fun j=>funext fun c=>liftRead_eval eps he s hs H.W H.bV (u j) c
  rw [hval]

def decodedIndexWrite {d : ℕ} (H : IndexAffineHead d) (eps s : ℝ)
    (u : State d) (i : ℕ) : V d :=
  fun j=>∑ k,H.O j k*decodedIndexHead H eps s u i k

theorem lifted_index_write_exact {d : ℕ} (H : IndexAffineHead d)
    (eps s : ℝ) (he : 0<eps) (hs : 0<s) (u : State d) (i : ℕ) :
    headEval (physicalIndexHead H eps s) (fun j=>normPack eps he s (u j)) i=
      Fin.cases 0 (fun j=>s*decodedIndexWrite H eps s u i j) := by
  unfold headEval
  rw [lifted_index_raw_exact H eps s he hs u i]
  funext j
  change evalMap (affine (fun i=>Fin.cases (fun _=>0)
    (fun j k=>s*H.O j k) i) (fun _=>0)) _ j=_
  rw [affine_eval]
  refine Fin.cases ?_ (fun j=>?_) j
  · simp
  · simp only [Fin.cases_succ,zero_add,decodedIndexWrite,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

structure IndexGatedFF (d : ℕ) where
  width : ℕ
  G : Fin width→Fin d→ℝ
  U : Fin width→Fin d→ℝ
  bG : Fin width→ℝ
  bU : Fin width→ℝ
  O : Fin d→Fin width→ℝ

def physicalIndexFF {d : ℕ} (F : IndexGatedFF d) (eps s : ℝ) :
    LocalMap (Fin (d+1)) (Fin (d+1)) :=
  swiglu (liftRead s (baseDen d eps) F.G F.bG)
    (liftRead s (baseDen d eps) F.U F.bU)
    (affine (fun i=>Fin.cases (fun _=>0) (fun j k=>s*F.O j k) i)
      (fun _=>0))

def decodedIndexFF {d : ℕ} (F : IndexGatedFF d) (eps s : ℝ) (u : V d) : V d :=
  fun j=>∑ k,F.O j k*
    (siluValue (rho eps s u*affineValue (F.G k) (F.bG k) u)*
      (rho eps s u*affineValue (F.U k) (F.bU k) u))

theorem lifted_index_ff_exact {d : ℕ} (F : IndexGatedFF d)
    (eps s : ℝ) (he : 0<eps) (hs : 0<s) (u : V d) :
    evalMap (physicalIndexFF F eps s) (normPack eps he s u)=
      Fin.cases 0 (fun j=>s*decodedIndexFF F eps s u j) := by
  unfold physicalIndexFF
  rw [swiglu_eval]
  have hg (k : Fin F.width) :=
    liftRead_eval eps he s hs F.G F.bG u k
  have hu (k : Fin F.width) :=
    liftRead_eval eps he s hs F.U F.bU u k
  funext i
  rw [affine_eval]
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · simp only [Fin.cases_succ,zero_add,decodedIndexFF,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [evalMap] at hg hu
    rw [hg,hu]
    unfold siluValue
    ring

def physicalIndexBlock {d count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (he : 0<eps) : Block (d+1) where
  count := count
  heads := fun h=>physicalIndexHead (H h) eps s
  attNorm := rms (fun _=>1) eps he
  attBias := fun _=>0
  afterAtt := identity
  ffNorm := rms (fun _=>1) eps he
  ff := physicalIndexFF F eps s
  afterFF := identity

def decodedIndexAfterAtt {d count : ℕ} (H : Fin count→IndexAffineHead d)
    (eps s : ℝ) (u : State d) (i : ℕ) : V d :=
  fun j=>u i j+∑ h,decodedIndexWrite (H h) eps s u i j

def decodedIndexBlock {d count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (u : State d) (i : ℕ) : V d :=
  let v := decodedIndexAfterAtt H eps s u i
  v+decodedIndexFF F eps s v

theorem lifted_index_att_residual {d count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (he : 0<eps) (hs : 0<s)
    (u : State d) (i : ℕ) :
    attResidual (physicalIndexBlock H F eps s he) (fun j=>pack s (u j)) i=
      pack s (decodedIndexAfterAtt H eps s u i) := by
  funext j
  unfold attResidual headSum normalized physicalIndexBlock
  simp only [add_zero]
  change pack s (u i) j+∑ h,headEval (physicalIndexHead (H h) eps s)
    (fun t=>normPack eps he s (u t)) i j=_
  simp_rw [lifted_index_write_exact _ eps s he hs u i]
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [pack_zero]
  · simp only [pack_succ,decodedIndexAfterAtt,mul_add,Finset.mul_sum,Fin.cases_succ]

theorem lifted_index_block_exact {d count : ℕ} (H : Fin count→IndexAffineHead d)
    (F : IndexGatedFF d) (eps s : ℝ) (he : 0<eps) (hs : 0<s)
    (u : State d) (i : ℕ) :
    blockEval (physicalIndexBlock H F eps s he) (fun j=>pack s (u j)) i=
      pack s (decodedIndexBlock H F eps s u i) := by
  unfold blockEval
  rw [lifted_index_att_residual H F eps s he hs u i]
  let v := decodedIndexAfterAtt H eps s u i
  have h := lifted_index_ff_exact F eps s he hs v
  funext j
  change pack s v j+evalMap (physicalIndexFF F eps s) (normPack eps he s v) j=_
  rw [h]
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [pack_zero]
  · simp [pack_succ,decodedIndexBlock,v,Pi.add_apply]
    ring

theorem lifted_index_readout_exact {d : ℕ} {T : Type*}
    (W : T→Fin d→ℝ) (b : T→ℝ) (eps s : ℝ)
    (he : 0<eps) (hs : 0<s) (u : V d) (t : T) :
    evalMap (liftRead s (baseDen d eps) W b) (normPack eps he s u) t=
      rho eps s u*affineValue (W t) (b t) u :=
  liftRead_eval eps he s hs W b u t

-- Reuse the existing scale lemma, keeping a polynomial bound on
-- the inverse RMS epsilon. No exponential-in-score constant appears.

theorem index_rho_quadratic {d : ℕ} (eps s R : ℝ) (he : 0<eps)
    (hR : 0≤R) (u : V d) (hu : Cube R u) :
    0≤1-rho eps s u ∧ 1-rho eps s u≤s^2*R^2/eps := by
  have h := rho_error eps s R he hR u hu
  have hr := rho_range eps s he u
  refine ⟨sub_nonneg.mpr hr.2,h.trans ?_⟩
  unfold rhoError baseDen
  rw [Real.sq_sqrt (by positivity)]
  have hd : 0<((d:ℝ)+1)*(1/((d:ℝ)+1)+eps) := by positivity
  apply (div_le_div_iff₀ hd he).mpr
  have h0 : 0≤s^2*R^2 := by positivity
  have h1 : ((d:ℝ)+1)*(1/((d:ℝ)+1)+eps)=(d:ℝ)*eps+1+eps := by
    field_simp
    ring
  rw [h1]
  nlinarith [mul_nonneg h0 he.le]

end

end LTIntRelease.LTInt.P05

