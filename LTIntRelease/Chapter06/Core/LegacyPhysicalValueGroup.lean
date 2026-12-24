/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Proposition 660. -/
import LTIntRelease.Chapter06.Core.LegacyLinearResource

import LTIntRelease.Support.Literature.ModernDenseDecoder

namespace LTIntRelease.LTInt.P05

open scoped BigOperators

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel

noncomputable section

def physicalLinearLocal {d v : ℕ} (L : V d →ₗ[ℝ] V v) :
    LocalMap (Fin d) (Fin v) :=
  affine (fun j i=>L (Pi.single i 1) j) (fun _=>0)

theorem physical_linear_local_eval {d v : ℕ} (L : V d →ₗ[ℝ] V v) (x : V d) :
    evalMap (physicalLinearLocal L) x=L x := by
  classical
  have hx : (∑ i : Fin d,x i • (Pi.single i 1 : V d))=x := by
    funext j
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  have hL : L x=∑ i : Fin d,x i • L (Pi.single i 1) := by
    calc
      L x=L (∑ i : Fin d,x i • (Pi.single i 1 : V d)) := congrArg L hx.symm
      _=∑ i : Fin d,x i • L (Pi.single i 1) := by simp [map_sum,map_smul]
  funext j
  rw [physicalLinearLocal,affine_eval,zero_add,hL]
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

def replaceValue {d : ℕ} (h : Head d) (L : V d →ₗ[ℝ] V h.vdim) : Head d :=
  {h with value:=physicalLinearLocal L}

theorem replacement_score_exact {d : ℕ} (h : Head d) (L : V d →ₗ[ℝ] V h.vdim)
    (i j : ℕ) (x y : V d) : score (replaceValue h L) i j x y=score h i j x y := rfl

def physicalWeights (s : Finset ℕ) (z : ℕ→ℝ) (i : ℕ) : ℝ :=
  Real.exp (z i)/(∑ j∈s,Real.exp (z j))

theorem physical_head_vector_sum {v : ℕ} (s : Finset ℕ) (z : ℕ→ℝ) (x : ℕ→V v) :
    headVector s z x=∑ i∈s,physicalWeights s z i • x i := by
  classical
  funext c
  simp only [headVector,headCoord,LTIntRelease.Literature.CausalPrediction.Resources.scalarMean,
    LTIntRelease.Propagation.mean,physicalWeights,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem physical_replacement_head_preserved {d : ℕ} (h : Head d)
    (L L' : V d →ₗ[ℝ] V h.vdim) (O : V h.vdim →ₗ[ℝ] V d) (b : V d)
    (hv : ∀ x,evalMap h.value x=L x)
    (ho : ∀ x,evalMap h.out x=O x+b)
    (he : O.comp L'=O.comp L) (x : State d) (i : ℕ) :
    headEval (replaceValue h L') x i=headEval h x i := by
  change evalMap h.out (rawHead (replaceValue h L') x i)=evalMap h.out (rawHead h x i)
  rw [ho,ho]
  congr 1
  unfold rawHead
  simp_rw [replacement_score_exact,physical_head_vector_sum]
  change O (∑ j∈Hardy.mask i,physicalWeights (Hardy.mask i)
      (fun j=>score h i j (x i) (x j)) j • evalMap (physicalLinearLocal L') (x j))=
    O (∑ j∈Hardy.mask i,physicalWeights (Hardy.mask i)
      (fun j=>score h i j (x i) (x j)) j • evalMap h.value (x j))
  simp only [physical_linear_local_eval,hv,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j hj
  have hc := congrArg (fun f : V d →ₗ[ℝ] V d=>f (x j)) he
  exact congrArg (fun a : V d=>physicalWeights (Hardy.mask i)
    (fun j=>score h i j (x i) (x j)) j • a) hc

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem physical_common_value_head_preserved {d : ℕ} {H J : Type*}
    [AddCommGroup H] [Module ℝ H] (h : Head d)
    (P : V h.vdim →ₗ[ℝ] V h.vdim) (L : V d →ₗ[ℝ] V h.vdim)
    (E : H→ₗ[ℝ] V h.vdim) (A : V d→ₗ[ℝ] H)
    (old : J→V h.vdim →ₗ[ℝ] V d) (j : J) (b : V d)
    (hv : ∀ x,evalMap h.value x=L x) (ho : ∀ x,evalMap h.out x=old j x+b)
    (hP : ∀ j v,old j (P v)=0) (hE : ∀ j u,old j (E u)=0) (x : State d) (i : ℕ) :
    headEval (replaceValue h (sharedValueReplacement P L E A)) x i=headEval h x i :=
  physical_replacement_head_preserved h L _ (old j) b hv ho
    (shared_value_old_consumer P L E A old hP hE j) x i

-- The same replacement is used by all members of each shared group.
-- This theorem also allows unchanged heads elsewhere in the block.

def replaceBlockValues {d : ℕ} (B : DenseDecoder.Block d)
    (L : (j : Fin B.count) → V d →ₗ[ℝ] V (B.heads j).vdim) : DenseDecoder.Block d :=
  {B with heads:=fun j=>replaceValue (B.heads j) (L j)}

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem physical_block_replacement_preserved {d : ℕ} (B : DenseDecoder.Block d)
    (L : (j : Fin B.count) → V d →ₗ[ℝ] V (B.heads j).vdim)
    (h : ∀ j x i,headEval (replaceValue (B.heads j) (L j)) x i=headEval (B.heads j) x i)
    (x : State d) : DenseDecoder.blockEval (replaceBlockValues B L) x=DenseDecoder.blockEval B x := by
  funext i
  have hs : DenseDecoder.headSum (replaceBlockValues B L) x i=DenseDecoder.headSum B x i := by
    funext c
    unfold DenseDecoder.headSum
    change (∑ j : Fin B.count,headEval (replaceValue (B.heads j) (L j))
      (DenseDecoder.normalized B x) i c)=_
    simp_rw [h]
  have hr : DenseDecoder.attResidual (replaceBlockValues B L) x i=
      DenseDecoder.attResidual B x i := by
    funext c
    unfold DenseDecoder.attResidual
    rw [hs]
    rfl
  change evalMap (DenseDecoder.postMap B) (DenseDecoder.attResidual (replaceBlockValues B L) x i)=_
  rw [hr]
  rfl

-- Finite label projections are linear across record coordinates.
-- Commutation does not assert that Q/K also remain fixed after an
-- arbitrary intervention on the full input state.

end

end LTIntRelease.LTInt.P05

