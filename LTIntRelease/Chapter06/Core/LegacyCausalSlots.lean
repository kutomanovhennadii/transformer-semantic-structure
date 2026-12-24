/- Formation and reuse of semantic structures.
In the paper: Section 6.9; Appendix G.1.
Related paper statements: Theorem 668, Proposition 817. -/
import LTIntRelease.Chapter06.Core.LegacyFreshTable

import LTIntRelease.Chapter06.Core.LegacySemanticPhysicalWitness

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {d v q : ℕ}

def semanticMean (i : ℕ) (z : ℕ → V v) : V v :=
  ∑ j ∈ Hardy.mask i, (1/Hardy.N i) • z j

def semanticHead (hq : 0 < q) (Q K : PositionOp q)
    (L : V d →ₗ[ℝ] V v) (O : V v →ₗ[ℝ] V d) : Head d :=
  ⟨q,hq,v,physicalLinearLocal 0,physicalLinearLocal 0,physicalLinearLocal L,
    Q,K,zeroBias,physicalLinearLocal O⟩

def semanticBlock (eps : ℝ) (he : 0 < eps) (H : Head d)
    (F : LocalMap (Fin d) (Fin d)) : Block d :=
  ⟨1,fun _ => H,rms (fun _ => 1) eps he,0,LocalMaps.identity,
    rms (fun _ => 1) eps he,F,LocalMaps.identity⟩

theorem semantic_raw_mean (hq : 0 < q) (Q K : PositionOp q)
    (L : V d →ₗ[ℝ] V v) (O : V v →ₗ[ℝ] V d) (x : State d) (i : ℕ) :
    rawHead (semanticHead hq Q K L O) x i = semanticMean i (fun j => L (x j)) := by
  have hs : ∀ j, score (semanticHead hq Q K L O) i j (x i) (x j) = 0 :=
    fun j => semantic_zero_qk_score _
      (by intro u; simp [semanticHead,physical_linear_local_eval])
      (by intro u; simp [semanticHead,physical_linear_local_eval])
      (fun _ _ => rfl) i j (x i) (x j)
  rw [rawHead,physical_head_vector_sum]
  simp only [semanticMean,physicalWeights,hs,Real.exp_zero,Finset.sum_const,
    nsmul_eq_mul,mul_one,Hardy.card_mask]
  simp only [semanticHead,physical_linear_local_eval]

/- Paper: Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_block_eval (eps : ℝ) (he : 0 < eps)
    (hq : 0 < q) (Q K : PositionOp q)
    (L : V d →ₗ[ℝ] V v) (O : V v →ₗ[ℝ] V d)
    (F : LocalMap (Fin d) (Fin d)) (x : State d) (i : ℕ) :
    blockEval (semanticBlock eps he (semanticHead hq Q K L O) F) x i =
      semanticUpdate eps he F (x i +
        O (semanticMean i (fun j => L (semanticNorm eps he (x j))))) := by
  let H := semanticHead hq Q K L O
  let B := semanticBlock eps he H F
  have ha : attResidual B x i = x i +
      O (semanticMean i (fun j => L (semanticNorm eps he (x j)))) := by
    have hh : headEval H (normalized B x) i =
        O (semanticMean i (fun j => L (semanticNorm eps he (x j)))) := by
      change evalMap (physicalLinearLocal O) (rawHead (semanticHead hq Q K L O)
        (normalized B x) i) = _
      rw [physical_linear_local_eval,semantic_raw_mean]
      rfl
    funext c
    change x i c + (∑ _ : Fin 1, headEval H (normalized B x) i c) + 0 = _
    simp [hh]
  change semanticUpdate eps he F (attResidual B x i) = _
  rw [ha]

def semanticSelect (b : Fin v ↪ Fin d) : V d →ₗ[ℝ] V v where
  toFun x j := x (b j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def semanticInsert (b : Fin v ↪ Fin d) : V v →ₗ[ℝ] V d where
  toFun y := ∑ j, y j • (Pi.single (b j) (1:ℝ) : V d)
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,smul_smul]

theorem semantic_read_insert (b : Fin v ↪ Fin d) (y : V v) (i : Fin v) :
    semanticInsert b y (b i) = y i := by
  simp [semanticInsert,Finset.sum_apply,Pi.single_apply,b.injective.eq_iff]

theorem semantic_insert_off (b : Fin v ↪ Fin d) (y : V v) (c : Fin d)
    (hc : ∀ j, c ≠ b j) : semanticInsert b y c = 0 := by
  simp [semanticInsert,Finset.sum_apply,Pi.single_apply,hc]

theorem semantic_single_mean (i k : ℕ) (hk : k ≤ i)
    (z : ℕ → V v) (hz : ∀ j ≤ i, j ≠ k → z j = 0) :
    semanticMean i z = (1/Hardy.N i) • z k := by
  unfold semanticMean
  apply Finset.sum_eq_single_of_mem k (by simp [Hardy.mask,Nat.lt_succ_iff,hk])
  intro j hj hne
  rw [hz j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj) hne,smul_zero]

/- Paper: Theorem 668 "Two signs for one law" (Section 6.9);
   Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_group_heads {n : ℕ} (H : Fin n → Head d)
    (k : Fin n) (x : State d) (i : ℕ)
    (hz : ∀ j, j ≠ k → ∀ u, evalMap (H j).out u = 0) :
    (∑ j, headEval (H j) x i) = headEval (H k) x i := by
  apply Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
  exact fun j _ hj => hz j hj _

end

end LTIntRelease.LTInt.P05

