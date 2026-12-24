/- Formation and reuse of semantic structures.
In the paper: Section 6.9; Appendix G.1.
Related paper statements: Theorem 668, Lemma 816, Proposition 817. -/
import LTIntRelease.Chapter06.Core.LegacySemanticSmoothInterpolation

import LTIntRelease.Support.Literature.ModernDenseHeads

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps HeadKernel

open scoped BigOperators InnerProductSpace

noncomputable section

-- Actual value slot: arbitrary fixed positional action on Q and K.
-- At the witness both projected vectors vanish, so fixed RoPE is
-- allowed and no trainable positional oracle is needed.

theorem semantic_zero_qk_score {d : ℕ} (H : Head d)
    (hQ : ∀ x,evalMap H.query x=0)
    (hK : ∀ x,evalMap H.key x=0)
    (hb : ∀ i j,H.bias.eval i j=0)
    (i j : ℕ) (x y : V d) :
    score H i j x y=0 := by
  unfold score qvec kvec posEval
  rw [hQ,hK,hb]
  simp

-- All H coordinates are actually stored at the same selected value
-- group; their cross moments are computed in the declared measure.

def semanticValueMoment {X : Type*} [Fintype X] {r : ℕ}
    (mu : X→ℝ) (h v : X→Fin r→ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j=>∑ x,mu x*h x j*v x i

/- Paper: Lemma 816 "Rank on natural prefixes" (Appendix G.1). -/
theorem semantic_value_orthonormal_minor {X : Type*} [Fintype X] {r : ℕ}
    (mu : X→ℝ) (h v : X→Fin r→ℝ) (s : ℝ)
    (hh : ∀ i j,∑ x,mu x*h x i*h x j=if i=j then 1 else 0)
    (hv : ∀ x i,v x i=s*h x i) :
    semanticValueMoment mu h v=s • (1:Matrix (Fin r) (Fin r) ℝ) := by
  ext i j
  unfold semanticValueMoment
  simp_rw [hv]
  calc
    _=s*(∑ x,mu x*h x i*h x j) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _=_ := by rw [hh]; simp [Matrix.one_apply]

/- Paper: Theorem 668 "Two signs for one law" (Section 6.9);
   Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_value_minor_nonzero {X : Type*} [Fintype X] {r : ℕ}
    (mu : X→ℝ) (h v : X→Fin r→ℝ) (s : ℝ) (hs : s≠0)
    (hh : ∀ i j,∑ x,mu x*h x i*h x j=if i=j then 1 else 0)
    (hv : ∀ x i,v x i=s*h x i) :
    (semanticValueMoment mu h v).det≠0 := by
  rw [semantic_value_orthonormal_minor mu h v s hh hv,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ hs

-- In a full centered class space, the basis cannot vanish at a
-- positive-mass class when another class has positive mass.

/- Paper: Theorem 668 "Two signs for one law" (Section 6.9). -/
theorem semantic_centered_class_nonzero {S : Type*} [Fintype S]
    [DecidableEq S] (p : S→ℝ) (hp : ∑ s,p s=1) (s : S)
    (hs : p s<1) :
    (∑ t,p t*((if t=s then 1 else 0)-p s))=0 ∧
      ((if s=s then (1:ℝ) else 0)-p s)≠0 := by
  constructor
  · simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
    classical
    simp [mul_ite,Finset.sum_ite_eq',sub_self]
  · simp
    linarith

-- Exact signs of the original declared group, with the same
-- natural contrast in both parameter witnesses.

/- Paper: Theorem 668 "Two signs for one law" (Section 6.9). -/
theorem semantic_opposite_group_reactions {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E) (hq : 0<‖q‖) :
    ⟪(‖q‖⁻¹:ℝ) • q,q-0⟫_ℝ=‖q‖ ∧
    ⟪(‖q‖⁻¹:ℝ) • q,q-(2:ℝ) • q⟫_ℝ= -‖q‖ := by
  have h2 : ⟪q,q⟫_ℝ=‖q‖^2 := real_inner_self_eq_norm_sq q
  have hneg : q-(2:ℝ) • q= -q := by module
  rw [sub_zero,hneg,real_inner_smul_left,real_inner_smul_left,inner_neg_right,h2]
  constructor <;> field_simp [hq.ne'] <;> ring

end

end LTIntRelease.LTInt.P05

