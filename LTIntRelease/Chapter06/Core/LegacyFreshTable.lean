/- Formation and reuse of semantic structures.
In the paper: Appendix G.1.
Related paper statements: Proposition 817. -/
import LTIntRelease.Chapter06.Core.LegacySemanticPhysicalInterpolation

import LTIntRelease.Chapter06.Core.LegacyPhysicalValueGroup

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {d : ℕ} {S : Type} [Fintype S]

def semanticNorm (eps : ℝ) (he : 0 < eps) (x : V d) : V d :=
  evalMap (rms (fun _ => 1) eps he) x

def semanticUpdate (eps : ℝ) (he : 0 < eps)
    (F : LocalMap (Fin d) (Fin d)) (x : V d) : V d :=
  x + evalMap F (semanticNorm eps he x)

def semanticGated (a : Fin d) (n : ℕ) (F : LocalMap (Fin d) (Fin d)) : Prop :=
  ∃ (m : ℕ) (k : ℝ) (w : V d) (t : Fin m → ℝ) (W : Fin d → Fin m → ℝ),
    m ≤ n ∧ 0 < k ∧ F = semanticPhysicalFF a w t k W

theorem semantic_small_scale (Y : S → V d) (hd : 0 < (d:ℝ)) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, semanticVectorSquare (s • Y i) < (d:ℝ) := by
  let B := ∑ i, semanticVectorSquare (Y i)
  have h : ∀ i, 0 ≤ semanticVectorSquare (Y i) := fun i =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : 0 < B+1 := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => h i))
    zero_lt_one
  let s := Real.sqrt ((d:ℝ)/(B+1))
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hd hb)
  refine ⟨s,hs,fun i => ?_⟩
  have hi : semanticVectorSquare (Y i) ≤ B :=
    Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
  have he : s^2 * (B+1) = (d:ℝ) :=
    (eq_div_iff hb.ne').mp (Real.sq_sqrt (div_pos hd hb).le)
  have eq : s • Y i = fun j => Y i j*s := by funext j; simp [mul_comm]
  rw [eq,semantic_vector_square_scale,mul_comm]
  exact (mul_lt_mul_of_pos_left (by linarith : semanticVectorSquare (Y i) < B+1)
    (pow_pos hs 2)).trans_eq he

theorem semantic_fit_image (a : Fin d) (eps : ℝ) (he : 0 < eps)
    (x T : S → V d) (ha : ∀ i, x i a = 1)
    (hc : ∀ i j, x i = x j → T i = T j) :
    ∃ F, semanticGated a (Fintype.card S) F ∧
      ∀ i, semanticUpdate eps he F (x i) = x i + T i := by
  classical
  let P := Finset.univ.image x
  let e := (Fintype.equivFin ↥P).symm
  let z := fun j => (e j).val
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  have hr : ∀ j, ∃ i, x i = z j := by
    intro j
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp (e j).property
    exact ⟨i,h⟩
  choose r hrep using hr
  obtain ⟨k,w,t,W,hk,hF,_⟩ := semantic_physical_finite_interpolation a z hz
    (fun j => by rw [← hrep j,ha]) eps he ∅ (fun j => T (r j)) (by simp)
  refine ⟨_,⟨_,k,w,t,W,?_,hk,rfl⟩,fun i => ?_⟩
  · simpa [P] using (Finset.card_image_le (s := Finset.univ) (f := x))
  · let u : ↥P := ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let j := e.symm u
    have hj : z j = x i := by simp [z,j,u]
    unfold semanticUpdate
    congr 1
    funext c
    have h := hF j c
    rw [hj,hc _ _ ((hrep j).trans hj)] at h
    exact h

/- Paper: Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_fresh_table (a : Fin d) (eps : ℝ) (he : 0 < eps)
    (x Y : S → V d) (ha : ∀ i, x i a = 1)
    (hc : ∀ i j, x i = x j → Y i = Y j)
    (hf : ∀ i c, Y i c ≠ 0 → x i c = 0) :
    ∃ s : ℝ, ∃ F, 0 < s ∧ semanticGated a (Fintype.card S) F ∧
      ∀ i c, (Y i c = 0 → semanticUpdate eps he F (x i) c = x i c) ∧
        (x i c = 0 → semanticNorm eps he (semanticUpdate eps he F (x i)) c =
          s * Y i c) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  obtain ⟨s,hs,hY⟩ := semantic_small_scale Y hd
  let A := fun i => semanticVectorSquare (x i)/(d:ℝ) + eps
  let T := fun i => semanticVectorWrite d (A i) (s • Y i)
  have hT : ∀ i j, x i = x j → T i = T j := by
    intro i j hij
    simp only [T,A,hij,hc i j hij]
  obtain ⟨F,hF,hfit⟩ := semantic_fit_image a eps he x T ha hT
  refine ⟨s,F,hs,hF,fun i c => ?_⟩
  have hz : ∀ b, Y i b = 0 → T i b = 0 := by
    intro b h
    simp [T,semanticVectorWrite,h]
  have hsum : semanticVectorSquare (x i + T i) =
      semanticVectorSquare (x i) + semanticVectorSquare (T i) := by
    unfold semanticVectorSquare
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : Y i b = 0
    · simp [hz b h]
    · simp [hf i b h]
  rw [hfit]
  refine ⟨fun h => by simp [hz c h],fun h => ?_⟩
  have hA : 0 < A i := add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hd.le) he
  rw [semanticNorm,rms_eval,one_mul,Fintype.card_fin,Pi.add_apply,h,zero_add]
  change T i c / Real.sqrt (semanticVectorSquare (x i + T i)/(d:ℝ)+eps) = _
  rw [hsum,add_div,add_right_comm]
  exact semantic_vector_write_exact d (A i) (s • Y i) hd hA (hY i) c

end

end LTIntRelease.LTInt.P05

