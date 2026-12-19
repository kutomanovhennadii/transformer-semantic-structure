/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernHardy
import LTIntRelease.Support.Literature.CausalResourceAttention

namespace LTIntRelease.Literature.ModernCausal.HeadKernel
open scoped BigOperators
open Classical
open LTIntRelease.Literature.CausalPrediction.Resources
noncomputable section

-- Reuse only the scalar verified moving-mean and exponential lemmas of S5.
-- No Vec2, Block, ResourceModel, periodic positions or learned-model assumption.
-- A value vector is indexed by arbitrary finite I, using coordinate bounds.
def headCoord (S : Finset ℕ) (score val : ℕ→ℝ) : ℝ :=
  scalarMean S (fun j=>Real.exp (score j)) val

theorem exp_score_bounds (s B : ℝ) (h:|s|≤B) :
    Real.exp (-B)≤Real.exp s ∧ Real.exp s≤Real.exp B := by
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1,Real.exp_le_exp.mpr (abs_le.mp h).2⟩

theorem head_coord_bounded (S : Finset ℕ) (score val : ℕ→ℝ) (V : ℝ)
    (hS:0<(S.card:ℝ)) (hv:∀ j∈S,|val j|≤V) :
    |headCoord S score val|≤V := by
  unfold headCoord
  apply scalarMean_abs _ _ _ _
  · intro j _
    exact (Real.exp_pos _).le
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp (by exact_mod_cast hS)
    exact (Real.exp_pos (score j)).trans_le
      (Finset.single_le_sum (fun j _=>(Real.exp_pos (score j)).le) hj)
  · exact hv

def maskMean (S : Finset ℕ) (d : ℕ→ℝ) : ℝ :=
  (∑ j∈S,d j)/(S.card:ℝ)
def headLocal (B V K : ℝ) : ℝ :=
  2*V*Real.exp B*K/Real.exp (-B)
def headMean (B V D K : ℝ) : ℝ :=
  (Real.exp B*D+2*V*Real.exp B*K)/Real.exp (-B)

theorem headLocal_nonneg (B V K : ℝ) (hV:0≤V) (hK:0≤K) :
    0≤headLocal B V K := by unfold headLocal; positivity
theorem headMean_nonneg (B V D K : ℝ) (hV:0≤V) (hD:0≤D) (hK:0≤K) :
    0≤headMean B V D K := by unfold headMean; positivity

theorem head_coord_delta (S : Finset ℕ)
    (s t x y d : ℕ→ℝ) (B V D K q : ℝ)
    (hV:0≤V) (hD:0≤D) (hK:0≤K) (hq:0≤q) (hS:0<(S.card:ℝ))
    (hs:∀ j∈S,|s j|≤B) (ht:∀ j∈S,|t j|≤B)
    (hy:∀ j∈S,|y j|≤V) (hd:∀ j∈S,0≤d j)
    (hxy:∀ j∈S,|x j-y j|≤D*d j)
    (hst:∀ j∈S,|s j-t j|≤K*(q+d j)) :
    |headCoord S s x-headCoord S t y|≤
      headLocal B V K*q+headMean B V D K*maskMean S d := by
  let E := Real.exp B
  let c := Real.exp (-B)
  have hE : 0≤E := (Real.exp_pos _).le
  have hc : 0<c := Real.exp_pos _
  have hk : 0≤E*K := mul_nonneg hE hK
  have h := scalarMean_delta S (fun j=>Real.exp (s j)) (fun j=>Real.exp (t j))
    x y d E c V D (E*K) q hc hE hV hD hk hq hS
    (fun j hj=>exp_score_bounds _ _ (hs j hj))
    (fun j hj=>(exp_score_bounds _ _ (ht j hj)).1) hy hd hxy
    (fun j hj=>by
      apply (exp_diff_le (s j) (t j) B
        ((le_abs_self _).trans (hs j hj)) ((le_abs_self _).trans (ht j hj))).trans
      exact (mul_le_mul_of_nonneg_left (hst j hj) hE).trans (le_of_eq (by ring)))
  unfold headCoord
  apply h.trans
  unfold headLocal headMean maskMean E c
  apply le_of_eq
  field_simp [ne_of_gt hc,ne_of_gt hS]
  ring

-- The exact full-prefix theorem follows; a mask of positive density is also
-- sufficient for the upper bound, provided the same mask is used for both inputs.
theorem maskMean_dense (S : Finset ℕ) (i : ℕ) (d : ℕ→ℝ) (c : ℝ)
    (hc:0<c) (hS:S⊆Hardy.mask i) (hcard:c*Hardy.N i≤S.card)
    (hd:∀ j,0≤d j) :
    maskMean S d≤(1/c)*Hardy.mean i d := by
  have hN := Hardy.N_pos i
  have hp : 0<(S.card:ℝ) := (mul_pos hc hN).trans_le hcard
  have hsum : (∑ j∈S,d j)≤∑ j∈Hardy.mask i,d j :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun j _ _=>hd j)
  unfold maskMean Hardy.mean
  calc
    _ ≤ (∑ j∈Hardy.mask i,d j)/(S.card:ℝ) :=
      div_le_div_of_nonneg_right hsum hp.le
    _ ≤ (∑ j∈Hardy.mask i,d j)/(c*Hardy.N i) :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg (fun j _=>hd j)) (mul_pos hc hN) hcard
    _ = _ := by field_simp [ne_of_gt hc,ne_of_gt hN] <;> ring

theorem head_coord_full (i : ℕ)
    (s t x y d : ℕ→ℝ) (B V D K : ℝ)
    (hV:0≤V) (hD:0≤D) (hK:0≤K)
    (hs:∀ j∈Hardy.mask i,|s j|≤B) (ht:∀ j∈Hardy.mask i,|t j|≤B)
    (hy:∀ j∈Hardy.mask i,|y j|≤V) (hd:∀ j,0≤d j)
    (hxy:∀ j∈Hardy.mask i,|x j-y j|≤D*d j)
    (hst:∀ j∈Hardy.mask i,|s j-t j|≤K*(d i+d j)) :
    |headCoord (Hardy.mask i) s x-headCoord (Hardy.mask i) t y|≤
      headLocal B V K*d i+headMean B V D K*Hardy.mean i d := by
  have h := head_coord_delta (Hardy.mask i) s t x y d B V D K (d i)
    hV hD hK (hd i) (by rw [Hardy.card_mask]; exact Hardy.N_pos i)
    hs ht hy (fun j _=>hd j) hxy hst
  simpa [maskMean,Hardy.mean,Hardy.card_mask] using h

-- Arbitrary finite value dimension in l1 (equivalent to Euclidean in fixed dimension).
def l1Delta {I : Type*} [Fintype I] (x y : I→ℝ) : ℝ := ∑ c,|x c-y c|
def headVector {I : Type*} (S : Finset ℕ) (s : ℕ→ℝ) (v : ℕ→I→ℝ) : I→ℝ :=
  fun c=>headCoord S s (fun j=>v j c)

theorem l1Delta_nonneg {I : Type*} [Fintype I] (x y : I→ℝ) : 0≤l1Delta x y :=
  Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem head_vector_full {I : Type*} [Fintype I] (i : ℕ)
    (s t : ℕ→ℝ) (x y : ℕ→I→ℝ) (d : ℕ→ℝ) (B V D K : ℝ)
    (hV:0≤V) (hD:0≤D) (hK:0≤K)
    (hs:∀ j∈Hardy.mask i,|s j|≤B) (ht:∀ j∈Hardy.mask i,|t j|≤B)
    (hy:∀ j∈Hardy.mask i,∀ c,|y j c|≤V) (hd:∀ j,0≤d j)
    (hxy:∀ j∈Hardy.mask i,∀ c,|x j c-y j c|≤D*d j)
    (hst:∀ j∈Hardy.mask i,|s j-t j|≤K*(d i+d j)) :
    l1Delta (headVector (Hardy.mask i) s x) (headVector (Hardy.mask i) t y)≤
      (Fintype.card I:ℝ)*headLocal B V K*d i+
      (Fintype.card I:ℝ)*headMean B V D K*Hardy.mean i d := by
  unfold l1Delta headVector
  calc
    _ ≤ ∑ _ : I,(headLocal B V K*d i+headMean B V D K*Hardy.mean i d) := by
      apply Finset.sum_le_sum
      intro c _
      exact head_coord_full i s t (fun j=>x j c) (fun j=>y j c) d B V D K
        hV hD hK hs ht (fun j hj=>hy j hj c) hd (fun j hj=>hxy j hj c) hst
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

-- These algebraic aggregation lemmas do not prescribe a shared head dimension.
-- Any output projection is a sum of its column-block contributions.
theorem aggregate_heads {H : Type*} [Fintype H]
    (A B x y : H→ℝ) (q m : ℝ)
    (hh:∀ h,|x h-y h|≤A h*q+B h*m) :
    |(∑ h,x h)-(∑ h,y h)|≤(∑ h,A h)*q+(∑ h,B h)*m := by
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ h,|x h-y h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h,(A h*q+B h*m) := Finset.sum_le_sum (fun h _=>hh h)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul]

-- A constant value vector passes through a normalized attention head unchanged.
-- This lemma is insensitive to positional changes in scores.
theorem constant_head_value (S : Finset ℕ) (s : ℕ→ℝ) (c : ℝ)
    (hS:0<(S.card:ℝ)) :
    headCoord S s (fun _=>c)=c := by
  have hp : 0<∑ j∈S,Real.exp (s j) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by exact_mod_cast hS)
    exact (Real.exp_pos (s j)).trans_le
      (Finset.single_le_sum (fun j _=>(Real.exp_pos (s j)).le) hj)
  unfold headCoord scalarMean LTIntRelease.Propagation.mean
  change (∑ j∈S,Real.exp (s j)*c)/(∑ j∈S,Real.exp (s j))=c
  rw [←Finset.sum_mul]
  exact (div_eq_iff (ne_of_gt hp)).2 (by ring)

end
end LTIntRelease.Literature.ModernCausal.HeadKernel
