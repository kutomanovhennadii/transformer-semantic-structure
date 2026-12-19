/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyDenseSuffixPorts

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

section ScalarMix

variable {I : Type*} [DecidableEq I]

-- Global logsumexp is 1-Lipschitz in the maximum logit distance.
-- This avoids exp(score radius) in the reconstruction constant.

theorem prefix_logmass_upper_shift (J : Finset I) (hJ : J.Nonempty)
    (s t : I→ℝ) (e : ℝ) (he : ∀ j∈J,s j≤t j+e) :
    prefixPortLogMass J s≤prefixPortLogMass J t+e := by
  have hs := prefix_port_mass_pos J s hJ
  have ht := prefix_port_mass_pos J t hJ
  have H : prefixPortMass J s≤prefixPortMass J t*Real.exp e := by
    unfold prefixPortMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (he j hj)
  have hlog := Real.strictMonoOn_log.monotoneOn hs (mul_pos ht (Real.exp_pos _)) H
  rw [Real.log_mul ht.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  exact hlog

theorem prefix_logmass_lipschitz (J : Finset I) (hJ : J.Nonempty)
    (s t : I→ℝ) (e : ℝ) (he : ∀ j∈J,|s j-t j|≤e) :
    |prefixPortLogMass J s-prefixPortLogMass J t|≤e := by
  have h1 := prefix_logmass_upper_shift J hJ s t e
    (fun j hj=>by linarith [(abs_le.mp (he j hj)).2])
  have h2 := prefix_logmass_upper_shift J hJ t s e
    (fun j hj=>by linarith [(abs_le.mp (he j hj)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem prefix_mix_weight_symmetry (l r : ℝ) :
    prefixMixWeight l r=1-prefixMixWeight r l := by
  unfold prefixMixWeight
  field_simp
  <;> ring

theorem prefix_mix_weight_both_lipschitz (l r l' r' : ℝ) :
    |prefixMixWeight l r-prefixMixWeight l' r'|≤
      (|l-l'|+|r-r'|)/4 := by
  have H := prefix_mix_weight_lipschitz l l' r
  have H' := prefix_mix_weight_lipschitz r r' l'
  have h : |prefixMixWeight l' r-prefixMixWeight l' r'|≤|r-r'|/4 := by
    rw [prefix_mix_weight_symmetry l' r,prefix_mix_weight_symmetry l' r']
    have he : 1-prefixMixWeight r l'-(1-prefixMixWeight r' l')=
      -(prefixMixWeight r l'-prefixMixWeight r' l') := by ring
    rw [he,abs_neg]
    exact H'
  have hh := abs_sub_triangle (prefixMixWeight l r) (prefixMixWeight l' r)
    (prefixMixWeight l' r')
  exact hh.trans (by linarith)

theorem prefix_mix_scalar_bounded (l r z v R : ℝ)
    (hz : |z|≤R) (hv : |v|≤R) : |prefixMix l r z v|≤R := by
  let a := prefixMixWeight l r
  have h := prefix_mix_weight_range l r
  change |a*z+(1-a)*v|≤R
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr h.2)]
  have h1 := mul_le_mul_of_nonneg_left hz h.1
  have h2 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h.2)
  linarith

theorem prefix_mix_scalar_both_delta (l r l' r' z z' v v' R : ℝ)
    (hR : 0≤R) (hz' : |z'|≤R) (hv' : |v'|≤R) :
    |prefixMix l r z v-prefixMix l' r' z' v'|≤
      |z-z'|+|v-v'|+(R/2)*(|l-l'|+|r-r'|) := by
  let a := prefixMixWeight l r
  let b := prefixMixWeight l' r'
  have ha := prefix_mix_weight_range l r
  change 0≤a ∧ a≤1 at ha
  have hdiff := prefix_mix_weight_both_lipschitz l r l' r'
  change |a*z+(1-a)*v-(b*z'+(1-b)*v')|≤_
  rw [show a*z+(1-a)*v-(b*z'+(1-b)*v')=
    (a*(z-z')+(1-a)*(v-v'))+(a-b)*(z'-v') by ring]
  apply (abs_add_le _ _).trans
  have h1 := abs_add_le (a*(z-z')) ((1-a)*(v-v'))
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sub_nonneg.mpr ha.2)] at h1
  have h2 : |z'-v'| ≤ R+R := by
    apply le_trans _ (add_le_add hz' hv')
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le z' (-v')
  have h3 : |(a-b)*(z'-v')|≤
      (|l-l'|+|r-r'|)/4*(2*R) := by
    rw [abs_mul]
    apply mul_le_mul hdiff (by linarith [h2]) (abs_nonneg _)
    positivity
  have h4 := mul_le_of_le_one_left (abs_nonneg (z-z')) ha.2
  have h5 := mul_le_of_le_one_left (abs_nonneg (v-v')) (show 1-a≤1 by unfold a; linarith [ha.1])
  linarith

end ScalarMix

variable {d : ℕ}

-- The finite suffix calculation uses the actual local map bounds.
-- Uniform state error D is in l1 over coordinates at each position.

def denseSuffixScoreError (H : Head d) (R D : ℝ) : ℝ := 2*scoreLip H R*D

def denseSuffixValueError (H : Head d) (R D : ℝ) : ℝ := valueLip H R*D

theorem dense_suffix_head_score_error (H : Head d) (x y : State d)
    (p i : ℕ) (hi : p≤ i) (R D : ℝ) (hR : 0≤R)
    (hx : ∀ j,p≤j→j≤ i→Cube R (x j))
    (hy : ∀ j,p≤j→j≤ i→Cube R (y j))
    (hxy : ∀ j,p≤j→j≤ i→l1Delta (x j) (y j)≤D) :
    ∀ j∈denseSuffixMask p i,
      |denseHeadScores H x i j-denseHeadScores H y i j|≤denseSuffixScoreError H R D := by
  intro j hj
  have hp := mem_Ico.mp hj
  have hj' : j≤ i := by omega
  unfold denseHeadScores denseSuffixScoreError
  have H' := score_delta H R hR i j (x i) (y i) (x j) (y j)
    (hx i hi le_rfl) (hy i hi le_rfl) (hx j hp.1 hj') (hy j hp.1 hj')
  exact H'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hxy i hi le_rfl) (hxy j hp.1 hj')) (scoreLip_nonneg H R hR)).trans_eq (by ring))

theorem dense_suffix_head_value_error (H : Head d) (x y : State d)
    (p i : ℕ) (R D : ℝ) (hR : 0≤R)
    (hx : ∀ j,p≤j→j≤ i→Cube R (x j))
    (hy : ∀ j,p≤j→j≤ i→Cube R (y j))
    (hxy : ∀ j,p≤j→j≤ i→l1Delta (x j) (y j)≤D) :
    ∀ j∈denseSuffixMask p i,∀ c,|denseHeadValues H x j c-denseHeadValues H y j c|
      ≤denseSuffixValueError H R D := by
  intro j hj c
  have hp := mem_Ico.mp hj
  have hj' : j≤ i := by omega
  unfold denseHeadValues denseSuffixValueError valueLip
  exact (coord_le_delta _ _ c).trans
    ((map_delta H.value R hR (x j) (y j) (hx j hp.1 hj') (hy j hp.1 hj')).trans
      (mul_le_mul_of_nonneg_left (hxy j hp.1 hj') (mapLip_nonneg _ _ hR)))

theorem dense_suffix_head_value_bound (H : Head d) (x : State d)
    (p i : ℕ) (R : ℝ) (hR : 0≤R)
    (hx : ∀ j,p≤j→j≤ i→Cube R (x j)) :
    ∀ j∈denseSuffixMask p i,∀ c,|denseHeadValues H x j c|≤valueRadius H R := by
  intro j hj c
  have hp := mem_Ico.mp hj
  exact map_bounded H.value R hR (x j) (hx j hp.1 (by omega)) c

-- Bounds for all arbitrary represented port values in their radius
-- balls, not only pairs of exactly reached messages.

theorem dense_rebuilt_raw_cube (H : Head d) (y : State d) (p i : ℕ)
    (hi : p≤ i) (m : DensePort H) (R W : ℝ) (hR : 0≤R)
    (hy : ∀ j,p≤j→j≤ i→Cube R (y j))
    (hm : Cube W m.2) (hW : valueRadius H R≤W) :
    Cube W (denseRebuiltRaw H y p i m) := by
  intro c
  have hJ : (denseSuffixMask p i).Nonempty := ⟨i,mem_Ico.mpr ⟨hi,by omega⟩⟩
  have hV : |headCoord (denseSuffixMask p i) (denseHeadScores H y i)
      (fun j=>denseHeadValues H y j c)|≤valueRadius H R := by
    apply head_coord_bounded
    · exact_mod_cast Finset.card_pos.mpr hJ
    · exact fun j hj=>dense_suffix_head_value_bound H y p i R hR hy j hj c
  unfold denseRebuiltRaw
  rw [dense_prefix_value_coordinates]
  change |prefixMix m.1 _ (m.2 c) (headCoord _ _ _)|≤W
  exact prefix_mix_scalar_bounded _ _ _ _ _ (hm c) (hV.trans hW)

def denseRawErrorBound (H : Head d) (R W D e : ℝ) : ℝ :=
  e+denseSuffixValueError H R D+valueRadius H R*denseSuffixScoreError H R D+
    (W/2)*(e+denseSuffixScoreError H R D)

theorem dense_rebuilt_raw_delta (H : Head d) (x y : State d)
    (p i : ℕ) (hi : p≤ i) (m m' : DensePort H)
    (R W D e : ℝ) (hR : 0≤R) (hW0 : 0≤W)
    (hx : ∀ j,p≤j→j≤ i→Cube R (x j))
    (hy : ∀ j,p≤j→j≤ i→Cube R (y j))
    (hxy : ∀ j,p≤j→j≤ i→l1Delta (x j) (y j)≤D)
    (hm' : Cube W m'.2) (hW : valueRadius H R≤W)
    (hl : |m.1-m'.1|≤e) (hv : ∀ c,|m.2 c-m'.2 c|≤e) :
    l1Delta (denseRebuiltRaw H x p i m) (denseRebuiltRaw H y p i m')≤
      (H.vdim:ℝ)*denseRawErrorBound H R W D e := by
  let J := denseSuffixMask p i
  have hJ : J.Nonempty := ⟨i,mem_Ico.mpr ⟨hi,by omega⟩⟩
  have hscore := dense_suffix_head_score_error H x y p i hi R D hR hx hy hxy
  have hvalue := dense_suffix_head_value_error H x y p i R D hR hx hy hxy
  have hX := dense_suffix_head_value_bound H x p i R hR hx
  have hY := dense_suffix_head_value_bound H y p i R hR hy
  have hV : 0≤valueRadius H R := mapRadius_nonneg _ _ hR
  have hlog := prefix_logmass_lipschitz J hJ _ _ _ hscore
  have hc (c : Fin H.vdim) :
      |denseRebuiltRaw H x p i m c-denseRebuiltRaw H y p i m' c|≤
        denseRawErrorBound H R W D e := by
    let vx := fun j=>denseHeadValues H x j c
    let vy := fun j=>denseHeadValues H y j c
    let sx := denseHeadScores H x i
    let sy := denseHeadScores H y i
    have hb : |headCoord J sy vy|≤valueRadius H R := by
      apply head_coord_bounded
      · exact_mod_cast Finset.card_pos.mpr hJ
      · exact fun j hj=>hY j hj c
    have hvd := index_normalized_stability J hJ sx sy vx vy (valueRadius H R)
      (denseSuffixScoreError H R D) (denseSuffixValueError H R D) hV
      (fun j hj=>by simpa [Real.norm_eq_abs,vx] using hX j hj c)
      (fun j hj=>by simpa [Real.norm_eq_abs,vy] using hY j hj c)
      hscore (fun j hj=>by simpa [Real.norm_eq_abs,vx,vy] using hvalue j hj c)
    rw [Real.norm_eq_abs,← modern_head_coordinate_A04,← modern_head_coordinate_A04] at hvd
    unfold denseRebuiltRaw
    rw [dense_prefix_value_coordinates,dense_prefix_value_coordinates]
    change |prefixMix m.1 (prefixPortLogMass J sx) (m.2 c) (headCoord J sx vx)-
      prefixMix m'.1 (prefixPortLogMass J sy) (m'.2 c) (headCoord J sy vy)|≤_
    have H' := prefix_mix_scalar_both_delta m.1 (prefixPortLogMass J sx)
      m'.1 (prefixPortLogMass J sy) (m.2 c) (m'.2 c) (headCoord J sx vx)
      (headCoord J sy vy) W hW0 (hm' c) (hb.trans hW)
    apply H'.trans
    unfold denseRawErrorBound
    have H'' := mul_le_mul_of_nonneg_left (add_le_add hl hlog)
      (show 0≤W/2 by positivity)
    linarith [hv c,hvd]
  unfold l1Delta
  calc
    _≤∑ _c:Fin H.vdim,denseRawErrorBound H R W D e :=
      Finset.sum_le_sum (fun c _=>hc c)
    _=_ := by simp [nsmul_eq_mul]

end

end LTIntRelease.LTInt.P05

