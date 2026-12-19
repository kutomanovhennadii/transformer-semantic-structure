/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPolynomialFamily

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open LocalMaps

open scoped BigOperators

noncomputable section

-- The family property quantifies over the actual certified radii,
-- including radii of non-natural rounded-message states.

def IndexPolyMap {I J : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (F : ∀ n,LocalMap (I n) (J n)) : Prop :=
  ∀ R:ℕ→ℝ,IndexPoly R →
    IndexPoly (fun n=>mapRadius (F n) (R n)) ∧
    IndexPoly (fun n=>mapLip (F n) (R n))

theorem index_poly_nonnegative {f : ℕ→ℝ} (h : IndexPoly f) :
    ∀ n≥2,0≤f n := by
  obtain ⟨C,hC,p,hp⟩ := h
  exact fun n hn=>(hp n hn).1

theorem index_poly_map_affine {I J : ℕ→Type*} [∀ n,Fintype (I n)]
    [∀ n,Fintype (J n)] (W : ∀ n,J n→I n→ℝ) (b : ∀ n,J n→ℝ)
    (A B : ℕ→ℝ) (hA : IndexPoly A) (hB : IndexPoly B)
    (hI : IndexPoly (fun n=>(Fintype.card (I n):ℝ)))
    (hJ : IndexPoly (fun n=>(Fintype.card (J n):ℝ)))
    (hw : ∀ n≥2,∀ j i,|W n j i|≤A n)
    (hb : ∀ n≥2,∀ j,|b n j|≤B n) :
    IndexPolyMap (fun n=>affine (W n) (b n)) := by
  intro R hR
  have H (n : ℕ) (hn : 2≤n) := polynomial_affine_envelope (W n) (b n) (R n)
    (A n) (B n) (index_poly_nonnegative hR n hn) (hw n hn) (hb n hn)
  constructor
  · apply index_poly_mono (index_poly_mul hJ
      (index_poly_add hB (index_poly_mul (index_poly_mul hI hA) hR)))
    intro n hn
    exact ⟨mapRadius_nonneg _ _ (index_poly_nonnegative hR n hn),(H n hn).1⟩
  · apply index_poly_mono (index_poly_mul (index_poly_mul hJ hI) hA)
    intro n hn
    exact ⟨mapLip_nonneg _ _ (index_poly_nonnegative hR n hn),(H n hn).2⟩

theorem index_poly_map_rms {I : ℕ→Type*} [∀ n,Fintype (I n)]
    [∀ n,Nonempty (I n)] (hI : IndexPoly (fun n=>(Fintype.card (I n):ℝ))) :
    IndexPolyMap (fun n=>rms (fun _ : I n=>1) 1 (by norm_num)) := by
  intro R hR
  constructor
  · have h := index_poly_mul hI hR
    simpa only [polynomial_rms_unit_radius] using h
  · have h := index_poly_mul hI (index_poly_add (index_poly_const 1 zero_le_one)
      (index_poly_pow hR 2))
    simpa only [polynomial_rms_unit_lip] using h

theorem index_poly_map_identity {I : ℕ→Type*} [∀ n,Fintype (I n)]
    (hI : IndexPoly (fun n=>(Fintype.card (I n):ℝ))) :
    IndexPolyMap (fun n=>identity (I:=I n)) := by
  intro R hR
  have h := index_poly_mul hI hR
  exact ⟨by simpa [mapRadius,identity,coord,nsmul_eq_mul] using h,
    by simpa [mapLip,identity,coord] using hI⟩

theorem index_poly_map_compose {I J K : ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,Fintype (J n)] [∀ n,Fintype (K n)]
    (F : ∀ n,LocalMap (I n) (J n)) (G : ∀ n,LocalMap (J n) (K n))
    (hf : IndexPolyMap F) (hg : IndexPolyMap G) :
    IndexPolyMap (fun n=>compose (G n) (F n)) := by
  intro R hR
  obtain ⟨hFR,hFL⟩ := hf R hR
  obtain ⟨hGR,hGL⟩ := hg (fun n=>mapRadius (F n) (R n)) hFR
  exact ⟨by simpa only [polynomial_compose_radius] using hGR,
    by simpa only [polynomial_compose_lip] using index_poly_mul hGL hFL⟩

theorem index_poly_map_add {I J : ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (F G : ∀ n,LocalMap (I n) (J n)) (hf : IndexPolyMap F) (hg : IndexPolyMap G) :
    IndexPolyMap (fun n j=>add (F n j) (G n j)) := by
  intro R hR
  obtain ⟨hFR,hFL⟩ := hf R hR
  obtain ⟨hGR,hGL⟩ := hg R hR
  exact ⟨by simpa [mapRadius,add,Finset.sum_add_distrib] using index_poly_add hFR hGR,
    by simpa [mapLip,add,Finset.sum_add_distrib] using index_poly_add hFL hGL⟩

theorem index_map_scalar_metadata_le {I J : Type*} [Fintype I] [Fintype J]
    (F : LocalMap I J) (R : ℝ) (hR : 0≤R) (j : J) :
    (F j).radius R≤ mapRadius F R ∧ (F j).lip R≤ mapLip F R := by
  exact ⟨Finset.single_le_sum (fun k _=>(F k).radius_nonneg R hR) (mem_univ j),
    Finset.single_le_sum (fun k _=>(F k).lip_nonneg R hR) (mem_univ j)⟩

theorem index_poly_map_gate_product {I J : ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (G U : ∀ n,LocalMap (I n) (J n)) (hG : IndexPolyMap G) (hU : IndexPolyMap U)
    (hJ : IndexPoly (fun n=>(Fintype.card (J n):ℝ))) :
    IndexPolyMap (fun n j=>mul (polynomialSilu (G n j)) (U n j)) := by
  intro R hR
  obtain ⟨pG,pGL⟩ := hG R hR
  obtain ⟨pU,pUL⟩ := hU R hR
  let g := fun n=>mapRadius (G n) (R n)
  let u := fun n=>mapRadius (U n) (R n)
  let l := fun n=>mapLip (G n) (R n)
  let l' := fun n=>mapLip (U n) (R n)
  let a := fun n=>(Fintype.card (J n):ℝ)
  have pGL' : IndexPoly (fun n=>(1+g n/4)*l n) := by
    apply index_poly_mul
    · apply index_poly_add (index_poly_const 1 zero_le_one)
      simpa [div_eq_mul_inv] using index_poly_mul pG (index_poly_const (1/4) (by norm_num))
    · exact pGL
  constructor
  · apply index_poly_mono (index_poly_mul hJ (index_poly_mul pG pU))
    intro n hn
    have hr := index_poly_nonnegative hR n hn
    refine ⟨mapRadius_nonneg _ _ hr,?_⟩
    rw [polynomial_gate_product_radius]
    calc
      _≤∑ _j:J n,g n*u n := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul (index_map_scalar_metadata_le (G n) _ hr j).1
          (index_map_scalar_metadata_le (U n) _ hr j).1
          ((U n j).radius_nonneg _ hr) (index_poly_nonnegative pG n hn)
      _=a n*(g n*u n) := by simp [a,nsmul_eq_mul]
  · apply index_poly_mono (index_poly_mul hJ
      (index_poly_add (index_poly_mul pG pUL) (index_poly_mul pU pGL')))
    intro n hn
    have hr := index_poly_nonnegative hR n hn
    refine ⟨mapLip_nonneg _ _ hr,?_⟩
    rw [polynomial_gate_product_lip]
    calc
      _≤∑ _j:J n,(g n*l' n+u n*((1+g n/4)*l n)) := by
        apply Finset.sum_le_sum
        intro j _
        have hg := index_map_scalar_metadata_le (G n) _ hr j
        have hu := index_map_scalar_metadata_le (U n) _ hr j
        apply add_le_add
        · exact mul_le_mul hg.1 hu.2 ((U n j).lip_nonneg _ hr) (index_poly_nonnegative pG n hn)
        · apply mul_le_mul hu.1
          · exact mul_le_mul (by linarith [hg.1]) hg.2
              ((G n j).lip_nonneg _ hr) (by linarith [index_poly_nonnegative pG n hn])
          · exact mul_nonneg (by linarith [(G n j).radius_nonneg _ hr]) ((G n j).lip_nonneg _ hr)
          · exact index_poly_nonnegative pU n hn
      _=a n*(g n*l' n+u n*((1+g n/4)*l n)) := by simp [a,nsmul_eq_mul,mul_add]

theorem index_poly_map_swiglu {I J K : ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,Fintype (J n)] [∀ n,Fintype (K n)]
    (G U : ∀ n,LocalMap (I n) (J n)) (O : ∀ n,LocalMap (J n) (K n))
    (hG : IndexPolyMap G) (hU : IndexPolyMap U) (hO : IndexPolyMap O)
    (hJ : IndexPoly (fun n=>(Fintype.card (J n):ℝ))) :
    IndexPolyMap (fun n=>polynomialSwiGLU (G n) (U n) (O n)) :=
  index_poly_map_compose _ _ (index_poly_map_gate_product G U hG hU hJ) hO

end

end LTIntRelease.LTInt.P05

