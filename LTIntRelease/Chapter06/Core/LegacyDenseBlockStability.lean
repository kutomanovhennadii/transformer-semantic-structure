/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyDensePortStability

namespace LTIntRelease.LTInt.P05

open Finset

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

variable {d k : ℕ}

def DenseSuffixCube (R : ℝ) (x : DenseSuffix d k) : Prop :=
  ∀ j,Cube R (x j)

def DenseSuffixClose (D : ℝ) (x y : DenseSuffix d k) : Prop :=
  ∀ j,l1Delta (x j) (y j)≤D

def DensePortCube (B : Block d) (W : ℝ) (m : DenseLayerPorts B k) : Prop :=
  ∀ j a,Cube W (m j a).2

def DensePortClose (B : Block d) (e : ℝ) (m m' : DenseLayerPorts B k) : Prop :=
  ∀ j a, |(m j a).1-(m' j a).1|≤e ∧
    ∀ c,|(m j a).2 c-(m' j a).2 c|≤e

theorem dense_normalized_suffix_cube (B : Block d) (p : ℕ)
    (x : DenseSuffix d k) (R : ℝ) (hR : 0≤R) (hx : DenseSuffixCube R x)
    (i : Fin k) :
    ∀ j,p≤j→j≤p+i.val→Cube (normRadius B R)
      (normalized B (denseSuffixExtend p x) j) := by
  intro j hj hj'
  unfold normalized denseSuffixExtend
  rw [dif_pos ⟨hj,by have h:=i.isLt; omega⟩]
  exact map_bounded B.attNorm R hR _ (hx _)

theorem dense_normalized_suffix_close (B : Block d) (p : ℕ)
    (x y : DenseSuffix d k) (R D : ℝ) (hR : 0≤R)
    (hx : DenseSuffixCube R x) (hy : DenseSuffixCube R y)
    (hxy : DenseSuffixClose D x y) (i : Fin k) :
    ∀ j,p≤j→j≤p+i.val→
      l1Delta (normalized B (denseSuffixExtend p x) j)
        (normalized B (denseSuffixExtend p y) j)≤normLip B R*D := by
  intro j hj hj'
  unfold normalized denseSuffixExtend
  simp only [dif_pos (show p ≤ j ∧ j < p + k from ⟨hj,by have h:=i.isLt; omega⟩)]
  let l : Fin k := ⟨j-p,by have h:=i.isLt; omega⟩
  exact (map_delta B.attNorm R hR (x l) (y l) (hx l) (hy l)).trans
    (mul_le_mul_of_nonneg_left (hxy l) (mapLip_nonneg _ _ hR))

def denseRebuiltHeadOutput (B : Block d) (p : ℕ) (x : DenseSuffix d k)
    (m : DenseLayerPorts B k) (i : Fin k) (a : Fin B.count) : V d :=
  evalMap (B.heads a).out (denseRebuiltRaw (B.heads a)
    (normalized B (denseSuffixExtend p x)) p (p+i.val) (m i a))

def denseRebuiltAtt (B : Block d) (p : ℕ) (x : DenseSuffix d k)
    (m : DenseLayerPorts B k) (i : Fin k) : V d :=
  fun c=>x i c+(∑ a:Fin B.count,denseRebuiltHeadOutput B p x m i a c)+B.attBias c

def denseAttCubeRadius (B : Block d) (R W : ℝ) : ℝ :=
  R+(∑ a:Fin B.count,mapRadius (B.heads a).out W)+∑ c,|B.attBias c|

def denseLayerCubeRadius (B : Block d) (R W : ℝ) : ℝ :=
  mapRadius (postMap B) (denseAttCubeRadius B R W)

def denseAttErrorBound (B : Block d) (R W D e : ℝ) : ℝ :=
  D+∑ a:Fin B.count,mapLip (B.heads a).out W*((B.heads a).vdim:ℝ)*
    denseRawErrorBound (B.heads a) (normRadius B R) W (normLip B R*D) e

def denseLayerErrorBound (B : Block d) (R W D e : ℝ) : ℝ :=
  mapLip (postMap B) (denseAttCubeRadius B R W)*denseAttErrorBound B R W D e

theorem dense_att_cube_nonnegative (B : Block d) (R W : ℝ)
    (hR : 0≤R) (hW : 0≤W) : 0≤denseAttCubeRadius B R W := by
  unfold denseAttCubeRadius
  exact add_nonneg (add_nonneg hR
    (Finset.sum_nonneg (fun a _=>mapRadius_nonneg _ _ hW)))
    (Finset.sum_nonneg (fun c _=>abs_nonneg _))

theorem dense_rebuilt_att_cube (B : Block d) (p : ℕ)
    (x : DenseSuffix d k) (m : DenseLayerPorts B k) (R W : ℝ)
    (hR : 0≤R) (hW : 0≤W) (hx : DenseSuffixCube R x)
    (hm : DensePortCube B W m)
    (hV : ∀ a,valueRadius (B.heads a) (normRadius B R)≤W) (i : Fin k) :
    Cube (denseAttCubeRadius B R W) (denseRebuiltAtt B p x m i) := by
  have hraw (a : Fin B.count) :=
    dense_rebuilt_raw_cube (B.heads a) (normalized B (denseSuffixExtend p x))
      p (p+i.val) (by omega) (m i a) (normRadius B R) W
      (mapRadius_nonneg _ _ hR) (dense_normalized_suffix_cube B p x R hR hx i)
      (hm i a) (hV a)
  have hout (a : Fin B.count) :
      Cube (mapRadius (B.heads a).out W) (denseRebuiltHeadOutput B p x m i a) :=
    map_bounded _ _ hW _ (hraw a)
  intro c
  unfold denseRebuiltAtt denseAttCubeRadius
  have hsum : |∑ a:Fin B.count,denseRebuiltHeadOutput B p x m i a c|≤
      ∑ a:Fin B.count,mapRadius (B.heads a).out W :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun a _=>hout a c))
  have hb : |B.attBias c|≤∑ j,|B.attBias j| :=
    Finset.single_le_sum (f := fun j => |B.attBias j|) (fun j _=>abs_nonneg _) (mem_univ c)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hx i c) hsum)) hb)

theorem dense_rebuilt_layer_cube (B : Block d) (p : ℕ)
    (x : DenseSuffix d k) (m : DenseLayerPorts B k) (R W : ℝ)
    (hR : 0≤R) (hW : 0≤W) (hx : DenseSuffixCube R x)
    (hm : DensePortCube B W m)
    (hV : ∀ a,valueRadius (B.heads a) (normRadius B R)≤W) :
    DenseSuffixCube (denseLayerCubeRadius B R W) (denseSuffixRebuildLayer B p k x m) := by
  intro i
  exact map_bounded (postMap B) (denseAttCubeRadius B R W)
    (dense_att_cube_nonnegative B R W hR hW) _
    (dense_rebuilt_att_cube B p x m R W hR hW hx hm hV i)

-- l1 of residual and head-sum differences; the fixed bias cancels.

theorem dense_residual_l1_bound {H : Type*} [Fintype H]
    (x y b : V d) (f g : H→V d) :
    l1Delta (fun c=>x c+(∑ a,f a c)+b c)
      (fun c=>y c+(∑ a,g a c)+b c)≤
    l1Delta x y+∑ a,l1Delta (f a) (g a) := by
  unfold l1Delta
  dsimp only
  rw [Finset.sum_comm (f := fun a c => |f a c - g a c|), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have he : x c+(∑ a,f a c)+b c-(y c+(∑ a,g a c)+b c)=
      (x c-y c)+∑ a,(f a c-g a c) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)

theorem dense_rebuilt_head_output_delta (B : Block d) (p : ℕ)
    (x y : DenseSuffix d k) (m m' : DenseLayerPorts B k)
    (R W D e : ℝ) (hR : 0≤R) (hW : 0≤W)
    (hx : DenseSuffixCube R x) (hy : DenseSuffixCube R y)
    (hxy : DenseSuffixClose D x y) (hm : DensePortCube B W m)
    (hm' : DensePortCube B W m') (hmm' : DensePortClose B e m m')
    (hV : ∀ a,valueRadius (B.heads a) (normRadius B R)≤W)
    (i : Fin k) (a : Fin B.count) :
    l1Delta (denseRebuiltHeadOutput B p x m i a) (denseRebuiltHeadOutput B p y m' i a)≤
      mapLip (B.heads a).out W*((B.heads a).vdim:ℝ)*
        denseRawErrorBound (B.heads a) (normRadius B R) W (normLip B R*D) e := by
  let X := normalized B (denseSuffixExtend p x)
  let Y := normalized B (denseSuffixExtend p y)
  let H := B.heads a
  have hXR := dense_normalized_suffix_cube B p x R hR hx i
  have hYR := dense_normalized_suffix_cube B p y R hR hy i
  have hD := dense_normalized_suffix_close B p x y R D hR hx hy hxy i
  have hRn : 0≤normRadius B R := mapRadius_nonneg _ _ hR
  have hX := dense_rebuilt_raw_cube H X p (p+i.val) (by omega) (m i a)
    (normRadius B R) W hRn hXR (hm i a) (hV a)
  have hY := dense_rebuilt_raw_cube H Y p (p+i.val) (by omega) (m' i a)
    (normRadius B R) W hRn hYR (hm' i a) (hV a)
  have hraw := dense_rebuilt_raw_delta H X Y p (p+i.val) (by omega) (m i a) (m' i a)
    (normRadius B R) W (normLip B R*D) e hRn hW hXR hYR hD
    (hm' i a) (hV a) (hmm' i a).1 (hmm' i a).2
  unfold denseRebuiltHeadOutput
  exact (map_delta H.out W hW _ _ hX hY).trans
    ((mul_le_mul_of_nonneg_left hraw (mapLip_nonneg _ _ hW)).trans_eq (by ring))

theorem dense_rebuilt_att_delta (B : Block d) (p : ℕ)
    (x y : DenseSuffix d k) (m m' : DenseLayerPorts B k)
    (R W D e : ℝ) (hR : 0≤R) (hW : 0≤W)
    (hx : DenseSuffixCube R x) (hy : DenseSuffixCube R y)
    (hxy : DenseSuffixClose D x y) (hm : DensePortCube B W m)
    (hm' : DensePortCube B W m') (hmm' : DensePortClose B e m m')
    (hV : ∀ a,valueRadius (B.heads a) (normRadius B R)≤W) (i : Fin k) :
    l1Delta (denseRebuiltAtt B p x m i) (denseRebuiltAtt B p y m' i)≤
      denseAttErrorBound B R W D e := by
  unfold denseRebuiltAtt denseAttErrorBound
  exact (dense_residual_l1_bound (x i) (y i) B.attBias _ _).trans
    (add_le_add (hxy i) (Finset.sum_le_sum (fun a _=>
      dense_rebuilt_head_output_delta B p x y m m' R W D e hR hW
        hx hy hxy hm hm' hmm' hV i a)))

theorem dense_rebuilt_layer_delta (B : Block d) (p : ℕ)
    (x y : DenseSuffix d k) (m m' : DenseLayerPorts B k)
    (R W D e : ℝ) (hR : 0≤R) (hW : 0≤W)
    (hx : DenseSuffixCube R x) (hy : DenseSuffixCube R y)
    (hxy : DenseSuffixClose D x y) (hm : DensePortCube B W m)
    (hm' : DensePortCube B W m') (hmm' : DensePortClose B e m m')
    (hV : ∀ a,valueRadius (B.heads a) (normRadius B R)≤W) :
    DenseSuffixClose (denseLayerErrorBound B R W D e)
      (denseSuffixRebuildLayer B p k x m) (denseSuffixRebuildLayer B p k y m') := by
  intro i
  have hX := dense_rebuilt_att_cube B p x m R W hR hW hx hm hV i
  have hY := dense_rebuilt_att_cube B p y m' R W hR hW hy hm' hV i
  have hD := dense_rebuilt_att_delta B p x y m m' R W D e hR hW hx hy hxy
    hm hm' hmm' hV i
  have hAR := dense_att_cube_nonnegative B R W hR hW
  exact (map_delta (postMap B) (denseAttCubeRadius B R W) hAR _ _ hX hY).trans
    (mul_le_mul_of_nonneg_left hD (mapLip_nonneg _ _ hAR))

end

end LTIntRelease.LTInt.P05

