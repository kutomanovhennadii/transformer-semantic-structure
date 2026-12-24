/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Lemma 839. -/
import LTIntRelease.Chapter06.Core.LegacyPolynomialLocalCertificates

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

variable {d k : ℕ}

variable (layers : ℕ→Block d)

-- M l is a common radius for old-port values and all their cover
-- centers at layer l; logmass does not enter the value radius.

def denseStackRadius (M : ℕ→ℝ) (R0 : ℝ) : ℕ→ℝ
  | 0=>R0
  | l+1=>
    let R := denseStackRadius M R0 l
    let B := layers l
    denseLayerCubeRadius B R
      (M l+∑ a:Fin B.count,valueRadius (B.heads a) (normRadius B R))

def denseStackPortRadius (M : ℕ→ℝ) (R0 : ℝ) (l : ℕ) : ℝ :=
  M l+∑ a:Fin (layers l).count,
    valueRadius ((layers l).heads a) (normRadius (layers l) (denseStackRadius layers M R0 l))

theorem dense_stack_radius_nonnegative (M : ℕ→ℝ) (R0 : ℝ)
    (hM : ∀ l,0≤M l) (hR : 0≤R0) (l : ℕ) :
    0≤denseStackRadius layers M R0 l := by
  induction l with
  | zero=>exact hR
  | succ l ih=>
    have hW : 0≤M l+∑ a:Fin (layers l).count,
        valueRadius ((layers l).heads a) (normRadius (layers l) (denseStackRadius layers M R0 l)) :=
      add_nonneg (hM l) (Finset.sum_nonneg (fun a _=>
        mapRadius_nonneg _ _ (mapRadius_nonneg _ _ ih)))
    unfold denseStackRadius denseLayerCubeRadius
    exact mapRadius_nonneg _ _ (dense_att_cube_nonnegative _ _ _ ih hW)

theorem dense_stack_port_radius_ge (M : ℕ→ℝ) (R0 : ℝ)
    (hM : ∀ l,0≤M l) (hR : 0≤R0) (l : ℕ) :
    M l≤denseStackPortRadius layers M R0 l ∧
      ∀ a:Fin (layers l).count,valueRadius ((layers l).heads a)
        (normRadius (layers l) (denseStackRadius layers M R0 l))≤
          denseStackPortRadius layers M R0 l := by
  have h := dense_stack_radius_nonnegative layers M R0 hM hR l
  have hv (a : Fin (layers l).count) : 0≤valueRadius ((layers l).heads a)
      (normRadius (layers l) (denseStackRadius layers M R0 l)) :=
    mapRadius_nonneg _ _ (mapRadius_nonneg _ _ h)
  unfold denseStackPortRadius
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg (fun a _=>hv a)),?_⟩
  intro a
  exact (Finset.single_le_sum (fun j _=>hv j) (mem_univ a)).trans
    (le_add_of_nonneg_left (hM l))

theorem dense_port_cube_mono (B : Block d) (m : DenseLayerPorts B k)
    (R W : ℝ) (h : R≤W) (hm : DensePortCube B R m) : DensePortCube B W m :=
  fun i a c=>(hm i a c).trans h

def denseStackError (M : ℕ→ℝ) (R0 D0 e : ℝ) : ℕ→ℝ
  | 0=>D0
  | l+1=>denseLayerErrorBound (layers l) (denseStackRadius layers M R0 l)
      (denseStackPortRadius layers M R0 l)
      (denseStackError M R0 D0 e l) e

-- Every layer's bound is homogeneous in state and port errors.

theorem dense_layer_error_scale (B : Block d) (R W D e c : ℝ) :
    denseLayerErrorBound B R W (c*D) (c*e)=
      c*denseLayerErrorBound B R W D e := by
  unfold denseLayerErrorBound denseAttErrorBound denseRawErrorBound
    denseSuffixValueError denseSuffixScoreError
  have H (a : Fin B.count) :
      mapLip (B.heads a).out W*((B.heads a).vdim:ℝ)*
        (c*e+valueLip (B.heads a) (normRadius B R)*(normLip B R*(c*D))+
          valueRadius (B.heads a) (normRadius B R)*
            (2*scoreLip (B.heads a) (normRadius B R)*(normLip B R*(c*D)))+
          W/2*(c*e+2*scoreLip (B.heads a) (normRadius B R)*(normLip B R*(c*D))))=
      c*(mapLip (B.heads a).out W*((B.heads a).vdim:ℝ)*
        (e+valueLip (B.heads a) (normRadius B R)*(normLip B R*D)+
          valueRadius (B.heads a) (normRadius B R)*
            (2*scoreLip (B.heads a) (normRadius B R)*(normLip B R*D))+
          W/2*(e+2*scoreLip (B.heads a) (normRadius B R)*(normLip B R*D)))) := by ring
  simp_rw [H]
  rw [← Finset.mul_sum]
  ring

theorem dense_stack_error_homogeneous (M : ℕ→ℝ) (R0 e : ℝ) (K : ℕ) :
    denseStackError layers M R0 0 e K=e*denseStackError layers M R0 0 1 K := by
  induction K with
  | zero=>simp [denseStackError]
  | succ K ih=>
    unfold denseStackError
    rw [ih, ← dense_layer_error_scale, mul_one]

-- Covers BOTH reached and rounded-message reconstructions at every
-- stage. Thus the chosen radius is valid throughout the entire
-- product of cover balls, not only on the natural trajectory.

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem dense_stack_uniform_stability (M : ℕ→ℝ) (R0 D0 e : ℝ)
    (hM : ∀ l,0≤M l) (hR : 0≤R0)
    (p : ℕ) (x y : DenseSuffix d k)
    (hx : DenseSuffixCube R0 x) (hy : DenseSuffixCube R0 y)
    (hxy : DenseSuffixClose D0 x y) (K : ℕ)
    (m m' : ∀ l:Fin K,DenseLayerPorts (layers l.val) k)
    (hm : ∀ l,DensePortCube (layers l.val) (M l.val) (m l))
    (hm' : ∀ l,DensePortCube (layers l.val) (M l.val) (m' l))
    (hmm' : ∀ l,DensePortClose (layers l.val) e (m l) (m' l)) :
    DenseSuffixCube (denseStackRadius layers M R0 K)
      (denseSuffixReconstruction layers p k x K m) ∧
    DenseSuffixCube (denseStackRadius layers M R0 K)
      (denseSuffixReconstruction layers p k y K m') ∧
    DenseSuffixClose (denseStackError layers M R0 D0 e K)
      (denseSuffixReconstruction layers p k x K m)
      (denseSuffixReconstruction layers p k y K m') := by
  induction K with
  | zero=>exact ⟨hx,hy,hxy⟩
  | succ K ih=>
    let X := denseSuffixReconstruction layers p k x K (fun l=>m l.castSucc)
    let Y := denseSuffixReconstruction layers p k y K (fun l=>m' l.castSucc)
    let B := layers K
    let R := denseStackRadius layers M R0 K
    let W := denseStackPortRadius layers M R0 K
    let D := denseStackError layers M R0 D0 e K
    let a := m (Fin.last K)
    let a' := m' (Fin.last K)
    have H := ih (fun l=>m l.castSucc) (fun l=>m' l.castSucc)
      (fun l=>hm l.castSucc) (fun l=>hm' l.castSucc) (fun l=>hmm' l.castSucc)
    have hR' := dense_stack_radius_nonnegative layers M R0 hM hR K
    have hW := dense_stack_port_radius_ge layers M R0 hM hR K
    have hW0 : 0≤W := (hM K).trans hW.1
    have ha : DensePortCube B W a :=
      dense_port_cube_mono B a (M K) W hW.1 (hm (Fin.last K))
    have ha' : DensePortCube B W a' :=
      dense_port_cube_mono B a' (M K) W hW.1 (hm' (Fin.last K))
    exact ⟨dense_rebuilt_layer_cube B p X a R W hR' hW0 H.1 ha hW.2,
      dense_rebuilt_layer_cube B p Y a' R W hR' hW0 H.2.1 ha' hW.2,
      dense_rebuilt_layer_delta B p X Y a a' R W D e hR' hW0
        H.1 H.2.1 H.2.2 ha ha' (hmm' (Fin.last K)) hW.2⟩

-- Same natural suffix input: the only changed coordinates are the
-- transmitted port values. One finite Lipschitz constant suffices.

theorem dense_stack_port_lipschitz {T : Type*} [Fintype T]
    (out : LocalMap (Fin d) T) (M : ℕ→ℝ) (R0 e : ℝ)
    (hM : ∀ l,0≤M l) (hR : 0≤R0)
    (p : ℕ) (x : DenseSuffix d k) (hx : DenseSuffixCube R0 x)
    (K : ℕ) (m m' : ∀ l:Fin K,DenseLayerPorts (layers l.val) k)
    (hm : ∀ l,DensePortCube (layers l.val) (M l.val) (m l))
    (hm' : ∀ l,DensePortCube (layers l.val) (M l.val) (m' l))
    (hmm' : ∀ l,DensePortClose (layers l.val) e (m l) (m' l))
    (i : Fin k) (t : T) :
    |evalMap out (denseSuffixReconstruction layers p k x K m i) t-
      evalMap out (denseSuffixReconstruction layers p k x K m' i) t|≤
      (mapLip out (denseStackRadius layers M R0 K)*
        denseStackError layers M R0 0 1 K)*e := by
  have hxx : DenseSuffixClose 0 x x := by
    intro i
    simp [l1Delta]
  have H := dense_stack_uniform_stability layers M R0 0 e hM hR p x x hx hx hxx
    K m m' hm hm' hmm'
  let a := denseSuffixReconstruction layers p k x K m i
  let b := denseSuffixReconstruction layers p k x K m' i
  let R := denseStackRadius layers M R0 K
  have hR' := dense_stack_radius_nonnegative layers M R0 hM hR K
  have hD := H.2.2 i
  rw [dense_stack_error_homogeneous] at hD
  exact (coord_le_delta _ _ t).trans
    ((map_delta out R hR' a b (H.1 i) (H.2.1 i)).trans
      ((mul_le_mul_of_nonneg_left hD (mapLip_nonneg _ _ hR')).trans_eq (by ring)))

end

end LTIntRelease.LTInt.P05

