/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPolynomialBlocks

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {d : ℕ→ℕ}

-- A conservative common radius for every actual old-prefix port at
-- a layer. Use p instead of log p only in the polynomial envelope.

def denseLayerOldRadius {D : ℕ} (B : Block D) (R : ℝ) (p : ℕ) : ℝ :=
  ∑ a:Fin B.count,(scoreRadius (B.heads a) (normRadius B R)+
    (p:ℝ)+valueRadius (B.heads a) (normRadius B R))

theorem dense_score_radius_nonnegative {D : ℕ} (H : Head D)
    (R : ℝ) (hR : 0≤R) : 0≤scoreRadius H R := by
  unfold scoreRadius
  exact add_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (scoreScale_nonneg H) (by positivity)) (qRadius_nonneg H R hR))
    (kRadius_nonneg H R hR)) H.bias.bound_nonneg

theorem dense_layer_old_radius_bounds {D : ℕ} (B : Block D) (x : State D)
    (p k : ℕ) (hp : 0<p) (R : ℝ) (hR : 0≤R)
    (hx : ∀ i,Cube R (x i)) :
    ∀ j:Fin k,∀ a:Fin B.count,‖denseLayerActualPorts B p k x j a‖≤denseLayerOldRadius B R p := by
  intro j a
  let S := normRadius B R
  let H := B.heads a
  have hS : 0≤S := mapRadius_nonneg _ _ hR
  have hn (i : ℕ) : Cube S (normalized B x i) :=
    map_bounded _ _ hR _ (hx i)
  have hscore (l : ℕ) (hl : l<p) :
      |denseHeadScores H (normalized B x) (p+j.val) l|≤scoreRadius H S :=
    score_bound H S hS _ _ _ _ (hn _) (hn _)
  have hv0 : 0≤valueRadius H S := mapRadius_nonneg _ _ hS
  have hval (l : ℕ) (hl : l<p) :
      ‖denseHeadValues H (normalized B x) l‖≤valueRadius H S := by
    apply (pi_norm_le_iff_of_nonneg hv0).mpr
    intro c
    rw [Real.norm_eq_abs]
    exact map_bounded H.value S hS _ (hn l) c
  have h := dense_actual_port_radius H (normalized B x) p (p+j.val) hp
    (scoreRadius H S) (valueRadius H S) hscore hval
  have hlog : Real.log (p:ℝ)≤(p:ℝ) := by
    have H' := Real.log_le_sub_one_of_pos (show 0<(p:ℝ) by exact_mod_cast hp)
    linarith
  have hscore0 := dense_score_radius_nonnegative H S hS
  have hp0 : 0≤(p:ℝ) := by positivity
  apply h.trans
  have hsum : scoreRadius H S + (p:ℝ) + valueRadius H S ≤ denseLayerOldRadius B R p :=
    Finset.single_le_sum (f := fun t => scoreRadius (B.heads t) S + (p:ℝ) + valueRadius (B.heads t) S)
      (fun t _ => add_nonneg (add_nonneg (dense_score_radius_nonnegative _ S hS) hp0)
        (mapRadius_nonneg _ _ hS)) (mem_univ a)
  exact max_le (by linarith) (by linarith)

theorem index_poly_layer_old_radius (B : ∀ n,Block (d n)) (J : ℕ)
    (h : IndexPolyBlock B J) (R : ℕ→ℝ) (pR : IndexPoly R)
    (p : ℕ→ℕ) (pp : IndexPoly (fun n=>(p n:ℝ))) :
    IndexPoly (fun n=>denseLayerOldRadius (B n) (R n) (p n)) := by
  unfold denseLayerOldRadius
  apply index_poly_block_sum B J h
  intro a
  let H := fun n=>(B n).heads (Fin.cast (h.count_eq n).symm a)
  have hS := (h.attNorm R pR).1
  have hM := index_poly_head_metadata H (h.heads a)
    (fun n=>normRadius (B n) (R n)) hS
  exact index_poly_add (index_poly_add hM.2.2.1 pp) hM.1

theorem index_poly_layer_port_radius (B : ∀ n,Block (d n)) (J : ℕ)
    (h : IndexPolyBlock B J) (R M : ℕ→ℝ) (pR : IndexPoly R) (pM : IndexPoly M) :
    IndexPoly (fun n=>M n+∑ a:Fin (B n).count,
      valueRadius ((B n).heads a) (normRadius (B n) (R n))) := by
  apply index_poly_add pM
  apply index_poly_block_sum B J h
  intro a
  exact ((h.heads a).value _ (h.attNorm R pR).1).1

theorem index_poly_layer_att_radius (B : ∀ n,Block (d n)) (J : ℕ)
    (h : IndexPolyBlock B J) (R W : ℕ→ℝ) (pR : IndexPoly R) (pW : IndexPoly W) :
    IndexPoly (fun n=>denseAttCubeRadius (B n) (R n) (W n)) := by
  unfold denseAttCubeRadius
  apply index_poly_add _ h.attBias
  apply index_poly_add pR
  apply index_poly_block_sum B J h
  intro a
  exact ((h.heads a).out W pW).1

theorem index_poly_raw_error (H : ∀ n,Head (d n)) (h : IndexPolyHead H)
    (R W D e : ℕ→ℝ) (pR : IndexPoly R) (pW : IndexPoly W)
    (pD : IndexPoly D) (pe : IndexPoly e) :
    IndexPoly (fun n=>denseRawErrorBound (H n) (R n) (W n) (D n) (e n)) := by
  have H' := index_poly_head_metadata H h R pR
  have pS : IndexPoly (fun n=>denseSuffixScoreError (H n) (R n) (D n)) :=
    index_poly_mul (index_poly_mul (index_poly_const 2 (by norm_num)) H'.2.2.2) pD
  have pV : IndexPoly (fun n=>denseSuffixValueError (H n) (R n) (D n)) :=
    index_poly_mul H'.2.1 pD
  have pHalf : IndexPoly (fun n=>W n/2) := by
    simpa [div_eq_mul_inv] using index_poly_mul pW (index_poly_const (1/2) (by norm_num))
  exact index_poly_add (index_poly_add (index_poly_add pe pV) (index_poly_mul H'.1 pS))
    (index_poly_mul pHalf (index_poly_add pe pS))

theorem index_poly_layer_error (B : ∀ n,Block (d n)) (J : ℕ)
    (h : IndexPolyBlock B J) (R W D e : ℕ→ℝ) (pR : IndexPoly R)
    (pW : IndexPoly W) (pD : IndexPoly D) (pe : IndexPoly e) :
    IndexPoly (fun n=>denseLayerErrorBound (B n) (R n) (W n) (D n) (e n)) := by
  have pAR := index_poly_layer_att_radius B J h R W pR pW
  have pS := (h.attNorm R pR).1
  have pT := index_poly_mul (h.attNorm R pR).2 pD
  have psum : IndexPoly (fun n=>∑ a:Fin (B n).count,
      mapLip ((B n).heads a).out (W n)*(((B n).heads a).vdim:ℝ)*
        denseRawErrorBound ((B n).heads a) (normRadius (B n) (R n))
          (W n) (normLip (B n) (R n)*D n) (e n)) := by
    apply index_poly_block_sum B J h
    intro a
    let H := fun n=>(B n).heads (Fin.cast (h.count_eq n).symm a)
    have hH := h.heads a
    exact index_poly_mul (index_poly_mul (hH.out W pW).2 hH.vdim)
      (index_poly_raw_error H hH _ W _ e pS pW pT pe)
  exact index_poly_mul (h.post _ pAR).2 (index_poly_add pD psum)

variable (layers : ∀ n,ℕ→Block (d n))

def denseNaturalRadiusFamily (R0 : ℕ→ℝ) (n : ℕ) : ℕ→ℝ
  | 0=>R0 n
  | l+1=>blockRadius (layers n l) (denseNaturalRadiusFamily R0 n l)

theorem index_poly_natural_radius (J : ℕ→ℕ)
    (h : ∀ l,IndexPolyBlock (fun n=>layers n l) (J l))
    (R0 : ℕ→ℝ) (pR : IndexPoly R0) (l : ℕ) :
    IndexPoly (fun n=>denseNaturalRadiusFamily layers R0 n l) := by
  induction l with
  | zero=>exact pR
  | succ l ih=>exact index_poly_block_radius _ (J l) (h l) _ ih

theorem dense_natural_radius_family_valid (R0 : ℕ→ℝ) (n : ℕ)
    (hR : 0≤R0 n) (x : State (d n)) (hx : ∀ i,Cube (R0 n) (x i)) (l : ℕ) :
    0≤denseNaturalRadiusFamily layers R0 n l ∧
    ∀ i,Cube (denseNaturalRadiusFamily layers R0 n l)
      (denseNaturalStack (layers n) x l i) := by
  induction l with
  | zero=>exact ⟨hR,hx⟩
  | succ l ih=>exact ⟨blockRadius_nonneg _ _ ih.1,
      block_bound _ _ ih.1 _ ih.2⟩

def denseNaturalPortRadiusFamily (R0 : ℕ→ℝ) (p : ℕ→ℕ) (n l : ℕ) : ℝ :=
  denseLayerOldRadius (layers n l) (denseNaturalRadiusFamily layers R0 n l) (p n)

theorem index_poly_natural_port_radius (J : ℕ→ℕ)
    (h : ∀ l,IndexPolyBlock (fun n=>layers n l) (J l))
    (R0 : ℕ→ℝ) (pR : IndexPoly R0)
    (p : ℕ→ℕ) (pp : IndexPoly (fun n=>(p n:ℝ))) (l : ℕ) :
    IndexPoly (fun n=>denseNaturalPortRadiusFamily layers R0 p n l) :=
  index_poly_layer_old_radius _ (J l) (h l) _
    (index_poly_natural_radius layers J h R0 pR l) p pp

theorem dense_natural_transcript_radius_valid (R0 : ℕ→ℝ) (p : ℕ→ℕ)
    (n k K : ℕ) (hR : 0≤R0 n) (hp : 0<p n)
    (x : State (d n)) (hx : ∀ i,Cube (R0 n) (x i)) :
    ∀ l:Fin K,∀ j a,‖denseActualTranscript (layers n) (p n) k K x l j a‖≤
      denseNaturalPortRadiusFamily layers R0 p n l.val := by
  intro l
  have H := dense_natural_radius_family_valid layers R0 n hR x hx l.val
  exact dense_layer_old_radius_bounds _ _ _ _ hp _ H.1 H.2

theorem index_poly_stack_radius_error (J : ℕ→ℕ)
    (h : ∀ l,IndexPolyBlock (fun n=>layers n l) (J l))
    (R0 : ℕ→ℝ) (pR : IndexPoly R0) (M : ℕ→ℕ→ℝ)
    (pM : ∀ l,IndexPoly (fun n=>M n l)) (K : ℕ) :
    IndexPoly (fun n=>denseStackRadius (layers n) (M n) (R0 n) K) ∧
    IndexPoly (fun n=>denseStackError (layers n) (M n) (R0 n) 0 1 K) := by
  induction K with
  | zero=>exact ⟨pR,index_poly_const 0 le_rfl⟩
  | succ K ih=>
    let R := fun n=>denseStackRadius (layers n) (M n) (R0 n) K
    let W := fun n=>denseStackPortRadius (layers n) (M n) (R0 n) K
    let D := fun n=>denseStackError (layers n) (M n) (R0 n) 0 1 K
    have pW : IndexPoly W :=
      index_poly_layer_port_radius _ (J K) (h K) R _ ih.1 (pM K)
    have pAR := index_poly_layer_att_radius _ (J K) (h K) R W ih.1 pW
    exact ⟨((h K).post _ pAR).1,index_poly_layer_error _ (J K) (h K)
      R W D (fun _=>1) ih.1 pW ih.2 (index_poly_const 1 zero_le_one)⟩

theorem index_poly_stack_readout {T : ℕ→Type*} [∀ n,Fintype (T n)]
    (out : ∀ n,LocalMap (Fin (d n)) (T n)) (hOut : IndexPolyMap out)
    (J : ℕ→ℕ) (h : ∀ l,IndexPolyBlock (fun n=>layers n l) (J l))
    (R0 : ℕ→ℝ) (pR : IndexPoly R0) (M : ℕ→ℕ→ℝ)
    (pM : ∀ l,IndexPoly (fun n=>M n l)) (K : ℕ) :
    IndexPoly (fun n=>denseStackReadoutLip (layers n) (out n) (M n) (R0 n) K) := by
  have H := index_poly_stack_radius_error layers J h R0 pR M pM K
  exact index_poly_mul (hOut _ H.1).2 H.2

end

end LTIntRelease.LTInt.P05

