/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPhysicalMapPoly

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {d : ℕ→ℕ}

theorem index_poly_head_scale (H : ∀ n,Head (d n)) :
    IndexPoly (fun n=>scoreScale (H n)) := by
  apply index_poly_mono (index_poly_const 1 zero_le_one)
  intro n hn
  have h : (1:ℝ)≤(H n).qdim := by exact_mod_cast (H n).qdim_pos
  have h' : (1:ℝ)≤Real.sqrt ((H n).qdim:ℝ) := by
    simpa using Real.sqrt_le_sqrt h
  unfold scoreScale
  exact ⟨by positivity,(div_le_iff₀ (by linarith : 0<Real.sqrt ((H n).qdim:ℝ))).mpr
    (by linarith)⟩

theorem index_poly_head_metadata (H : ∀ n,Head (d n)) (h : IndexPolyHead H)
    (R : ℕ→ℝ) (hR : IndexPoly R) :
    IndexPoly (fun n=>valueRadius (H n) (R n)) ∧
    IndexPoly (fun n=>valueLip (H n) (R n)) ∧
    IndexPoly (fun n=>scoreRadius (H n) (R n)) ∧
    IndexPoly (fun n=>scoreLip (H n) (R n)) := by
  have hQ := h.query R hR
  have hK := h.key R hR
  have hV := h.value R hR
  have hqr : IndexPoly (fun n=>qRadius (H n) (R n)) :=
    index_poly_mul (index_poly_mul h.qdim h.qpos) hQ.1
  have hkr : IndexPoly (fun n=>kRadius (H n) (R n)) :=
    index_poly_mul (index_poly_mul h.qdim h.kpos) hK.1
  have hql : IndexPoly (fun n=>qLip (H n) (R n)) := index_poly_mul h.qpos hQ.2
  have hkl : IndexPoly (fun n=>kLip (H n) (R n)) := index_poly_mul h.kpos hK.2
  have hs := index_poly_mul (index_poly_head_scale H) h.qdim
  exact ⟨hV.1,hV.2,index_poly_add (index_poly_mul (index_poly_mul hs hqr) hkr) h.bias,
    index_poly_mul hs (index_poly_add (index_poly_mul hqr hkl) (index_poly_mul hkr hql))⟩

-- Fixed head count; their individual dimensions may grow with n.

structure IndexPolyBlock (B : ∀ n,Block (d n)) (J : ℕ) : Prop where
  count_eq : ∀ n,(B n).count=J
  heads : ∀ a:Fin J,IndexPolyHead (fun n=>(B n).heads (Fin.cast (count_eq n).symm a))
  attNorm : IndexPolyMap (fun n=>(B n).attNorm)
  attBias : IndexPoly (fun n=>∑ c,|(B n).attBias c|)
  post : IndexPolyMap (fun n=>postMap (B n))

theorem index_poly_block_sum (B : ∀ n,Block (d n)) (J : ℕ)
    (h : IndexPolyBlock B J) (f : ∀ n,Fin (B n).count→ℝ)
    (hf : ∀ j:Fin J,IndexPoly (fun n=>f n (Fin.cast (h.count_eq n).symm j))) :
    IndexPoly (fun n=>∑ a:Fin (B n).count,f n a) := by
  have H := index_poly_sum (fun j:Fin J=>fun n=>f n (Fin.cast (h.count_eq n).symm j)) hf
  have he : (fun n=>∑ a:Fin (B n).count,f n a)=
      (fun n=>∑ j:Fin J,f n (Fin.cast (h.count_eq n).symm j)) := by
    funext n
    symm
    exact Fintype.sum_equiv (finCongr (h.count_eq n).symm) _ _ (fun _=>rfl)
  rw [he]
  exact H

theorem index_poly_postmap (B : ∀ n,Block (d n))
    (hd : IndexPoly (fun n=>(d n:ℝ)))
    (hn : IndexPolyMap (fun n=>(B n).ffNorm))
    (hf : IndexPolyMap (fun n=>(B n).ff))
    (ha : IndexPolyMap (fun n=>(B n).afterAtt))
    (hb : IndexPolyMap (fun n=>(B n).afterFF)) :
    IndexPolyMap (fun n=>postMap (B n)) := by
  have hId : IndexPolyMap (fun n=>identity (I:=Fin (d n))) :=
    index_poly_map_identity (by simpa using hd)
  have hComp := index_poly_map_compose (fun n=>(B n).ffNorm) (fun n=>(B n).ff) hn hf
  have hres := index_poly_map_add (fun n=>identity (I:=Fin (d n)))
    (fun n=>compose (B n).ff (B n).ffNorm) hId hComp
  have hres' : IndexPolyMap (fun n=>ffResidual (B n)) := hres
  exact index_poly_map_compose _ _
    (index_poly_map_compose _ _ ha hres') hb

def indexCertifiedFirst (eta : ℝ) (n : ℕ) : Block (IndexPhysicalWidth n) :=
  let a := indexConcretePlan n eta
  polynomialIndexBlock (count:=2)
    (fun j=>firstIndexHead n (indexOutWidth n) (decide (j.val=1)) a.marker)
    (zeroIndexFF (indexRegisterWidth n (indexOutWidth n))) 1 a.scale (by norm_num)

def indexCertifiedSecond (eta : ℝ) (n : ℕ) : Block (IndexPhysicalWidth n) :=
  let a := indexConcretePlan n eta
  polynomialIndexBlock (count:=1)
    (fun _=>secondIndexHead n (indexOutWidth n) a.joint)
    (finalIndexFF n (indexOutWidth n)) 1 a.scale (by norm_num)

theorem index_certified_first_forward (eta : ℝ) (n : ℕ)
    (x : State (IndexPhysicalWidth n)) :
    blockEval (indexCertifiedFirst eta n) x=
      blockEval (indexFirstBlock n (indexOutWidth n) (indexConcretePlan n eta).marker
        1 (indexConcretePlan n eta).scale (by norm_num)) x := by
  exact polynomial_index_block_eval_exact _ _ _ _ _ _

theorem index_certified_second_forward (eta : ℝ) (n : ℕ)
    (x : State (IndexPhysicalWidth n)) :
    blockEval (indexCertifiedSecond eta n) x=
      blockEval (indexSecondBlock n (indexOutWidth n) (indexConcretePlan n eta).joint
        1 (indexConcretePlan n eta).scale (by norm_num)) x := by
  exact polynomial_index_block_eval_exact _ _ _ _ _ _

theorem index_certified_first_poly (eta : ℝ) (he : 0<eta) :
    IndexPolyBlock (indexCertifiedFirst eta) 2 := by
  have hr : IndexPolyMap (fun n=>rms (fun _ : Fin (IndexPhysicalWidth n)=>1) 1 (by norm_num)) :=
    index_poly_map_rms (by simpa using index_poly_physical_width)
  have hi : IndexPolyMap (fun n=>identity (I:=Fin (IndexPhysicalWidth n))) :=
    index_poly_map_identity (by simpa using index_poly_physical_width)
  refine ⟨fun n=>rfl,?_,hr,?_,?_⟩
  · intro a
    fin_cases a
    · exact index_concrete_first_head_poly eta he false
    · exact index_concrete_first_head_poly eta he true
  · have h := index_poly_const 0 le_rfl
    simpa [indexCertifiedFirst,polynomialIndexBlock,physicalIndexBlock] using h
  · exact index_poly_postmap _ index_poly_physical_width hr
      (index_concrete_zero_ff_poly eta he) hi hi

theorem index_certified_second_poly (eta : ℝ) (he : 0<eta) :
    IndexPolyBlock (indexCertifiedSecond eta) 1 := by
  have hr : IndexPolyMap (fun n=>rms (fun _ : Fin (IndexPhysicalWidth n)=>1) 1 (by norm_num)) :=
    index_poly_map_rms (by simpa using index_poly_physical_width)
  have hi : IndexPolyMap (fun n=>identity (I:=Fin (IndexPhysicalWidth n))) :=
    index_poly_map_identity (by simpa using index_poly_physical_width)
  refine ⟨fun n=>rfl,?_,hr,?_,?_⟩
  · intro a
    exact index_concrete_second_head_poly eta he
  · have h := index_poly_const 0 le_rfl
    simpa [indexCertifiedSecond,polynomialIndexBlock,physicalIndexBlock] using h
  · exact index_poly_postmap _ index_poly_physical_width hr
      (index_concrete_final_ff_poly eta he) hi hi

-- Both actual unrounded forward radii and arbitrary reconstructed
-- radii use value/position bounds, never an exponential in scores.

theorem index_poly_block_radius (B : ∀ n,Block (d n)) (J : ℕ)
    (h : IndexPolyBlock B J) (R : ℕ→ℝ) (pR : IndexPoly R) :
    IndexPoly (fun n=>blockRadius (B n) (R n)) := by
  let S := fun n=>normRadius (B n) (R n)
  have pS : IndexPoly S := (h.attNorm R pR).1
  have hsum : IndexPoly (fun n=>∑ a:Fin (B n).count,outputRadius ((B n).heads a) (S n)) := by
    apply index_poly_block_sum B J h
    intro a
    let H := fun n=>(B n).heads (Fin.cast (h.count_eq n).symm a)
    have pV := (index_poly_head_metadata H (h.heads a) S pS).1
    exact ((h.heads a).out _ pV).1
  have pAtt : IndexPoly (fun n=>attRadius (B n) (R n)) :=
    index_poly_add (index_poly_add pR hsum) h.attBias
  exact (h.post _ pAtt).1

end

end LTIntRelease.LTInt.P05

