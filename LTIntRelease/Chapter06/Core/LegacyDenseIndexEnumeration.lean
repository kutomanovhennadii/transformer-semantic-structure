/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Lemma 839. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPolynomialReconstruction

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

def indexOldLength (n : ℕ) := 1+15*(n*n)

def indexSuffixLength : ℕ := 13

theorem index_final_suffix_position (n : ℕ) :
    indexFinalReadPos n=indexOldLength n+(indexSuffixLength-1) := by
  simp [indexFinalReadPos,indexOldLength,indexSuffixLength]

theorem index_poly_old_length : IndexPoly (fun n=>(indexOldLength n:ℝ)) := by
  unfold indexOldLength
  push_cast
  exact index_poly_add (index_poly_const 1 zero_le_one)
    (index_poly_mul (index_poly_const 15 (by norm_num)) (index_poly_mul index_poly_size index_poly_size))

-- No old information occurs in the initial suffix; it contains only
-- the request tokens, including both roles, not the noisy answer.

theorem index_request_suffix_independent {n : ℕ} (B C : IndexBits n)
    (u v : Fin n) (b b' : Bool) (j : Fin indexSuffixLength) :
    indexFullStream B u v b (indexOldLength n+j.val)=
      indexFullStream C u v b' (indexOldLength n+j.val) := by
  have hj : j.val<13 := j.isLt
  let i := 15*(n*n)+j.val
  have hpos : indexOldLength n+j.val=i+1 := by simp [indexOldLength,i]; omega
  rw [hpos,index_next_request_row _ _ _ _ _ (by dsimp [i]; omega)
      (by dsimp [i]; omega),index_next_request_row _ _ _ _ _ (by dsimp [i]; omega)
      (by dsimp [i]; omega)]
  apply congrArg IndexFullToken.lex
  apply index_row_bit_independent
  dsimp [i]
  omega

variable {n d : ℕ}

def denseIndexInput (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (B : IndexBits n) (x : Fin n×Fin n) : State d :=
  fun i c=>embed (indexFullStream B x.1 x.2 false i) c+pos i c

theorem dense_index_input_is_model (M : Model (IndexFullToken n) (IndexFullToken n) d)
    (B : IndexBits n) (x : Fin n×Fin n) :
    denseIndexInput M.embed M.pos B x=input M (indexFullStream B x.1 x.2 false) := rfl

theorem dense_index_initial_suffix_independent
    (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (B C : IndexBits n) (x : Fin n×Fin n) :
    denseSuffixExtract (indexOldLength n) indexSuffixLength (denseIndexInput embed pos B x)=
      denseSuffixExtract (indexOldLength n) indexSuffixLength (denseIndexInput embed pos C x) := by
  funext j c
  unfold denseSuffixExtract denseIndexInput
  rw [index_request_suffix_independent B C x.1 x.2 false false j]

variable (layers : ℕ→Block d)

abbrev DenseIndexPortIndex (K : ℕ) :=
  Σ l:Fin K,Fin indexSuffixLength×Fin (layers l.val).count

def denseIndexPortEquiv (K : ℕ) :
    Fin (Fintype.card (DenseIndexPortIndex layers K))≃DenseIndexPortIndex layers K :=
  (Fintype.equivFin _).symm

abbrev DenseIndexPortType (K : ℕ) (a : Fin (Fintype.card (DenseIndexPortIndex layers K))) :=
  DensePort ((layers (denseIndexPortEquiv layers K a).1.val).heads
    (denseIndexPortEquiv layers K a).2.2)

def denseFlattenIndexPorts (K : ℕ)
    (m : ∀ l:Fin K,DenseLayerPorts (layers l.val) indexSuffixLength) :
    ∀ a,DenseIndexPortType layers K a :=
  fun a=>let j := denseIndexPortEquiv layers K a; m j.1 j.2.1 j.2.2

def denseUnflattenIndexPorts (K : ℕ) (m : ∀ a,DenseIndexPortType layers K a) :
    ∀ l:Fin K,DenseLayerPorts (layers l.val) indexSuffixLength :=
  fun l j a => Equiv.piCongrLeft
    (fun i : DenseIndexPortIndex layers K => DensePort ((layers i.1.val).heads i.2.2))
    (denseIndexPortEquiv layers K) m ⟨l,j,a⟩

theorem dense_unflatten_index_ports (K : ℕ)
    (m : ∀ l:Fin K,DenseLayerPorts (layers l.val) indexSuffixLength) :
    denseUnflattenIndexPorts layers K (denseFlattenIndexPorts layers K m)=m := by
  funext l j a
  let P := fun i : DenseIndexPortIndex layers K => DensePort ((layers i.1.val).heads i.2.2)
  let f : ∀ i, P i := fun i => m i.1 i.2.1 i.2.2
  exact congrFun ((Equiv.piCongrLeft P (denseIndexPortEquiv layers K)).apply_symm_apply f)
    ⟨l, j, a⟩

def denseIndexPorts (embed : IndexFullToken n→V d) (pos : ℕ→V d) (K : ℕ)
    (B : IndexBits n) (x : Fin n×Fin n) : ∀ a,DenseIndexPortType layers K a :=
  denseFlattenIndexPorts layers K
    (denseActualTranscript layers (indexOldLength n) indexSuffixLength K
      (denseIndexInput embed pos B x))

def denseIndexRebuiltLogits (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (out : LocalMap (Fin d) (IndexFullToken n)) (K : ℕ)
    (x : Fin n×Fin n) (m : ∀ a,DenseIndexPortType layers K a) :
    IndexFullToken n→ℝ :=
  let y := denseSuffixExtract (indexOldLength n) indexSuffixLength
    (denseIndexInput embed pos (fun _ _=>false) x)
  evalMap out (denseSuffixReconstruction layers (indexOldLength n) indexSuffixLength y K
    (denseUnflattenIndexPorts layers K m) (Fin.last 12))

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem dense_index_rebuilt_logits_actual
    (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (out : LocalMap (Fin d) (IndexFullToken n)) (K : ℕ)
    (B : IndexBits n) (x : Fin n×Fin n) :
    denseIndexRebuiltLogits layers embed pos out K x (denseIndexPorts layers embed pos K B x)=
      evalMap out (denseNaturalStack layers (denseIndexInput embed pos B x) K (indexFinalReadPos n)) := by
  unfold denseIndexRebuiltLogits denseIndexPorts
  rw [dense_unflatten_index_ports,
    dense_index_initial_suffix_independent embed pos (fun _ _=>false) B x]
  have h := dense_actual_stack_suffix_exact layers (indexOldLength n) indexSuffixLength K
    (by unfold indexOldLength; omega) (denseIndexInput embed pos B x)
  dsimp only
  rw [h]
  unfold denseSuffixExtract
  rw [index_final_suffix_position]
  rfl

-- Finite cap is exactly old prefix + 13 observed suffix positions.
-- The answer is at the next token, not in the input suffix.

theorem dense_index_port_count (K : ℕ) :
    Fintype.card (DenseIndexPortIndex layers K)=
      13*∑ l:Fin K,(layers l.val).count := by
  simpa [DenseIndexPortIndex,indexSuffixLength] using
    dense_transcript_port_count layers indexSuffixLength K

def indexCertifiedLayers (eta : ℝ) (n l : ℕ) : Block (IndexPhysicalWidth n) :=
  if l=0 then indexCertifiedFirst eta n else indexCertifiedSecond eta n

def indexCertifiedHeadCount (l : ℕ) := if l=0 then 2 else 1

theorem index_certified_layers_poly (eta : ℝ) (he : 0<eta) (l : ℕ) :
    IndexPolyBlock (fun n=>indexCertifiedLayers eta n l) (indexCertifiedHeadCount l) := by
  by_cases h : l=0
  · simpa [indexCertifiedLayers,indexCertifiedHeadCount,h] using index_certified_first_poly eta he
  · simpa [indexCertifiedLayers,indexCertifiedHeadCount,h] using index_certified_second_poly eta he

theorem index_certified_port_count (eta : ℝ) (n : ℕ) :
    Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2)=39 := by
  rw [dense_index_port_count]
  simp [Fin.sum_univ_two,indexCertifiedLayers,indexCertifiedFirst,indexCertifiedSecond,
    polynomialIndexBlock,physicalIndexBlock]

theorem index_certified_port_dimension_bound (eta : ℝ) (n : ℕ)
    (a : Fin (Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2))) :
    Module.finrank ℝ (DenseIndexPortType (indexCertifiedLayers eta n) 2 a)≤
      2+indexCodeWidth n := by
  unfold DenseIndexPortType
  rw [dense_port_dimension]
  rcases h : denseIndexPortEquiv (indexCertifiedLayers eta n) 2 a with ⟨l,j,b⟩
  fin_cases l
  · simp [indexCertifiedLayers,indexCertifiedFirst,polynomialIndexBlock,physicalIndexBlock,
      physicalIndexHead,firstIndexHead]
  · simp [indexCertifiedLayers,indexCertifiedSecond,polynomialIndexBlock,physicalIndexBlock,
      physicalIndexHead,secondIndexHead]

def indexCertifiedPortRadius (eta : ℝ) (n l : ℕ) : ℝ :=
  denseNaturalPortRadiusFamily (indexCertifiedLayers eta) (fun _=>2) indexOldLength n l

def indexCertifiedLip (eta : ℝ) (n : ℕ) : ℝ :=
  denseStackReadoutLip (indexCertifiedLayers eta n) (indexConcreteReadout eta n)
    (indexCertifiedPortRadius eta n) 2 2

theorem index_certified_port_radius_poly (eta : ℝ) (he : 0<eta) (l : ℕ) :
    IndexPoly (fun n=>indexCertifiedPortRadius eta n l) :=
  index_poly_natural_port_radius (indexCertifiedLayers eta) indexCertifiedHeadCount
    (index_certified_layers_poly eta he) _ (index_poly_const 2 (by norm_num))
    _ index_poly_old_length l

theorem index_certified_lip_poly (eta : ℝ) (he : 0<eta) :
    IndexPoly (indexCertifiedLip eta) :=
  index_poly_stack_readout (indexCertifiedLayers eta) (indexConcreteReadout eta)
    (index_concrete_readout_poly eta he) indexCertifiedHeadCount
    (index_certified_layers_poly eta he) _ (index_poly_const 2 (by norm_num))
    (indexCertifiedPortRadius eta) (index_certified_port_radius_poly eta he) 2

end

end LTIntRelease.LTInt.P05

