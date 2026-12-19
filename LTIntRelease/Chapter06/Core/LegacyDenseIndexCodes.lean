/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyDenseIndexEnumeration

import Mathlib.MeasureTheory.Measure.Haar.OfBasis

namespace LTIntRelease.LTInt.P05

open Finset MeasureTheory Metric LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {n d : ℕ} (layers : ℕ→Block d)

theorem dense_unflatten_index_bounds (K : ℕ) (M : ℕ→ℝ)
    (m : ∀ a,DenseIndexPortType layers K a)
    (hm : ∀ a,‖m a‖≤M (denseIndexPortEquiv layers K a).1.val) :
    ∀ l:Fin K,∀ j a,‖denseUnflattenIndexPorts layers K m l j a‖≤M l.val := by
  intro l j a
  let P := fun i : DenseIndexPortIndex layers K => DensePort ((layers i.1.val).heads i.2.2)
  let E := denseIndexPortEquiv layers K
  have aux (i : DenseIndexPortIndex layers K) : ‖Equiv.piCongrLeft P E m i‖ ≤ M i.1.val := by
    obtain ⟨b,rfl⟩ := E.surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    exact hm b
  exact aux ⟨l,j,a⟩

theorem dense_unflatten_index_distance (K : ℕ) (e : ℝ)
    (m m' : ∀ a,DenseIndexPortType layers K a)
    (h : ∀ a,dist (m a) (m' a)≤e) :
    ∀ l:Fin K,∀ j a,
      dist (denseUnflattenIndexPorts layers K m l j a)
        (denseUnflattenIndexPorts layers K m' l j a)≤e := by
  intro l j a
  let P := fun i : DenseIndexPortIndex layers K => DensePort ((layers i.1.val).heads i.2.2)
  let E := denseIndexPortEquiv layers K
  have aux (i : DenseIndexPortIndex layers K) : dist (Equiv.piCongrLeft P E m i)
      (Equiv.piCongrLeft P E m' i) ≤ e := by
    obtain ⟨b,rfl⟩ := E.surjective i
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    exact h b
  exact aux ⟨l,j,a⟩

theorem dense_index_flat_port_bounds (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (K : ℕ) (M : ℕ→ℝ)
    (h : ∀ (B : IndexBits n) (x : Fin n×Fin n) (l : Fin K) j a,
      ‖denseActualTranscript layers (indexOldLength n) indexSuffixLength K
        (denseIndexInput embed pos B x) l j a‖≤M l.val) :
    ∀ B x a,‖denseIndexPorts layers embed pos K B x a‖≤M (denseIndexPortEquiv layers K a).1.val := by
  intro B x a
  exact h B x _ _ _

def indexLogitContrast (z : IndexFullToken n→ℝ) : ℝ :=
  z (indexBitEmission n true)-z (indexBitEmission n false)

-- The SAME reconstructed suffix function is used for natural and
-- mixed messages. The initial suffix is independent of the array.

theorem dense_index_flat_contrast_stability
    (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (out : LocalMap (Fin d) (IndexFullToken n)) (K : ℕ)
    (M : ℕ→ℝ) (R e : ℝ) (hM : ∀ l,0≤M l) (hR : 0≤R)
    (x : Fin n×Fin n)
    (hx : DenseSuffixCube R (denseSuffixExtract (indexOldLength n) indexSuffixLength
      (denseIndexInput embed pos (fun _ _=>false) x)))
    (m m' : ∀ a,DenseIndexPortType layers K a)
    (hm : ∀ a,‖m a‖≤M (denseIndexPortEquiv layers K a).1.val)
    (hm' : ∀ a,‖m' a‖≤M (denseIndexPortEquiv layers K a).1.val)
    (hmm' : ∀ a,dist (m a) (m' a)≤e) :
    |indexLogitContrast (denseIndexRebuiltLogits layers embed pos out K x m)-
      indexLogitContrast (denseIndexRebuiltLogits layers embed pos out K x m')|≤
      2*denseStackReadoutLip layers out M R K*e := by
  unfold indexLogitContrast denseIndexRebuiltLogits
  exact dense_stack_contrast_stability layers out (indexBitEmission n false)
    (indexBitEmission n true) M R e hM hR (indexOldLength n) _ hx K _ _
    (dense_unflatten_index_bounds layers K M m hm)
    (dense_unflatten_index_bounds layers K M m' hm')
    (dense_unflatten_index_distance layers K e m m' hmm') (Fin.last 12)

-- Finite quantization on the complete physical ball; outside it the
-- Arbitrary fallback is never used in the two addressed estimates.

theorem dense_port_fin_quantizer (H : Head d)
    [MeasurableSpace (DensePort H)] [BorelSpace (DensePort H)]
    (R eps : ℝ) (hR : 0≤R) (he : 0<eps) :
    ∃ (cap : ℕ) (quant : DensePort H→Fin cap),
      0<cap ∧
      Real.log (cap:ℝ)≤((1+H.vdim:ℕ):ℝ)*Real.log (1+2*R/eps) ∧
      ∀ a b,‖a‖≤R→‖b‖≤R→quant a=quant b→dist a b≤2*eps := by
  classical
  let mu := (Module.finBasis ℝ (DensePort H)).addHaar
  obtain ⟨P,code,hP,hcenter,hnear,hdiam,hcard⟩ :=
    dense_port_finite_code H mu R eps hR he
  let e := Fintype.equivFin {x:DensePort H // x∈P}
  have hcap : Fintype.card {x:DensePort H // x∈P}=P.card := by simp
  let quant (a : DensePort H) : Fin (Fintype.card {x:DensePort H // x∈P}) :=
    if h:‖a‖≤R then e (code ⟨a,h⟩) else e (code ⟨0,by simpa using hR⟩)
  refine ⟨_,quant,by rw [hcap]; exact hP,?_,?_⟩
  · rw [hcap]
    have H' := (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hcard
    exact H'
  · intro a b ha hb hab
    have h : e (code ⟨a,ha⟩)=e (code ⟨b,hb⟩) := by
      simpa [quant,ha,hb] using hab
    exact hdiam ⟨a,ha⟩ ⟨b,hb⟩ (e.injective h)

-- The finite index has a dependent physical output type, so the
-- radius, dimension and finite code are chosen separately per port.

theorem dense_index_all_fin_quantizers (K : ℕ) (M : ℕ→ℝ)
    (eps : ℝ) (hM : ∀ l,0≤M l) (he : 0<eps) :
    ∃ (cap : Fin (Fintype.card (DenseIndexPortIndex layers K))→ℕ)
      (quant : ∀ a,DenseIndexPortType layers K a→Fin (cap a)),
      (∀ a,0<cap a) ∧
      (∀ a,Real.log (cap a:ℝ)≤
        (Module.finrank ℝ (DenseIndexPortType layers K a):ℝ)*
          Real.log (1+2*M (denseIndexPortEquiv layers K a).1.val/eps)) ∧
      (∀ a x y,‖x‖≤M (denseIndexPortEquiv layers K a).1.val→
        ‖y‖≤M (denseIndexPortEquiv layers K a).1.val→
        quant a x=quant a y→dist x y≤2*eps) := by
  classical
  have h (a : Fin (Fintype.card (DenseIndexPortIndex layers K))) :=
    dense_port_fin_quantizer ((layers (denseIndexPortEquiv layers K a).1.val).heads
      (denseIndexPortEquiv layers K a).2.2)
      (M (denseIndexPortEquiv layers K a).1.val) eps (hM _) he
  choose cap quant hcap hc hdiam using h
  refine ⟨cap,quant,hcap,?_,hdiam⟩
  intro a
  unfold DenseIndexPortType
  rw [dense_port_dimension]
  exact hc a

end

end LTIntRelease.LTInt.P05

