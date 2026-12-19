/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexRmsMargins

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01 LTIntRelease.LTabs.A04

open LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps AnchorSimulation HeadKernel

open scoped BigOperators

noncomputable section

variable {n kOut : ℕ}

def naturalIndexState (B : IndexBits n) (u v : Fin n) (b : Bool)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) : IndexState n kOut :=
  initialIndexState (indexFullStream B u v b) oc cat

theorem natural_index_state_cube (B : IndexBits n) (u v : Fin n) (b : Bool)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ)
    (hoc : ∀ i k,|oc i k|≤1) (hcat : ∀ i j,|cat i j|≤1) :
    ∀ i,Cube 1 (naturalIndexState B u v b oc cat i) := by
  intro i j
  obtain ⟨r,rfl⟩ := (indexRegEquiv n kOut).surjective j
  change |readReg (naturalIndexState B u v b oc cat i) r|≤1
  unfold naturalIndexState
  rw [initial_index_register]
  cases r with
  | inl bk =>
    rcases bk with ⟨bank,k⟩
    fin_cases bank <;> simp [indexInputRegister,first_role_feature_bounded,
      second_role_feature_bounded]
    all_goals
      split <;> simp [address_sign_abs]
  | inr r =>
    cases r with
    | inl k=>exact hoc i k
    | inr j =>
      fin_cases j <;> simp [indexInputRegister,table_bit_feature_bounded,hcat]
      all_goals split <;> norm_num

theorem natural_index_zero_slots (B : IndexBits n) (u v : Fin n) (b : Bool)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) :
    (∀ i k,readReg (naturalIndexState B u v b oc cat i) (codeReg 4 k)=0 ∧
      readReg (naturalIndexState B u v b oc cat i) (codeReg 5 k)=0) ∧
    (∀ i,readReg (naturalIndexState B u v b oc cat i) (scalarReg 8)=0 ∧
      readReg (naturalIndexState B u v b oc cat i) (scalarReg 9)=0) := by
  unfold naturalIndexState
  simp [initial_index_register,indexInputRegister,codeReg,scalarReg]

theorem natural_index_final_marker (B : IndexBits n) (u v : Fin n) (b : Bool)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) (i : ℕ) :
    readReg (naturalIndexState B u v b oc cat i) (scalarReg 3)=
      if i=indexFinalReadPos n then 1 else 0 := by
  simp [naturalIndexState,initial_index_register,indexInputRegister,scalarReg]

def physicalWorkPair (A eps s : ℝ) (u : IndexState n kOut) (i : ℕ) :
    JointCoordinates n→ℝ :=
  Sum.elim (fun k=>readReg (firstDecodedState A eps s u i) (codeReg 4 k))
    (fun k=>readReg (firstDecodedState A eps s u i) (codeReg 5 k))

-- Each first-stage head uses exactly its token feature, fixed position
-- marker and the actual RMS multipliers at the two positions.

theorem physical_first_marker_formula (tok : ℕ→IndexFullToken n)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ)
    (A eps s : ℝ) (which : Bool) (i : ℕ) (k : Fin (indexCodeWidth n)) :
    let u := initialIndexState tok oc cat
    let rhoK := fun j=>rho eps s (u j)
    let t := if which then (naturalIndexLayout n).second else (naturalIndexLayout n).first
    let v := fun j=>if which then secondRoleFeature (lexicalFeatureView (tok j)) k
      else firstRoleFeature (lexicalFeatureView (tok j)) k
    decodedIndexHead (firstIndexHead n kOut which A) eps s u i k=
      attend (Hardy.mask i) (fun j=>rhoK i*rhoK j*(if j=t then A else 0))
        (fun j=>rhoK j*v j) := by
  dsimp only
  unfold decodedIndexHead headVector
  rw [modern_head_coordinate_A04]
  congr 1
  · funext j
    rw [first_index_score_exact,initial_index_register]
    cases which <;> simp [indexInputRegister,scalarReg] <;> split <;> simp
  · funext j
    dsimp only
    rw [first_index_value_exact,initial_index_register]
    cases which <;> simp [indexInputRegister,codeReg]

theorem actual_work_pair_bound (B : IndexBits n) (u v : Fin n) (b : Bool)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ)
    (A eps s delta N : ℝ)
    (heps : 0<eps) (hA : 0≤A) (hd : 0<delta) (hN : 0<N)
    (hoc : ∀ i k,|oc i k|≤1) (hcat : ∀ i j,|cat i j|≤1)
    (hE : s^2/eps≤1/4) (hcard : ((naturalIndexLayout n).mask.card:ℝ)≤N)
    (hscale : Real.log (N/delta)≤A/2) :
    ∀ k,|physicalWorkPair A eps s (naturalIndexState B u v b oc cat)
      (indexFinalReadPos n) k-addressSign (jointIndexCode n u v k)|≤
        2*delta+s^2/eps := by
  let x := naturalIndexState B u v b oc cat
  let i := indexFinalReadPos n
  let J := (naturalIndexLayout n).mask
  have hx := natural_index_state_cube B u v b oc cat hoc hcat
  have hz := natural_index_zero_slots B u v b oc cat
  have hρ (j : ℕ) : 0≤rho eps s (x j) ∧ rho eps s (x j)≤1 ∧
      1-rho eps s (x j)≤s^2/eps := by
    have H := index_rho_unit_error eps s heps (x j) (hx j)
    exact ⟨H.1.le,H.2⟩
  have hcard' (t : ℕ) : ((J.erase t).card:ℝ)≤N :=
    (show ((J.erase t).card:ℝ)≤J.card by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)).trans hcard
  intro k
  cases k with
  | inl k =>
    change |readReg (firstDecodedState A eps s x i) (codeReg 4 k)-
      addressSign (indexCode n u k)|≤_
    have hw := first_decoded_work false A eps s x i k (hz.1 i k).1
    simp only [Bool.false_eq_true,if_false] at hw
    rw [hw]
    change |decodedIndexHead (firstIndexHead n kOut false A) eps s
      (initialIndexState (indexFullStream B u v b) oc cat) i k-
      addressSign (indexCode n u k)|≤_
    rw [physical_first_marker_formula]
    dsimp only
    change |attend J _ _-addressSign (indexCode n u k)|≤_
    exact index_actual_marker_read_bound J (naturalIndexLayout n).first
      (naturalIndexLayout n).first_mem
      (fun j=>firstRoleFeature (lexicalFeatureView (indexFullStream B u v b j)) k)
      (fun j=>rho eps s (x j)) (rho eps s (x i)) A (s^2/eps) delta N
      (indexCode n u k) (hρ i) (fun j _=>hρ j)
      (fun j _=>first_role_feature_bounded _ k)
      (by dsimp only; rw [(natural_index_role_tokens B u v b).1]; rfl)
      hE hA hd hN (hcard' _) hscale
  | inr k =>
    change |readReg (firstDecodedState A eps s x i) (codeReg 5 k)-
      addressSign (indexCode n v k)|≤_
    have hw := first_decoded_work true A eps s x i k (hz.1 i k).2
    simp only [if_true] at hw
    rw [hw]
    change |decodedIndexHead (firstIndexHead n kOut true A) eps s
      (initialIndexState (indexFullStream B u v b) oc cat) i k-
      addressSign (indexCode n v k)|≤_
    rw [physical_first_marker_formula]
    dsimp only
    change |attend J _ _-addressSign (indexCode n v k)|≤_
    exact index_actual_marker_read_bound J (naturalIndexLayout n).second
      (naturalIndexLayout n).second_mem
      (fun j=>secondRoleFeature (lexicalFeatureView (indexFullStream B u v b j)) k)
      (fun j=>rho eps s (x j)) (rho eps s (x i)) A (s^2/eps) delta N
      (indexCode n v k) (hρ i) (fun j _=>hρ j)
      (fun j _=>second_role_feature_bounded _ k)
      (by dsimp only; rw [(natural_index_role_tokens B u v b).2]; rfl)
      hE hA hd hN (hcard' _) hscale

-- Actual keys at the second block are unchanged positional slots.

theorem physical_second_key (tok : ℕ→IndexFullToken n)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) (A eps s : ℝ)
    (j : ℕ) (k : JointCoordinates n) :
    kRead (firstDecodedState A eps s (initialIndexState tok oc cat) j) (.inl k)=
      match layoutAddress (naturalIndexLayout n) j with
      | some a=>addressSign (jointIndexCode n a.1 a.2 k)
      | none=>0 := by
  cases k with
  | inl k =>
    change readReg (firstDecodedState A eps s (initialIndexState tok oc cat) j)
      (codeReg 2 k)=_
    rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [codeReg])
      (fun _=>by simp [codeReg]),initial_index_register]
    cases hj : layoutAddress (naturalIndexLayout n) j <;>
      simp [indexInputRegister,codeReg,jointIndexCode,hj]
  | inr k =>
    change readReg (firstDecodedState A eps s (initialIndexState tok oc cat) j)
      (codeReg 3 k)=_
    rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [codeReg])
      (fun _=>by simp [codeReg]),initial_index_register]
    cases hj : layoutAddress (naturalIndexLayout n) j <;>
      simp [indexInputRegister,codeReg,jointIndexCode,hj]

theorem physical_second_penalty (tok : ℕ→IndexFullToken n)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) (A eps s : ℝ) (j : ℕ) :
    kRead (firstDecodedState A eps s (initialIndexState tok oc cat) j) (.inr ())=
      if (layoutAddress (naturalIndexLayout n) j).isNone then
        -((Fintype.card (JointCoordinates n):ℝ)+2) else 0 := by
  unfold kRead
  rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [scalarReg,codeReg])
    (fun _=>by simp [scalarReg,codeReg]),initial_index_register]
  cases h : layoutAddress (naturalIndexLayout n) j <;>
    simp [indexInputRegister,scalarReg,h,JointCoordinates,Fintype.card_sum,Nat.cast_add]
  <;> ring

theorem physical_second_score_formula (tok : ℕ→IndexFullToken n)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) (A lam eps s : ℝ)
    (i j : ℕ) :
    let x := initialIndexState tok oc cat
    let y := firstDecodedState A eps s x
    idealIndexScore (secondIndexHead n kOut lam) (y i) (y j)=
      jointReadScore (naturalIndexLayout n) (physicalWorkPair A eps s x i) lam j := by
  dsimp only
  rw [second_index_score_exact,Fintype.sum_sum_type]
  simp_rw [physical_second_key tok oc cat A eps s j,
    physical_second_penalty tok oc cat A eps s j]
  have hq (k : JointCoordinates n) :
      qRead (firstDecodedState A eps s (initialIndexState tok oc cat) i) (.inl k)=
        physicalWorkPair A eps s (initialIndexState tok oc cat) i k := by
    cases k <;> rfl
  simp_rw [hq]
  unfold jointReadScore
  cases h : layoutAddress (naturalIndexLayout n) j <;>
    simp [h,qRead,addressDot]

theorem physical_second_raw_formula (tok : ℕ→IndexFullToken n)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) (A lam eps s : ℝ) (i : ℕ) :
    let x := initialIndexState tok oc cat
    let y := firstDecodedState A eps s x
    decodedIndexHead (secondIndexHead n kOut lam) eps s y i (0 : Fin 1)=
      attend (Hardy.mask i)
        (fun j=>rho eps s (y i)*rho eps s (y j)*
          jointReadScore (naturalIndexLayout n) (physicalWorkPair A eps s x i) lam j)
        (fun j=>rho eps s (y j)*tableBitFeature (lexicalFeatureView (tok j))) := by
  dsimp only
  unfold decodedIndexHead headVector
  rw [modern_head_coordinate_A04]
  congr 1
  · funext j
    rw [physical_second_score_formula]
  · funext j
    change rho eps s _*affineValue (regSelector (scalarReg 7)) 0 _=_
    rw [index_reg_selector,first_decoded_nonwork _ _ _ _ _ _
      (fun _=>by simp [scalarReg,codeReg]) (fun _=>by simp [scalarReg,codeReg]),
      initial_index_register]
    simp [indexInputRegister,scalarReg]

-- Actual bit read at the actual final prediction position, with
-- all hypotheses only on explicit numerical tolerances.

theorem actual_physical_index_bit (B : IndexBits n) (u v : Fin n) (b : Bool)
    (oc : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ)
    (A lam eps s delta delta' N : ℝ)
    (heps : 0<eps) (hA : 0≤A) (hlam : 0≤lam)
    (hd : 0<delta) (hd' : 0<delta') (hN : 0<N)
    (hoc : ∀ i k,|oc i k|≤1) (hcat : ∀ i j,|cat i j|≤1)
    (hE : s^2/eps≤1/4)
    (hsmall : 2*(Fintype.card (JointCoordinates n):ℝ)*(2*delta+s^2/eps)≤1)
    (hsmall' : 4*(s^2/eps)*((Fintype.card (JointCoordinates n):ℝ)+2)≤1/2)
    (hcard : ((naturalIndexLayout n).mask.card:ℝ)≤N)
    (hscale : Real.log (N/delta)≤A/2) (hscale' : Real.log (N/delta')≤lam/2) :
    let x := naturalIndexState B u v b oc cat
    let y := firstDecodedState A eps s x
    let i := indexFinalReadPos n
    |readReg (secondDecodedState lam eps s y i) (scalarReg 9)-addressSign (B u v)|≤
      2*delta'+(2+(5/4)/indexSilu 1)*(s^2/eps) := by
  dsimp only
  let x := naturalIndexState B u v b oc cat
  let y := firstDecodedState A eps s x
  let i := indexFinalReadPos n
  let L := naturalIndexLayout n
  let J := L.mask
  let E := s^2/eps
  let t := L.table (u,v)
  let q := physicalWorkPair A eps s x i
  have hx := natural_index_state_cube B u v b oc cat hoc hcat
  have hz := natural_index_zero_slots B u v b oc cat
  have hy := index_first_cube A eps s heps x hx hz.1
  have hρ (j : ℕ) : 0≤rho eps s (y j) ∧ rho eps s (y j)≤1 ∧
      1-rho eps s (y j)≤E := by
    have H := index_rho_unit_error eps s heps (y j) (hy j)
    exact ⟨H.1.le,H.2⟩
  have hq := actual_work_pair_bound B u v b oc cat A eps s delta N
    heps hA hd hN hoc hcat hE hcard hscale
  have hqB : ∀ k,|q k|≤1 := by
    intro k
    cases k <;> exact hy i _
  have hgap := second_stage_score_gap L q u v (2*delta+E) lam
    hlam hq hsmall (by dsimp [E]; positivity)
  have hcard' : ((J.erase t).card:ℝ)≤N :=
    (show ((J.erase t).card:ℝ)≤J.card by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)).trans hcard
  have hraw : |decodedIndexHead (secondIndexHead n kOut lam) eps s y i (0 : Fin 1)-
      addressSign (B u v)|≤2*delta'+E := by
    change |decodedIndexHead (secondIndexHead n kOut lam) eps s
      (firstDecodedState A eps s (initialIndexState (indexFullStream B u v b) oc cat)) i (0 : Fin 1)-
      addressSign (B u v)|≤_
    rw [physical_second_raw_formula]
    change |attend J _ _-addressSign (B u v)|≤_
    exact index_actual_joint_read_bound J t (L.table_mem (u,v))
      (fun j=>tableBitFeature (lexicalFeatureView (indexFullStream B u v b j)))
      (fun j=>rho eps s (y j)) (jointReadScore L q lam) (rho eps s (y i)) lam E
      ((Fintype.card (JointCoordinates n):ℝ)+2) delta' N (B u v)
      (hρ i) (fun j _=>hρ j)
      (fun j _=>table_bit_feature_bounded _)
      (by dsimp only [t,L]; rw [natural_index_table_token]; rfl)
      hlam (by positivity) (fun j _=>index_layout_score_radius L q lam hlam hqB j)
      hgap hsmall' hd' hN hcard' hscale'
  have hz8 (j : ℕ) : readReg (y j) (scalarReg 8)=0 := by
    rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [scalarReg,codeReg])
      (fun _=>by simp [scalarReg,codeReg])]
    exact (hz.2 j).1
  have hz9 : readReg (y i) (scalarReg 9)=0 := by
    rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [scalarReg,codeReg])
      (fun _=>by simp [scalarReg,codeReg])]
    exact (hz.2 i).2
  have hmark : readReg (y i) (scalarReg 3)=1 := by
    rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [scalarReg,codeReg])
      (fun _=>by simp [scalarReg,codeReg]),natural_index_final_marker]
    simp [i]
  let z := secondAttState lam eps s y i
  have hzC := index_second_att_cube lam eps s heps y hy hz8 i
  have hzr : readReg z (scalarReg 8)=decodedIndexHead (secondIndexHead n kOut lam) eps s y i (0 : Fin 1) := by
    rw [show z=secondAttState lam eps s y i from rfl,second_att_register,hz8]
    simp
  have hzm : readReg z (scalarReg 3)=1 := by
    rw [show z=secondAttState lam eps s y i from rfl,second_att_register,hmark]
    simp [scalarReg]
  have hzg : readReg z (scalarReg 9)=0 := by
    rw [show z=secondAttState lam eps s y i from rfl,second_att_register,hz9]
    simp [scalarReg]
  have H := index_rho_unit_error eps s heps z hzC
  change |readReg (secondDecodedState lam eps s y i) (scalarReg 9)-addressSign (B u v)|≤_
  rw [second_ff_register]
  change |readReg z (scalarReg 9)+(if scalarReg 9=scalarReg 9 then _ else 0)-
    addressSign (B u v)|≤_
  rw [hzg,zero_add,if_pos rfl,hzm,mul_one]
  have G := index_gate_final_error (rho eps s z) E (readReg z (scalarReg 8))
    (2*delta'+E) (B u v) ⟨H.1.le,H.2⟩ (hzC _) (by rw [hzr]; exact hraw)
  exact G.trans_eq (by dsimp [E]; ring)

end

end LTIntRelease.LTInt.P05

