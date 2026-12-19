/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexDerivation

import LTIntRelease.Chapter06.Core.LegacyPolynomialPerturbation

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder AnchorSimulation HeadKernel

open scoped BigOperators

noncomputable section

abbrev IndexRegisters (n kOut : ℕ) :=
  (Fin 6×Fin (indexCodeWidth n))⊕(Fin kOut⊕Fin 10)

def indexRegisterWidth (n kOut : ℕ) :=
  Fintype.card (IndexRegisters n kOut)

def indexRegEquiv (n kOut : ℕ) :
    IndexRegisters n kOut≃Fin (indexRegisterWidth n kOut) :=
  Fintype.equivFin _

theorem index_register_width (n kOut : ℕ) :
    indexRegisterWidth n kOut=6*indexCodeWidth n+kOut+10 := by
  simp [indexRegisterWidth,IndexRegisters,Fintype.card_sum,Fintype.card_prod,Nat.add_assoc]

abbrev RegVec (n kOut : ℕ) := V (indexRegisterWidth n kOut)

def codeReg {n kOut : ℕ} (bank : Fin 6) (i : Fin (indexCodeWidth n)) :
    IndexRegisters n kOut := .inl (bank,i)

def scalarReg {n kOut : ℕ} (i : Fin 10) : IndexRegisters n kOut := .inr (.inr i)

def outputCodeReg {n kOut : ℕ} (i : Fin kOut) : IndexRegisters n kOut := .inr (.inl i)

def readReg {n kOut : ℕ} (x : RegVec n kOut) (r : IndexRegisters n kOut) :=
  x (indexRegEquiv n kOut r)

def regSelector {n kOut : ℕ} (r : IndexRegisters n kOut) :
    Fin (indexRegisterWidth n kOut)→ℝ :=
  fun j=>if j=indexRegEquiv n kOut r then 1 else 0

theorem index_reg_selector {n kOut : ℕ} (r : IndexRegisters n kOut)
    (x : RegVec n kOut) :
    affineValue (regSelector r) 0 x=readReg x r := by
  unfold affineValue regSelector readReg
  simp [ite_mul]

theorem index_reg_scaled_selector {n kOut : ℕ} (r : IndexRegisters n kOut)
    (x : RegVec n kOut) (a : ℝ) :
    affineValue (fun j=>a*regSelector r j) 0 x=a*readReg x r := by
  rw [← index_reg_selector r x]
  simp only [affineValue,zero_add,Finset.mul_sum,mul_assoc]

-- Scalar indices: 0/1 role-position markers, 2 non-table marker,
-- 3 final-read marker, 4/5/6 output categories, 7 token bit,
-- 8 raw read bit, 9 gated bit. Positions and categories are fixed.

def indexInputRegister {n kOut : ℕ} (tok : IndexFullToken n) (i : ℕ)
    (outCode : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ) :
    IndexRegisters n kOut→ℝ
  | .inl (bank,k) =>
    if bank=0 then firstRoleFeature (lexicalFeatureView tok) k
    else if bank=1 then secondRoleFeature (lexicalFeatureView tok) k
    else if bank=2 then
      match layoutAddress (naturalIndexLayout n) i with
      | some a=>addressSign (indexCode n a.1 k)
      | none=>0
    else if bank=3 then
      match layoutAddress (naturalIndexLayout n) i with
      | some a=>addressSign (indexCode n a.2 k)
      | none=>0
    else 0
  | .inr (.inl k)=>outCode i k
  | .inr (.inr j)=>
    if j=0 then (if i=(naturalIndexLayout n).first then 1 else 0)
    else if j=1 then (if i=(naturalIndexLayout n).second then 1 else 0)
    else if j=2 then (if (layoutAddress (naturalIndexLayout n) i).isNone then 1 else 0)
    else if j=3 then (if i=indexFinalReadPos n then 1 else 0)
    else if j=4 then cat i 0
    else if j=5 then cat i 1
    else if j=6 then cat i 2
    else if j=7 then tableBitFeature (lexicalFeatureView tok)
    else 0

def initialIndexState {n kOut : ℕ}
    (tok : ℕ→IndexFullToken n) (outCode : ℕ→Fin kOut→ℝ)
    (cat : ℕ→Fin 3→ℝ) : State (indexRegisterWidth n kOut) :=
  fun i j=>indexInputRegister (tok i) i outCode cat ((indexRegEquiv n kOut).symm j)

theorem initial_index_register {n kOut : ℕ} (tok : ℕ→IndexFullToken n)
    (outCode : ℕ→Fin kOut→ℝ) (cat : ℕ→Fin 3→ℝ)
    (i : ℕ) (r : IndexRegisters n kOut) :
    readReg (initialIndexState tok outCode cat i) r=
      indexInputRegister (tok i) i outCode cat r := by
  simp [initialIndexState,readReg]

def firstIndexHead (n kOut : ℕ) (which : Bool) (A : ℝ) :
    IndexAffineHead (indexRegisterWidth n kOut) where
  qdim := 1
  qpos := by decide
  vdim := indexCodeWidth n
  Q := fun _ _=>0
  bQ := fun _=>A
  K := fun _=>regSelector (scalarReg (if which then 1 else 0))
  bK := fun _=>0
  W := fun k=>regSelector (codeReg (if which then 1 else 0) k)
  bV := fun _=>0
  O := fun j k=>if j=indexRegEquiv n kOut (codeReg (if which then 5 else 4) k)
    then 1 else 0

theorem first_index_score_exact {n kOut : ℕ} (which : Bool) (A : ℝ)
    (x y : RegVec n kOut) :
    idealIndexScore (firstIndexHead n kOut which A) x y=
      A*readReg y (scalarReg (if which then 1 else 0)) := by
  unfold idealIndexScore firstIndexHead
  simp only [Nat.cast_one,Real.sqrt_one,div_one,one_mul,Fin.sum_univ_one]
  rw [index_reg_selector]
  simp [affineValue]

theorem first_index_value_exact {n kOut : ℕ} (which : Bool) (A : ℝ)
    (x : RegVec n kOut) (k : Fin (indexCodeWidth n)) :
    affineValue ((firstIndexHead n kOut which A).W k)
      ((firstIndexHead n kOut which A).bV k) x=
      readReg x (codeReg (if which then 1 else 0) k) :=
  index_reg_selector _ x

-- Second head Q dimension = 2k+1, last coordinate carries the penalty.

abbrev IndexQCoordinates (n : ℕ) := JointCoordinates n⊕Unit

def indexQWidth (n : ℕ) := Fintype.card (IndexQCoordinates n)

def indexQEquiv (n : ℕ) : IndexQCoordinates n≃Fin (indexQWidth n) :=
  Fintype.equivFin _

theorem index_q_width (n : ℕ) :
    indexQWidth n=2*indexCodeWidth n+1 := by
  simp [indexQWidth,IndexQCoordinates,JointCoordinates,Fintype.card_sum]
  omega

def qRead {n kOut : ℕ} (x : RegVec n kOut) : IndexQCoordinates n→ℝ
  | .inl (.inl i)=>readReg x (codeReg 4 i)
  | .inl (.inr i)=>readReg x (codeReg 5 i)
  | .inr _=>1

def kRead {n kOut : ℕ} (x : RegVec n kOut) : IndexQCoordinates n→ℝ
  | .inl (.inl i)=>readReg x (codeReg 2 i)
  | .inl (.inr i)=>readReg x (codeReg 3 i)
  | .inr _=>(-((2*indexCodeWidth n:ℕ):ℝ)-2)*readReg x (scalarReg 2)

def secondIndexHead (n kOut : ℕ) (lam : ℝ) :
    IndexAffineHead (indexRegisterWidth n kOut) where
  qdim := indexQWidth n
  qpos := by rw [index_q_width]; omega
  vdim := 1
  Q := fun j k=>match (indexQEquiv n).symm j with
    | .inl (.inl i)=>lam*Real.sqrt (indexQWidth n:ℝ)*regSelector (codeReg 4 i) k
    | .inl (.inr i)=>lam*Real.sqrt (indexQWidth n:ℝ)*regSelector (codeReg 5 i) k
    | .inr _=>0
  bQ := fun j=>match (indexQEquiv n).symm j with
    | .inr _=>lam*Real.sqrt (indexQWidth n:ℝ)
    | _=>0
  K := fun j k=>match (indexQEquiv n).symm j with
    | .inl (.inl i)=>regSelector (codeReg 2 i) k
    | .inl (.inr i)=>regSelector (codeReg 3 i) k
    | .inr _=>(-((2*indexCodeWidth n:ℕ):ℝ)-2)*regSelector (scalarReg 2) k
  bK := fun _=>0
  W := fun _=>regSelector (scalarReg 7)
  bV := fun _=>0
  O := fun j _=>if j=indexRegEquiv n kOut (scalarReg 8) then 1 else 0

theorem second_index_q_exact {n kOut : ℕ} (lam : ℝ) (x : RegVec n kOut)
    (j : Fin (indexQWidth n)) :
    affineValue ((secondIndexHead n kOut lam).Q j)
      ((secondIndexHead n kOut lam).bQ j) x=
      lam*Real.sqrt (indexQWidth n:ℝ)*qRead x ((indexQEquiv n).symm j) := by
  unfold secondIndexHead
  cases h : (indexQEquiv n).symm j with
  | inl k=>cases k <;> simp [h,qRead,index_reg_scaled_selector]
  | inr k=>simp [h,qRead,affineValue]

theorem second_index_k_exact {n kOut : ℕ} (lam : ℝ) (x : RegVec n kOut)
    (j : Fin (indexQWidth n)) :
    affineValue ((secondIndexHead n kOut lam).K j)
      ((secondIndexHead n kOut lam).bK j) x=
      kRead x ((indexQEquiv n).symm j) := by
  unfold secondIndexHead
  cases h : (indexQEquiv n).symm j with
  | inl k=>cases k <;> simp [h,kRead,index_reg_selector]
  | inr k=>simp [h,kRead,index_reg_scaled_selector]

theorem second_index_score_exact {n kOut : ℕ} (lam : ℝ)
    (x y : RegVec n kOut) :
    idealIndexScore (secondIndexHead n kOut lam) x y=
      lam*∑ j:IndexQCoordinates n,qRead x j*kRead y j := by
  unfold idealIndexScore
  change (1/Real.sqrt (indexQWidth n:ℝ))*
    (∑ j:Fin (indexQWidth n),affineValue ((secondIndexHead n kOut lam).Q j)
      ((secondIndexHead n kOut lam).bQ j) x*
      affineValue ((secondIndexHead n kOut lam).K j)
        ((secondIndexHead n kOut lam).bK j) y)=_
  simp_rw [second_index_q_exact,second_index_k_exact,mul_assoc]
  rw [← Finset.mul_sum]
  have h : (0:ℝ)< indexQWidth n := by
    rw [index_q_width]
    positivity
  have he : (∑ j:Fin (indexQWidth n),
    qRead x ((indexQEquiv n).symm j)*kRead y ((indexQEquiv n).symm j))=
      ∑ j:IndexQCoordinates n,qRead x j*kRead y j :=
    Fintype.sum_equiv (indexQEquiv n).symm _ _ (fun _=>rfl)
  rw [← Finset.mul_sum,he]
  field_simp [(Real.sqrt_pos.2 h).ne']
  <;> ring

def zeroIndexFF (d : ℕ) : IndexGatedFF d where
  width := 1
  G := fun _ _=>0
  U := fun _ _=>0
  bG := fun _=>0
  bU := fun _=>0
  O := fun _ _=>0

def finalIndexFF (n kOut : ℕ) : IndexGatedFF (indexRegisterWidth n kOut) where
  width := 1
  G := fun _=>regSelector (scalarReg 3)
  U := fun _=>regSelector (scalarReg 8)
  bG := fun _=>0
  bU := fun _=>0
  O := fun j _=>if j=indexRegEquiv n kOut (scalarReg 9)
    then (indexSilu 1)⁻¹ else 0

def indexFirstBlock (n kOut : ℕ) (A eps s : ℝ) (he : 0<eps) :
    Block (indexRegisterWidth n kOut+1) :=
  physicalIndexBlock (count:=2)
    (fun j=>firstIndexHead n kOut (decide (j.val=1)) A)
    (zeroIndexFF (indexRegisterWidth n kOut)) eps s he

def indexSecondBlock (n kOut : ℕ) (lam eps s : ℝ) (he : 0<eps) :
    Block (indexRegisterWidth n kOut+1) :=
  physicalIndexBlock (count:=1) (fun _=>secondIndexHead n kOut lam)
    (finalIndexFF n kOut) eps s he

def actualIndexTwoBlocks (n kOut : ℕ) (A lam eps s : ℝ) (he : 0<eps)
    (u : State (indexRegisterWidth n kOut)) :=
  blockEval (indexSecondBlock n kOut lam eps s he)
    (blockEval (indexFirstBlock n kOut A eps s he) (fun i=>pack s (u i)))

theorem actual_index_two_blocks_decoded (n kOut : ℕ) (A lam eps s : ℝ)
    (he : 0<eps) (hs : 0<s) (u : State (indexRegisterWidth n kOut)) (i : ℕ) :
    actualIndexTwoBlocks n kOut A lam eps s he u i=
      pack s (decodedIndexBlock (count:=1) (fun _=>secondIndexHead n kOut lam)
        (finalIndexFF n kOut) eps s
        (decodedIndexBlock (count:=2) (fun j=>firstIndexHead n kOut (decide (j.val=1)) A)
          (zeroIndexFF (indexRegisterWidth n kOut)) eps s u) i) := by
  unfold actualIndexTwoBlocks indexFirstBlock indexSecondBlock
  have H : blockEval (physicalIndexBlock (count:=2)
      (fun j=>firstIndexHead n kOut (decide (j.val=1)) A)
      (zeroIndexFF (indexRegisterWidth n kOut)) eps s he)
      (fun i=>pack s (u i))=
      fun i=>pack s (decodedIndexBlock (count:=2)
        (fun j=>firstIndexHead n kOut (decide (j.val=1)) A)
        (zeroIndexFF (indexRegisterWidth n kOut)) eps s u i) := by
    funext j
    exact lifted_index_block_exact _ _ eps s he hs u j
  rw [H]
  exact lifted_index_block_exact _ _ eps s he hs _ i

end

end LTIntRelease.LTInt.P05

