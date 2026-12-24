/- Formation and reuse of semantic structures.
In the paper: Section 8.4; Appendix G.5.
Related paper statements: Theorem 758, Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeVandermonde

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel AnchorSimulation

open scoped BigOperators

noncomputable section

abbrev TreePrefixDim (N extra : ℕ) := 2+3*N+extra

def treeSignSlot (N extra : ℕ) : Fin (TreePrefixDim N extra) := ⟨0,by unfold TreePrefixDim; omega⟩

def treeKeySlot (N extra : ℕ) : Fin (TreePrefixDim N extra) := ⟨1,by unfold TreePrefixDim; omega⟩

def treeBankSlot (N extra : ℕ) (b : Fin 3) (i : Fin N) : Fin (TreePrefixDim N extra) :=
  ⟨2+b.val*N+i.val,by
    have hb : b.val≤2:=by have h:=b.isLt; omega
    have hi:=i.isLt
    have H:=Nat.mul_le_mul_right N hb
    unfold TreePrefixDim
    omega⟩

theorem tree_bank_slot_inj (N extra : ℕ) (b b' : Fin 3) (i i' : Fin N)
    (h : treeBankSlot N extra b i=treeBankSlot N extra b' i') :
    b=b' ∧ i=i' := by
  have hv:=congrArg Fin.val h
  change 2+b.val*N+i.val=2+b'.val*N+i'.val at hv
  have hi:=i.isLt
  have hi':=i'.isLt
  have hN : 0<N:=by omega
  have he : b.val=b'.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have H:=Nat.mul_le_mul_right N (show b.val+1≤b'.val by omega)
      rw [Nat.add_mul,one_mul] at H
      omega
    · have H:=Nat.mul_le_mul_right N (show b'.val+1≤b.val by omega)
      rw [Nat.add_mul,one_mul] at H
      omega
  refine ⟨Fin.ext he,Fin.ext ?_⟩
  rw [he] at hv
  omega

theorem tree_bank_ne_sign (N extra : ℕ) (b : Fin 3) (i : Fin N) :
    treeBankSlot N extra b i≠treeSignSlot N extra := by
  intro h
  have H:=congrArg Fin.val h
  change 2+b.val*N+i.val=0 at H
  omega

theorem tree_bank_ne_key (N extra : ℕ) (b : Fin 3) (i : Fin N) :
    treeBankSlot N extra b i≠treeKeySlot N extra := by
  intro h
  have H:=congrArg Fin.val h
  change 2+b.val*N+i.val=1 at H
  omega

def treeSelector {d : ℕ} (c : Fin d) : Fin d→ℝ := fun j=>if j=c then 1 else 0

theorem tree_selector_read {d : ℕ} (c : Fin d) (x : V d) :
    evalMap (affine (fun _ : Fin 1=>treeSelector c) (fun _=>0)) x 0=x c := by
  rw [affine_eval]
  simp [treeSelector,ite_mul]

def treePrefixHead (N extra : ℕ) (h : Fin N) : Head (TreePrefixDim N extra) :=
  affineHead _ 1 1 (by decide)
    (fun _ _=>0) (fun _=>treeSelector (treeKeySlot N extra))
    (fun _=>(h.val:ℝ)) (fun _=>0)
    (fun _=>treeSelector (treeSignSlot N extra)) (fun _=>0)
    (fun j _=>if j=treeBankSlot N extra 1 h then 1 else 0)
    (posIdentity 1) (posIdentity 1) zeroBias

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem tree_prefix_head_score (N extra : ℕ) (h : Fin N)
    (x y : V (TreePrefixDim N extra)) (i j : ℕ) :
    score (treePrefixHead N extra h) i j x y=(h.val:ℝ)*y (treeKeySlot N extra) := by
  unfold score scoreScale qvec kvec treePrefixHead affineHead
  simp [index_pos_identity_eval,zeroBias,affine_eval,Fin.sum_univ_one,treeSelector,ite_mul]

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_prefix_head_raw (N extra : ℕ) (h : Fin N)
    (x : State (TreePrefixDim N extra)) (i : ℕ)
    (hk : ∀ j≤ i,x j (treeKeySlot N extra)=Real.log (learnedXi j)) :
    rawHead (treePrefixHead N extra h) x i (0 : Fin 1)=
      learnedPrefixAggregate h.val i (fun j=>x j (treeSignSlot N extra)) := by
  unfold rawHead headVector learnedPrefixAggregate headCoord
    LTIntRelease.Literature.CausalPrediction.Resources.scalarMean
  simp only [tree_prefix_head_score]
  have hval (j : ℕ) :
      evalMap (treePrefixHead N extra h).value (x j) (0 : Fin 1)=x j (treeSignSlot N extra) :=
    tree_selector_read _ _
  simp_rw [hval]
  have hscore : ∀ j∈Hardy.mask i,
      (h.val:ℝ)*x j (treeKeySlot N extra)=(h.val:ℝ)*Real.log (learnedXi j) :=
    fun j hj=>by rw [hk j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj)]
  unfold LTIntRelease.Propagation.mean
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> dsimp only <;> rw [hscore j hj]

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_prefix_head_write (N extra : ℕ) (h : Fin N)
    (x : State (TreePrefixDim N extra)) (i : ℕ) (c : Fin (TreePrefixDim N extra)) :
    headEval (treePrefixHead N extra h) x i c=
      if c=treeBankSlot N extra 1 h then rawHead (treePrefixHead N extra h) x i (0 : Fin 1) else 0 := by
  unfold headEval treePrefixHead affineHead
  simp [affine_eval,Fin.sum_univ_one,ite_mul]

abbrev TreeGateUnit (N : ℕ) := Fin N×Fin N×Bool

def treeGateAffine (N extra : ℕ) :
    LocalMap (Fin (TreePrefixDim N extra)) (TreeGateUnit N) :=
  affine (fun u j=>bitSign u.2.2*treeSelector (treeBankSlot N extra 1 u.1) j+
    treeSelector (treeBankSlot N extra 0 u.2.1) j) (fun _=>-1)

def treeGateHidden (N extra : ℕ) :
    LocalMap (Fin (TreePrefixDim N extra)) (TreeGateUnit N) :=
  fun u=>reluMap (treeGateAffine N extra u)

theorem tree_gate_hidden_eval (N extra : ℕ) (x : V (TreePrefixDim N extra))
    (u : TreeGateUnit N) :
    evalMap (treeGateHidden N extra) x u=max 0
      (bitSign u.2.2*x (treeBankSlot N extra 1 u.1)+
        x (treeBankSlot N extra 0 u.2.1)-1) := by
  unfold treeGateHidden evalMap reluMap
  change max 0 (evalMap (treeGateAffine N extra) x u)=_
  rw [treeGateAffine,affine_eval]
  congr 1
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  simp [treeSelector,ite_mul]
  ring

def treePrefixDown (N extra : ℕ) :
    LocalMap (TreeGateUnit N) (Fin (TreePrefixDim N extra)) :=
  affine (fun c u=>∑ j:Fin N,if c=treeBankSlot N extra 2 j then
    (learnedVandermonde N)⁻¹ j u.1*learnedPrefixDen u.1.val u.2.1.val*
      bitSign u.2.2 else 0) (fun _=>0)

def treePrefixFF (N extra : ℕ) :
    LocalMap (Fin (TreePrefixDim N extra)) (Fin (TreePrefixDim N extra)) :=
  compose (treePrefixDown N extra) (treeGateHidden N extra)

theorem tree_prefix_ff_outside (N extra : ℕ) (x : V (TreePrefixDim N extra))
    (c : Fin (TreePrefixDim N extra)) (hc : ∀ j,c≠treeBankSlot N extra 2 j) :
    evalMap (treePrefixFF N extra) x c=0 := by
  change evalMap (treePrefixDown N extra) (evalMap (treeGateHidden N extra) x) c=0
  rw [treePrefixDown,affine_eval]
  simp [hc]

theorem tree_prefix_ff_write (N extra : ℕ) (x : V (TreePrefixDim N extra)) (j : Fin N) :
    evalMap (treePrefixFF N extra) x (treeBankSlot N extra 2 j)=
      ((learnedVandermonde N)⁻¹ *ᵥ
        (fun h=>∑ k:Fin N,learnedPrefixDen h.val k.val*
          learnedReluGate (x (treeBankSlot N extra 1 h))
            (x (treeBankSlot N extra 0 k)))) j := by
  change evalMap (treePrefixDown N extra) (evalMap (treeGateHidden N extra) x)
    (treeBankSlot N extra 2 j)=_
  rw [treePrefixDown,affine_eval]
  simp only [zero_add]
  have hinj (a : Fin N) : treeBankSlot N extra 2 j=treeBankSlot N extra 2 a↔j=a :=
    ⟨fun h=>(tree_bank_slot_inj N extra 2 2 j a h).2,congrArg (treeBankSlot N extra 2)⟩
  simp only [hinj,Finset.sum_ite_eq,mem_univ,ite_true,tree_gate_hidden_eval]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,bitSign,if_true,if_false,
    Bool.false_eq_true,one_mul,neg_one_mul]
  unfold Matrix.mulVec dotProduct learnedReluGate
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def treePrefixBlock (N extra : ℕ) : Block (TreePrefixDim N extra) where
  count := N
  heads := treePrefixHead N extra
  attNorm := identity
  attBias := fun _=>0
  afterAtt := identity
  ffNorm := identity
  ff := treePrefixFF N extra
  afterFF := identity

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_prefix_block_residual (N extra : ℕ) (x : State (TreePrefixDim N extra))
    (i : ℕ) (c : Fin (TreePrefixDim N extra)) :
    attResidual (treePrefixBlock N extra) x i c=x i c+
      ∑ h:Fin N,if c=treeBankSlot N extra 1 h
      then rawHead (treePrefixHead N extra h) x i (0 : Fin 1) else 0 := by
  unfold attResidual headSum normalized treePrefixBlock
  change x i c+(∑ h:Fin N,headEval (treePrefixHead N extra h) x i c)+0=_
  simp_rw [tree_prefix_head_write]
  ring

theorem tree_prefix_block_eval (N extra : ℕ) (x : State (TreePrefixDim N extra))
    (i : ℕ) (c : Fin (TreePrefixDim N extra)) :
    blockEval (treePrefixBlock N extra) x i c=
      let y:=attResidual (treePrefixBlock N extra) x i
      y c+evalMap (treePrefixFF N extra) y c := rfl

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem tree_prefix_actual_recovery (N extra i : ℕ) (hi : i<N)
    (x : State (TreePrefixDim N extra))
    (hk : ∀ j≤ i,x j (treeKeySlot N extra)=Real.log (learnedXi j))
    (hs : ∀ j≤ i,|x j (treeSignSlot N extra)|≤1)
    (hpos : ∀ j:Fin N,x i (treeBankSlot N extra 0 j)=if j.val=i then 1 else 0)
    (ha : ∀ j:Fin N,x i (treeBankSlot N extra 1 j)=0)
    (hp : ∀ j:Fin N,x i (treeBankSlot N extra 2 j)=0) :
    ∀ j:Fin N,blockEval (treePrefixBlock N extra) x i (treeBankSlot N extra 2 j)=
      learnedMaskedSigns N i (fun k=>x k (treeSignSlot N extra)) j := by
  let y := attResidual (treePrefixBlock N extra) x i
  have hA (h : Fin N) : y (treeBankSlot N extra 1 h)=
      learnedPrefixAggregate h.val i (fun k=>x k (treeSignSlot N extra)) := by
    unfold y
    rw [tree_prefix_block_residual,ha,zero_add]
    have he (a : Fin N) : treeBankSlot N extra 1 h=treeBankSlot N extra 1 a↔h=a :=
      ⟨fun h=>(tree_bank_slot_inj N extra 1 1 _ _ h).2,congrArg (treeBankSlot N extra 1)⟩
    simp_rw [he]
    rw [Finset.sum_ite_eq,if_pos (mem_univ h),tree_prefix_head_raw N extra h x i hk]
  have hP (j : Fin N) : y (treeBankSlot N extra 0 j)=if j.val=i then 1 else 0 := by
    unfold y
    rw [tree_prefix_block_residual,hpos]
    have hne (h : Fin N) : treeBankSlot N extra 0 j≠treeBankSlot N extra 1 h :=
      fun H=>by have hh:=(tree_bank_slot_inj N extra 0 1 _ _ H).1; norm_num at hh
    simp [hne]
  have hZ (j : Fin N) : y (treeBankSlot N extra 2 j)=0 := by
    unfold y
    rw [tree_prefix_block_residual,hp]
    have hne (h : Fin N) : treeBankSlot N extra 2 j≠treeBankSlot N extra 1 h :=
      fun H => (by decide : (2 : Fin 3) ≠ 1) (tree_bank_slot_inj N extra 2 1 _ _ H).1
    simp [hne]
  intro j
  rw [tree_prefix_block_eval]
  change y (treeBankSlot N extra 2 j)+evalMap (treePrefixFF N extra) y
    (treeBankSlot N extra 2 j)=_
  rw [hZ,zero_add,tree_prefix_ff_write]
  simp_rw [hA,hP]
  exact congrFun (learned_prefix_relu_inverse N i hi
    (fun k=>x k (treeSignSlot N extra)) hs) j

end

end LTIntRelease.LTInt.P05

