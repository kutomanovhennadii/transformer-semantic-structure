/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePhysicalWriteCuts

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps AnchorSimulation

open scoped BigOperators

noncomputable section

-- The denotation after substitution of written slots. This traverses
-- exactly the original expression tree, not a different predictor.

def treeSlotEval {d : ℕ} (x : V d) (c : TreeCut d) :
    TreeArithmetic (Fin d)→(List Bool→Fin d)→ℝ
  | .input i,s=>(c (s [])).getD (x i)
  | .const a,s=>(c (s [])).getD a
  | .add a b,s=>(c (s [])).getD (treeSlotEval x c a (fun p=>s (false::p))+
      treeSlotEval x c b (fun p=>s (true::p)))
  | .mul a b,s=>(c (s [])).getD (treeSlotEval x c a (fun p=>s (false::p))*
      treeSlotEval x c b (fun p=>s (true::p)))
  | .inv a l _,s=>(c (s [])).getD (1/max l (treeSlotEval x c a (fun p=>s (false::p))))
  | .log a l _,s=>(c (s [])).getD (Real.log (max l (treeSlotEval x c a (fun p=>s (false::p)))))
  | .clip a lo hi _,s=>(c (s [])).getD (treeClip lo hi (treeSlotEval x c a (fun p=>s (false::p))))

theorem tree_slot_eval_input_congr {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (c : TreeCut d) (x y : V d)
    (h : ∀ i∈e.inputs,x i=y i) : treeSlotEval x c e s=treeSlotEval y c e s := by
  induction e generalizing s <;> simp_all [treeSlotEval,TreeArithmetic.inputs]

theorem tree_run_cut_single_dst {d : ℕ} (a : TreeStage d) (x : V d) (c : TreeCut d)
    (hz : x a.dst=0) :
    treeRunCut [a] x c a.dst=(c a.dst).getD (a.op.eval x) := by
  change treeApplyCut (treeWriteCut c a.dst) (a.eval x) a.dst=_
  rw [tree_write_cut_inside]
  simp [TreeStage.eval,hz]

theorem tree_cut_fresh_after_disjoint {d : ℕ} (a b : TreeArithmetic (Fin d))
    (sa sb : List Bool→Fin d) (x : V d) (c : TreeCut d)
    (h : TreeFresh b sb x) (hd : Disjoint (a.writes sa) (b.writes sb)) :
    TreeFresh b sb (treeRunCut (treeCompileArithmetic a sa) x c) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi
  rw [tree_cut_compiler_preserves a sa x c i (fun hj=>Finset.disjoint_left.mp hd hj hi)]
  exact h.2.2 i hi

theorem tree_cut_binary_values {d : ℕ} (a b : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d) (c : TreeCut d)
    (ha : TreeFresh a (fun p=>s (false::p)) x)
    (hb : TreeFresh b (fun p=>s (true::p)) x)
    (hd : Disjoint (a.writes (fun p=>s (false::p))) (b.writes (fun p=>s (true::p))))
    (hr : Disjoint (a.writes (fun p=>s (false::p))) b.inputs)
    (hroot₁ : s []∉a.writes (fun p=>s (false::p)))
    (hroot₂ : s []∉b.writes (fun p=>s (true::p))) (hz : x (s [])=0)
    (A : treeRunCut (treeCompileArithmetic a (fun p=>s (false::p))) x c (s [false])=
      treeSlotEval x c a (fun p=>s (false::p)))
    (B : ∀ y,TreeFresh b (fun p=>s (true::p)) y →
      treeRunCut (treeCompileArithmetic b (fun p=>s (true::p))) y c (s [true])=
        treeSlotEval y c b (fun p=>s (true::p))) :
    let y:=treeRunCut (treeCompileArithmetic a (fun p=>s (false::p))) x c
    let z:=treeRunCut (treeCompileArithmetic b (fun p=>s (true::p))) y c
    z (s [false])=treeSlotEval x c a (fun p=>s (false::p)) ∧
    z (s [true])=treeSlotEval x c b (fun p=>s (true::p)) ∧ z (s [])=0 := by
  dsimp
  let sa:=fun p=>s (false::p)
  let sb:=fun p=>s (true::p)
  let y:=treeRunCut (treeCompileArithmetic a sa) x c
  let z:=treeRunCut (treeCompileArithmetic b sb) y c
  have hma : s [false]∈a.writes sa := Finset.mem_image.mpr ⟨[],tree_arith_root_mem a,rfl⟩
  have hno : s [false]∉b.writes sb := fun hh=>Finset.disjoint_left.mp hd hma hh
  refine ⟨?_,?_,?_⟩
  · change treeRunCut (treeCompileArithmetic b sb) y c (s [false])=_
    rw [tree_cut_compiler_preserves b sb y c _ hno]
    exact A
  · change treeRunCut (treeCompileArithmetic b sb) y c (sb [])=_
    rw [B y (tree_cut_fresh_after_disjoint a b sa sb x c hb hd)]
    apply tree_slot_eval_input_congr
    intro i hi
    exact tree_cut_compiler_preserves a sa x c i (fun hj=>Finset.disjoint_left.mp hr hj hi)
  · change z (s [])=0
    unfold z
    rw [tree_cut_compiler_preserves b sb y c _ hroot₂]
    unfold y
    rw [tree_cut_compiler_preserves a sa x c _ hroot₁,hz]

theorem tree_compile_arithmetic_cut_exact {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d) (c : TreeCut d) (h : TreeFresh e s x) :
    treeRunCut (treeCompileArithmetic e s) x c (s [])=treeSlotEval x c e s := by
  induction e generalizing s x with
  | input i=>
    have hz:=h.2.2 (s []) (by simp [TreeArithmetic.writes,TreeArithmetic.paths])
    rw [treeCompileArithmetic,tree_run_cut_single_dst _ _ _ hz]
    simp [treeSlotEval,TreePrimitive.eval,tree_selector_affine]
  | const a=>
    have hz:=h.2.2 (s []) (by simp [TreeArithmetic.writes,TreeArithmetic.paths])
    rw [treeCompileArithmetic,tree_run_cut_single_dst _ _ _ hz]
    simp [treeSlotEval,TreePrimitive.eval,affineValue]
  | add a b iha ihb=>
    obtain ⟨ha,hb,hd,hr,h₁,h₂,hz⟩:=tree_fresh_binary a b s x h.1 h.2.1 h.2.2
    have H:=tree_cut_binary_values a b s x c ha hb hd hr h₁ h₂ hz
      (iha _ _ ha) (ihb _)
    simp only [treeCompileArithmetic,tree_run_cut_append]
    rw [tree_run_cut_single_dst _ _ _ H.2.2]
    simp [TreePrimitive.eval,treeSlotEval,affineValue,add_mul,Finset.sum_add_distrib,treeSelector,H.1,H.2.1]
  | mul a b iha ihb=>
    obtain ⟨ha,hb,hd,hr,h₁,h₂,hz⟩:=tree_fresh_binary a b s x h.1 h.2.1 h.2.2
    have H:=tree_cut_binary_values a b s x c ha hb hd hr h₁ h₂ hz
      (iha _ _ ha) (ihb _)
    simp only [treeCompileArithmetic,tree_run_cut_append]
    rw [tree_run_cut_single_dst _ _ _ H.2.2]
    simp [TreePrimitive.eval,treeSlotEval,H.1,H.2.1]
  | inv a l hl ih=>
    obtain ⟨ha,hno,hz⟩:=tree_fresh_unary a s x h.1 h.2.1 h.2.2
    have H:=ih _ _ ha
    have H0:=tree_cut_compiler_preserves a (fun p=>s (false::p)) x c (s []) hno
    simp only [treeCompileArithmetic,tree_run_cut_append]
    rw [tree_run_cut_single_dst _ _ _ (H0.trans hz)]
    simp [TreePrimitive.eval,treeSlotEval,H]
  | log a l hl ih=>
    obtain ⟨ha,hno,hz⟩:=tree_fresh_unary a s x h.1 h.2.1 h.2.2
    have H:=ih _ _ ha
    have H0:=tree_cut_compiler_preserves a (fun p=>s (false::p)) x c (s []) hno
    simp only [treeCompileArithmetic,tree_run_cut_append]
    rw [tree_run_cut_single_dst _ _ _ (H0.trans hz)]
    simp [TreePrimitive.eval,treeSlotEval,H]
  | clip a lo hi hle ih=>
    obtain ⟨ha,hno,hz⟩:=tree_fresh_unary a s x h.1 h.2.1 h.2.2
    have H:=ih _ _ ha
    have H0:=tree_cut_compiler_preserves a (fun p=>s (false::p)) x c (s []) hno
    simp only [treeCompileArithmetic,tree_run_cut_append]
    rw [tree_run_cut_single_dst _ _ _ (H0.trans hz)]
    simp [TreePrimitive.eval,treeSlotEval,H]

end

end LTIntRelease.LTInt.P05

