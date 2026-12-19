/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeRationalWiring

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps AnchorSimulation

noncomputable section

def TreeArithmetic.inputs {d : ℕ} : TreeArithmetic (Fin d)→Finset (Fin d)
  | .input i=>{i}
  | .const _=>∅
  | .add x y | .mul x y=>x.inputs∪y.inputs
  | .inv x _ _ | .log x _ _ | .clip x _ _ _=>x.inputs

def TreeArithmetic.paths {A : Type} : TreeArithmetic A→Finset (List Bool)
  | .input _ | .const _=>{[]}
  | .add x y | .mul x y=>
      insert [] ((x.paths.image (List.cons false))∪(y.paths.image (List.cons true)))
  | .inv x _ _ | .log x _ _ | .clip x _ _ _=>
      insert [] (x.paths.image (List.cons false))

theorem tree_arith_root_mem {A : Type} (e : TreeArithmetic A) : []∈e.paths := by
  cases e <;> simp [TreeArithmetic.paths]

def TreeArithmetic.writes {d : ℕ} (e : TreeArithmetic (Fin d))
    (slot : List Bool→Fin d) : Finset (Fin d) := e.paths.image slot

def treeCompileArithmetic {d : ℕ} :
    TreeArithmetic (Fin d)→(List Bool→Fin d)→List (TreeStage d)
  | .input i,s=>[⟨s [],.affine (treeSelector i) 0⟩]
  | .const a,s=>[⟨s [],.affine (fun _=>0) a⟩]
  | .add x y,s=>treeCompileArithmetic x (fun p=>s (false::p))++
      treeCompileArithmetic y (fun p=>s (true::p))++
      [⟨s [],.affine (fun i=>treeSelector (s [false]) i+treeSelector (s [true]) i) 0⟩]
  | .mul x y,s=>treeCompileArithmetic x (fun p=>s (false::p))++
      treeCompileArithmetic y (fun p=>s (true::p))++
      [⟨s [],.product (s [false]) (s [true])⟩]
  | .inv x c hc,s=>treeCompileArithmetic x (fun p=>s (false::p))++
      [⟨s [],.reciprocal (s [false]) c hc⟩]
  | .log x c hc,s=>treeCompileArithmetic x (fun p=>s (false::p))++
      [⟨s [],.logarithm (s [false]) c hc⟩]
  | .clip x a b hab,s=>treeCompileArithmetic x (fun p=>s (false::p))++
      [⟨s [],.clip (s [false]) a b hab⟩]

def treeRun {d : ℕ} (ss : List (TreeStage d)) (x : V d) : V d :=
  ss.foldl (fun y s=>s.eval y) x

theorem tree_run_append {d : ℕ} (a b : List (TreeStage d)) (x : V d) :
    treeRun (a++b) x=treeRun b (treeRun a x) := by simp [treeRun,List.foldl_append]

theorem tree_run_outside {d : ℕ} (ss : List (TreeStage d)) (x : V d) (i : Fin d)
    (hi : ∀ s∈ss,s.dst≠i) : treeRun ss x i=x i := by
  induction ss generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    change treeRun ss (s.eval x) i=x i
    rw [ih _ (fun q hq=>hi q (List.mem_cons_of_mem _ hq))]
    simp [TreeStage.eval,Ne.symm (hi s (by simp))]

theorem tree_compiler_writes_exact {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) :
    ((treeCompileArithmetic e s).map TreeStage.dst).toFinset=e.writes s := by
  induction e generalizing s <;>
    simp [treeCompileArithmetic,TreeArithmetic.writes,TreeArithmetic.paths, *,
      List.toFinset_append,Finset.image_union,Finset.image_image,Function.comp_def,
      Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] <;> ext i <;> simp [or_assoc, or_left_comm, or_comm]

theorem tree_compiler_preserves {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d) (i : Fin d) (hi : i∉e.writes s) :
    treeRun (treeCompileArithmetic e s) x i=x i := by
  apply tree_run_outside
  intro q hq he
  apply hi
  rw [←tree_compiler_writes_exact]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,he⟩)

theorem tree_arith_eval_input_congr {d : ℕ} (e : TreeArithmetic (Fin d))
    (x y : V d) (h : ∀ i∈e.inputs,x i=y i) : e.eval x=e.eval y := by
  induction e <;> simp_all [TreeArithmetic.eval,TreeArithmetic.inputs]

def TreeFresh {d : ℕ} (e : TreeArithmetic (Fin d)) (s : List Bool→Fin d) (x : V d) : Prop :=
  Set.InjOn s (↑e.paths : Set (List Bool)) ∧ Disjoint (e.writes s) e.inputs ∧
    ∀ i∈e.writes s,x i=0

theorem tree_fresh_unary {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d)
    (hi : Set.InjOn s (↑(insert [] (e.paths.image (List.cons false))) : Set (List Bool)))
    (hd : Disjoint ((insert [] (e.paths.image (List.cons false))).image s) e.inputs)
    (hz : ∀ i∈(insert [] (e.paths.image (List.cons false))).image s,x i=0) :
    TreeFresh e (fun p=>s (false::p)) x ∧
      s []∉e.writes (fun p=>s (false::p)) ∧ x (s [])=0 := by
  have hs : e.writes (fun p=>s (false::p))⊆
      (insert [] (e.paths.image (List.cons false))).image s := by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨false::p,by simp [hp],rfl⟩
  refine ⟨⟨?_,hd.mono_left hs,fun i h=>hz i (hs h)⟩,?_,hz _ (by simp)⟩
  · intro p hp q hq he
    have H := hi (by simpa using hp) (by simpa using hq) he
    exact List.cons.inj H |>.2
  · intro hm
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hm
    have H:=hi (by simp) (by simp [hp]) he.symm
    simp at H

theorem tree_fresh_binary {d : ℕ} (a b : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d)
    (hi : Set.InjOn s (↑(insert [] (a.paths.image (List.cons false)∪b.paths.image (List.cons true))) : Set (List Bool)))
    (hd : Disjoint ((insert [] (a.paths.image (List.cons false)∪b.paths.image (List.cons true))).image s)
      (a.inputs∪b.inputs))
    (hz : ∀ i∈(insert [] (a.paths.image (List.cons false)∪b.paths.image (List.cons true))).image s,x i=0) :
    let sa:=fun p=>s (false::p)
    let sb:=fun p=>s (true::p)
    TreeFresh a sa x ∧ TreeFresh b sb x ∧
      Disjoint (a.writes sa) (b.writes sb) ∧ Disjoint (a.writes sa) b.inputs ∧
      s []∉a.writes sa ∧ s []∉b.writes sb ∧ x (s [])=0 := by
  dsimp
  let W := (insert [] (a.paths.image (List.cons false)∪b.paths.image (List.cons true))).image s
  have ha : a.writes (fun p=>s (false::p))⊆W := by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨false::p,by simp [hp],rfl⟩
  have hb : b.writes (fun p=>s (true::p))⊆W := by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨true::p,by simp [hp],rfl⟩
  refine ⟨⟨?_,hd.mono ha Finset.subset_union_left,fun i h=>hz i (ha h)⟩,
    ⟨?_,hd.mono hb Finset.subset_union_right,fun i h=>hz i (hb h)⟩,
    ?_,hd.mono ha Finset.subset_union_right,?_,?_,hz _ (by simp)⟩
  · intro p hp q hq he
    exact (List.cons.inj (hi (by simpa using hp) (by simpa using hq) he)).2
  · intro p hp q hq he
    exact (List.cons.inj (hi (by simpa using hp) (by simpa using hq) he)).2
  · rw [Finset.disjoint_left]
    intro i h₁ h₂
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h₁
    obtain ⟨q,hq,hf⟩:=Finset.mem_image.mp h₂
    have H:=hi (by simp [hp]) (by simp [hq]) (he.trans hf.symm)
    simp at H
  · intro hm
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hm
    have H:=hi (by simp) (by simp [hp]) he.symm
    simp at H
  · intro hm
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hm
    have H:=hi (by simp) (by simp [hp]) he.symm
    simp at H

theorem tree_fresh_after_disjoint {d : ℕ} (a b : TreeArithmetic (Fin d))
    (sa sb : List Bool→Fin d) (x : V d)
    (h : TreeFresh b sb x) (hd : Disjoint (a.writes sa) (b.writes sb)) :
    TreeFresh b sb (treeRun (treeCompileArithmetic a sa) x) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi
  rw [tree_compiler_preserves a sa x i (fun hj=>Finset.disjoint_left.mp hd hj hi)]
  exact h.2.2 i hi

theorem tree_binary_register_values {d : ℕ} (a b : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d)
    (ha : TreeFresh a (fun p=>s (false::p)) x)
    (hb : TreeFresh b (fun p=>s (true::p)) x)
    (hd : Disjoint (a.writes (fun p=>s (false::p))) (b.writes (fun p=>s (true::p))))
    (hr : Disjoint (a.writes (fun p=>s (false::p))) b.inputs)
    (hroot₁ : s []∉a.writes (fun p=>s (false::p)))
    (hroot₂ : s []∉b.writes (fun p=>s (true::p)))
    (hz : x (s [])=0)
    (A : treeRun (treeCompileArithmetic a (fun p=>s (false::p))) x (s [false])=a.eval x)
    (B : ∀ y,TreeFresh b (fun p=>s (true::p)) y →
      treeRun (treeCompileArithmetic b (fun p=>s (true::p))) y (s [true])=b.eval y) :
    let y:=treeRun (treeCompileArithmetic a (fun p=>s (false::p))) x
    let z:=treeRun (treeCompileArithmetic b (fun p=>s (true::p))) y
    z (s [false])=a.eval x ∧ z (s [true])=b.eval x ∧ z (s [])=0 := by
  dsimp
  let sa:=fun p=>s (false::p)
  let sb:=fun p=>s (true::p)
  let y:=treeRun (treeCompileArithmetic a sa) x
  let z:=treeRun (treeCompileArithmetic b sb) y
  have hma : s [false]∈a.writes sa := Finset.mem_image.mpr ⟨[],tree_arith_root_mem a,rfl⟩
  have hno : s [false]∉b.writes sb := fun hh=>Finset.disjoint_left.mp hd hma hh
  refine ⟨?_,?_,?_⟩
  · change treeRun (treeCompileArithmetic b sb) y (s [false])=a.eval x
    rw [tree_compiler_preserves b sb y _ hno]
    exact A
  · change treeRun (treeCompileArithmetic b sb) y (sb [])=b.eval x
    rw [B y (tree_fresh_after_disjoint a b sa sb x hb hd)]
    apply tree_arith_eval_input_congr
    intro i hi
    exact tree_compiler_preserves a sa x i (fun hj=>Finset.disjoint_left.mp hr hj hi)
  · change z (s [])=0
    unfold z
    rw [tree_compiler_preserves b sb y _ hroot₂]
    unfold y
    rw [tree_compiler_preserves a sa x _ hroot₁,hz]

theorem tree_compile_arithmetic_exact {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d) (h : TreeFresh e s x) :
    treeRun (treeCompileArithmetic e s) x (s [])=e.eval x := by
  induction e generalizing s x with
  | input i=>
    have hz:=h.2.2 (s []) (by simp [TreeArithmetic.writes,TreeArithmetic.paths])
    simp [treeCompileArithmetic,treeRun,TreeStage.eval,TreePrimitive.eval,
      TreeArithmetic.eval,hz,tree_selector_affine]
  | const a=>
    have hz:=h.2.2 (s []) (by simp [TreeArithmetic.writes,TreeArithmetic.paths])
    simp [treeCompileArithmetic,treeRun,TreeStage.eval,TreePrimitive.eval,
      TreeArithmetic.eval,hz,affineValue]
  | add a b iha ihb=>
    obtain ⟨ha,hb,hd,hr,h₁,h₂,hz⟩:=tree_fresh_binary a b s x h.1 h.2.1 h.2.2
    have H:=tree_binary_register_values a b s x ha hb hd hr h₁ h₂ hz (iha _ _ ha) (ihb _)
    simp only [treeCompileArithmetic,tree_run_append]
    change _+ (if s []=s [] then _ else 0)=_
    simp only [if_pos rfl,TreePrimitive.eval]
    rw [H.2.2,zero_add]
    simp [affineValue,add_mul,Finset.sum_add_distrib,treeSelector,TreeArithmetic.eval,H.1,H.2.1]
  | mul a b iha ihb=>
    obtain ⟨ha,hb,hd,hr,h₁,h₂,hz⟩:=tree_fresh_binary a b s x h.1 h.2.1 h.2.2
    have H:=tree_binary_register_values a b s x ha hb hd hr h₁ h₂ hz (iha _ _ ha) (ihb _)
    simp only [treeCompileArithmetic,tree_run_append]
    change _+ (if s []=s [] then _ else 0)=_
    simp [TreePrimitive.eval,TreeArithmetic.eval,H.1,H.2.1,H.2.2]
  | inv a c hc ih=>
    obtain ⟨ha,hno,hz⟩:=tree_fresh_unary a s x h.1 h.2.1 h.2.2
    have H:=ih _ _ ha
    have H0:=tree_compiler_preserves a (fun p=>s (false::p)) x (s []) hno
    simp only [treeCompileArithmetic, tree_run_append]
    change _ + (if s []=s [] then _ else 0)=_
    simp [TreePrimitive.eval, TreeArithmetic.eval, H, H0, hz]
  | log a c hc ih=>
    obtain ⟨ha,hno,hz⟩:=tree_fresh_unary a s x h.1 h.2.1 h.2.2
    have H:=ih _ _ ha
    have H0:=tree_compiler_preserves a (fun p=>s (false::p)) x (s []) hno
    simp only [treeCompileArithmetic, tree_run_append]
    change _ + (if s []=s [] then _ else 0)=_
    simp [TreePrimitive.eval, TreeArithmetic.eval, H, H0, hz]
  | clip a lo hi hle ih=>
    obtain ⟨ha,hno,hz⟩:=tree_fresh_unary a s x h.1 h.2.1 h.2.2
    have H:=ih _ _ ha
    have H0:=tree_compiler_preserves a (fun p=>s (false::p)) x (s []) hno
    simp only [treeCompileArithmetic, tree_run_append]
    change _ + (if s []=s [] then _ else 0)=_
    simp [TreePrimitive.eval, TreeArithmetic.eval, H, H0, hz]

end

end LTIntRelease.LTInt.P05

