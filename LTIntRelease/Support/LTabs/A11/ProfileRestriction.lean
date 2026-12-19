/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.Contracts
import LTIntRelease.Support.LTabs.A01.Compatibility

/- Restriction of one fixed stream evaluator to every finite cap.
   Unit below freezes an already chosen instance; it is not a substitute
   for the finite-dimensional parameter space of its architecture. -/
namespace LTIntRelease.LTabs.A11
noncomputable section

def finiteBlock {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (l : Fin P.depth) {n : ℕ}
    (x : Fin n → Work M.physicalWidth) : Fin n → Work M.physicalWidth :=
  fun i => M.block l (A01.extendStream x (fun _ => 0)) i.val

theorem finiteBlock_consistent {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (l : Fin P.depth) (cap : ℕ) :
    A01.PrefixConsistentOn (E := fun _ => Work M.physicalWidth)
      (F := fun _ => Work M.physicalWidth) (Θ := Unit) cap
      (fun _ => Set.univ) (fun n z => finiteBlock M l z.1) := by
  intro m n hm h hn z hz
  refine ⟨Set.mem_univ _,?_⟩
  funext i
  change M.block l (A01.extendStream z.1 (fun _=>0)) i.val =
    M.block l (A01.extendStream (A01.restrictPrefix h z.1) (fun _=>0)) i.val
  apply M.block_prefix l
  intro j hj
  have hjm : j < m := lt_of_le_of_lt hj i.isLt
  have hjn : j < n := hjm.trans_le h
  simp [A01.extendStream,hjm,hjn,A01.restrictPrefix]

theorem finiteBlock_causal {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (l : Fin P.depth) (n : ℕ) :
    A01.PrefixCausalOn (E := fun _ : Fin n => Work M.physicalWidth)
      (F := fun _ => Work M.physicalWidth) (Θ := Unit)
      Set.univ (fun z => finiteBlock M l z.1) := by
  exact A01.consistent_implies_causal n _ _ (finiteBlock_consistent M l n) n le_rfl

theorem logits_all_caps {d : ℕ} {P : Program d} {A O : Type*}
    (M : Stack P A O) (a : A) (cap : ℕ) :
    A01.PrefixConsistentOn (E := fun _ => A) (F := fun _ => O → ℝ)
      (Θ := Unit) cap (fun _ => Set.univ)
      (fun n z => A01.finiteLogits (logits M) a z.1) := by
  apply A01.finiteLogits_consistent
  intro s t i h b
  exact congrFun (logits_prefix M s t i h) b

end
end LTIntRelease.LTabs.A11
