/- Shared formal support for the paper results.
In the paper: Sections 1.2, 1.4.
Related paper statements: Definition 17, Theorem 59. -/
import LTIntRelease.Support.LTabs.A04.Scores
import LTIntRelease.Support.LTabs.A04.Bounds
import LTIntRelease.Support.LTabs.A02.Modern
import LTIntRelease.Support.LTabs.A03.Modern

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
open LTIntRelease.LTabs.A01
noncomputable section

section Causal
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
def rowFamily (J : Fin n → Finset (Fin n))
    (w : (State E × Θ) → Fin n → Fin n → ℝ)
    (v : (State E × Θ) → (i : Fin n) → Fin n → F i)
    (z : State E × Θ) : State F :=
  fun i => kernel (J i) (w z i) (v z i)

theorem rowFamily_causal (J : Fin n → Finset (Fin n)) (U : Set (State E × Θ))
    (w : (State E × Θ) → Fin n → Fin n → ℝ)
    (v : (State E × Θ) → (i : Fin n) → Fin n → F i)
    (h : ∀ x y, x∈U → y∈U → x.2=y.2 → ∀ i,
      (∀ j, j ≤ i → x.1 j=y.1 j) →
      ∀ j∈J i, w x i j=w y i j ∧ v x i j=v y i j) :
    PrefixCausalOn U (rowFamily J w v) := by
  intro x y hx hy hθ i hp
  exact kernel_congr (J i) _ _ _ _
    (fun j hj => (h x y hx hy hθ i hp j hj).1)
    (fun j hj => (h x y hx hy hθ i hp j hj).2)
end Causal

section ModernTrace
open LTIntRelease.LTabs.A02.Modern
variable {n d q v h g : ℕ}

theorem trace_weight_bridge (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (a : Fin h) (i j : Fin n) (hj : j ∈ cfg.allowed i) :
    (attentionTrace cfg P N x).A a i j =
      soft (cfg.allowed i) ((attentionTrace cfg P N x).S a i) j := by
  simp [attentionTrace,evalTrace,LTIntRelease.LTabs.A02.Modern.maskedWeight,soft,weight,mass,hj]

theorem trace_forbidden_bridge (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (a : Fin h) (i j : Fin n) (hj : j ∉ cfg.allowed i) :
    (attentionTrace cfg P N x).A a i j=0 := by
  simp [attentionTrace,evalTrace,LTIntRelease.LTabs.A02.Modern.maskedWeight,hj]

theorem trace_value_bridge (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (a : Fin h) (i : Fin n) :
    (attentionTrace cfg P N x).Z i a =
      attend (cfg.allowed i) ((attentionTrace cfg P N x).S a i)
        ((attentionTrace cfg P N x).V (cfg.group a)) := by
  unfold attentionTrace evalTrace attend avg soft weight mass
  apply Finset.sum_congr rfl
  intro j hj
  simp [LTIntRelease.LTabs.A02.Modern.maskedWeight,hj]

/- Paper: Definition 17 "Composition of the components of the computation and shared parameters" (Section 1.2). -/
theorem trace_output_bridge (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (i : Fin n) :
    attentionResidual cfg P N x i-x i =
      P.output.eval (fun a => attend (cfg.allowed i)
        ((attentionTrace cfg P N x).S a i)
        ((attentionTrace cfg P N x).V (cfg.group a))) := by
  unfold attentionResidual
  rw [add_sub_cancel_left]
  congr 1
  funext a
  exact trace_value_bridge cfg P N x a i

/- Paper: Definition 17 "Composition of the components of the computation and shared parameters" (Section 1.2). -/
theorem trace_shared_value (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (a b : Fin h) (hab : cfg.group a=cfg.group b) :
    (attentionTrace cfg P N x).V (cfg.group a)=
      (attentionTrace cfg P N x).V (cfg.group b) := by rw [hab]

/- Paper: Definition 17 "Composition of the components of the computation and shared parameters" (Section 1.2). -/
theorem trace_shared_key (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (a b : Fin h) (hab : cfg.group a=cfg.group b) :
    (attentionTrace cfg P N x).K (cfg.group a)=
      (attentionTrace cfg P N x).K (cfg.group b) := by rw [hab]
end ModernTrace

section Sharing
variable {H G : Type*} [Fintype H] [Fintype G]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/- Paper: Definition 17 "Composition of the components of the computation and shared parameters" (Section 1.2);
   Theorem 59 "Differential with respect to a shared parameter" (Section 1.4). -/
def copySlots (g : H → G) : (G → P) →L[ℝ] (H → P) :=
  ContinuousLinearMap.pi (fun h => ContinuousLinearMap.proj (g h))

theorem copySlots_apply (g : H → G) (x : G → P) (h : H) :
    copySlots g x h=x (g h) := by simp [copySlots]

theorem copySlots_delta (g : H → G) (x y : G → P) :
    copySlots g (y-x)=copySlots g y-copySlots g x := map_sub _ _ _

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/- Paper: Theorem 59 "Differential with respect to a shared parameter" (Section 1.4). -/
theorem shared_parameter_deriv (g : H → G) (f : (H → P) → Y)
    (x : G → P) (L : (H → P) →L[ℝ] Y)
    (hf : HasFDerivAt f L (copySlots g x)) :
    HasFDerivAt (fun z => f (copySlots g z)) (L.comp (copySlots g)) x :=
  shared_chain (copySlots g) f L x hf
end Sharing

end
end LTIntRelease.LTabs.A04
