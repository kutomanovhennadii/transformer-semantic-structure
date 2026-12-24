/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A03.Position
import LTIntRelease.Support.LTabs.A03.Observation

namespace LTIntRelease.LTabs.A03
open scoped BigOperators
noncomputable section

/-- All head value spaces may be different. The finish map retains the
    residual, output projection, normalizations and FFN as a local map. -/
structure PositionBlock (I X Y H Θ : Type*) (V : H → Type*) where
  allowed : H → I → Finset I
  score : H → I → I → X → X → Θ → ℝ
  value : (a : H) → I → I → X → Θ → V a
  finish : I → X → ((a : H) → V a) → Θ → Y

def UniformLocal {I X Y H Θ : Type*} {V : H → Type*}
    (B : PositionBlock I X Y H Θ V) : Prop :=
  (∃ v : (a : H) → X → Θ → V a, ∀ a i j x θ, B.value a i j x θ=v a x θ) ∧
  (∃ f : X → ((a : H) → V a) → Θ → Y, ∀ i x z θ, B.finish i x z θ=f x z θ)

/-- Input and readout are separate from the BOS input-domain condition. -/
def IndividualLocalUniform {I L Θ : Type*} {D C : L → Type*}
    (localMap : (a : L) → I → D a → Θ → C a) : Prop :=
  ∀ a i j x θ,localMap a i x θ=localMap a j x θ

/-- Structural uniformity is tested at every named local interface, not
    inferred from coincidentally identical composed finish maps.
    L indexes the actual O, normalization, residual, FFN and other local maps. -/
def PositionallyHomogeneous {I X Y H Θ O L : Type*} {V : H → Type*}
    {D C : L → Type*} [Zero X]
    (u : I → X) (B : PositionBlock I X Y H Θ V)
    (localMap : (a : L) → I → D a → Θ → C a)
    (readout : I → Y → Θ → O) : Prop :=
  (∀ i,u i=0) ∧
  (∀ a i j i' j' x θ,B.value a i j x θ=B.value a i' j' x θ) ∧
  IndividualLocalUniform localMap ∧
  (∀ i j y θ,readout i y θ=readout j y θ)

def PositionallyHeterogeneous {I X Y H Θ O L : Type*} {V : H → Type*}
    {D C : L → Type*} [Zero X]
    (u : I → X) (B : PositionBlock I X Y H Θ V)
    (localMap : (a : L) → I → D a → Θ → C a)
    (readout : I → Y → Θ → O) : Prop :=
  ¬ PositionallyHomogeneous u B localMap readout

theorem structural_value_uniform {I X Y H Θ O L : Type*} {V : H → Type*}
    {D C : L → Type*} [Zero X]
    (u : I → X) (B : PositionBlock I X Y H Θ V)
    (localMap : (a : L) → I → D a → Θ → C a)
    (readout : I → Y → Θ → O) (i₀ : I)
    (h : PositionallyHomogeneous u B localMap readout) :
    ∃ v : (a : H) → X → Θ → V a,∀ a i j x θ,B.value a i j x θ=v a x θ :=
  ⟨fun a x θ=>B.value a i₀ i₀ x θ,fun a i j x θ=>h.2.1 a i j i₀ i₀ x θ⟩

def blockEvalPos {I X Y H Θ : Type*} {V : H → Type*} [DecidableEq I]
    [∀ a,AddCommGroup (V a)] [∀ a,Module ℝ (V a)]
    (B : PositionBlock I X Y H Θ V) (x : I → X) (θ : Θ) (i : I) : Y :=
  B.finish i (x i) (fun a => rowAggregate (B.allowed a i)
    (fun j => B.score a i j (x i) (x j) θ)
    (fun j => B.value a i j (x j) θ)) θ

theorem block_constant_common {I X Y H Θ : Type*} {V : H → Type*}
    [DecidableEq I] [∀ a,AddCommGroup (V a)] [∀ a,Module ℝ (V a)]
    (B : PositionBlock I X Y H Θ V)
    (hJ : ∀ a i,(B.allowed a i).Nonempty)
    (v : (a : H) → X → Θ → V a)
    (f : X → ((a : H) → V a) → Θ → Y)
    (hv : ∀ a i j x θ,B.value a i j x θ=v a x θ)
    (hf : ∀ i x z θ,B.finish i x z θ=f x z θ)
    (c : X) (θ : Θ) (i : I) :
    blockEvalPos B (fun _=>c) θ i=f c (fun a=>v a c θ) θ := by
  unfold blockEvalPos
  rw [hf]
  congr 1
  funext a
  apply softmax_constant _ (hJ a i)
  intro j _
  exact hv a i j c θ

theorem block_homogeneous {I X Y H Θ : Type*} {V : H → Type*}
    [DecidableEq I] [∀ a,AddCommGroup (V a)] [∀ a,Module ℝ (V a)]
    (B : PositionBlock I X Y H Θ V) (hJ : ∀ a i,(B.allowed a i).Nonempty)
    (h : UniformLocal B) (c : X) (θ : Θ) (i j : I) :
    blockEvalPos B (fun _=>c) θ i=blockEvalPos B (fun _=>c) θ j := by
  rcases h with ⟨⟨v,hv⟩,⟨f,hf⟩⟩
  rw [block_constant_common B hJ v f hv hf,block_constant_common B hJ v f hv hf]

theorem constant_across_lengths {I I' X Y H Θ : Type*} {V : H → Type*}
    [DecidableEq I] [DecidableEq I']
    [∀ a,AddCommGroup (V a)] [∀ a,Module ℝ (V a)]
    (B : PositionBlock I X Y H Θ V) (B' : PositionBlock I' X Y H Θ V)
    (hJ : ∀ a i,(B.allowed a i).Nonempty) (hJ' : ∀ a i,(B'.allowed a i).Nonempty)
    (v : (a : H) → X → Θ → V a) (f : X → ((a : H) → V a) → Θ → Y)
    (hv : ∀ a i j x θ,B.value a i j x θ=v a x θ)
    (hv' : ∀ a i j x θ,B'.value a i j x θ=v a x θ)
    (hf : ∀ i x z θ,B.finish i x z θ=f x z θ)
    (hf' : ∀ i x z θ,B'.finish i x z θ=f x z θ)
    (c : X) (θ : Θ) (i : I) (j : I') :
    blockEvalPos B (fun _=>c) θ i=blockEvalPos B' (fun _=>c) θ j := by
  rw [block_constant_common B hJ v f hv hf,block_constant_common B' hJ' v f hv' hf']

/-- Induction across a typed stack at all lengths using common local maps.
    The per-block hypotheses are discharged by block_constant_common. -/
theorem stack_constant_across_lengths {X : ℕ → Type*} {Θ : Type*}
    (F : (l n : ℕ) → (Fin n → X l) → Θ → Fin n → X (l+1))
    (step : (l : ℕ) → X l → Θ → X (l+1))
    (hstep : ∀ l n c θ i,F l n (fun _=>c) θ i=step l c θ)
    (x : (l n : ℕ) → Fin n → X l) (θ : Θ) (c : (l : ℕ) → X l)
    (h0 : ∀ n i,x 0 n i=c 0) (hc : ∀ l,c (l+1)=step l (c l) θ)
    (hx : ∀ l n,x (l+1) n=F l n (x l n) θ) :
    ∀ l n i,x l n i=c l := by
  intro l
  induction l with
  | zero => exact h0
  | succ l ih =>
    intro n i
    rw [hx l n,show x l n=(fun _=>c l) from funext (ih n),hstep,hc]

theorem homogeneous_readout {I I' X O Θ : Type*} (g : X → Θ → O)
    (x : I → X) (x' : I' → X) (c : X) (θ : Θ)
    (hx : ∀ i,x i=c) (hx' : ∀ j,x' j=c) (i : I) (j : I') :
    g (x i) θ=g (x' j) θ := by rw [hx,hx']

theorem coordinate_dependence_example :
    (fun i : Fin 2 => (1:ℝ)) 0=(fun i : Fin 2 => (1:ℝ)) 1 ∧
      (fun i : Fin 2 => (i.val:ℝ)+1) 0≠(fun i : Fin 2 => (i.val:ℝ)+1) 1 := by norm_num

theorem heterogeneous_not_distinct : ¬ Function.Injective (fun _ : Fin 2 => (0:ℝ)) := by
  intro h
  have hh : (0:Fin 2)=1 := @h 0 1 rfl
  exact (by decide : (0:Fin 2)≠1) hh

-- Reuse the previously verified homogeneous model; the classification
-- is not derived here from the weaker structural property.
open LTIntRelease.Literature.ModernCausal in
theorem legacy_homogeneous {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : DenseDecoder.Model A O d) (hpos : ∀ i,M.pos i=fun _=>0) :
    Homogeneous (DenseDecoder.logits M) :=
  DenseDecoder.model_homogeneous M hpos

open LTIntRelease.Literature.ModernCausal in
theorem legacy_bos_necessary {A O : Type*} [Fintype A] [Fintype O] {d : ℕ}
    (M : DenseDecoder.Model (Option A) O d) (hpos : ∀ i,M.pos i=fun _=>0)
    (f : List A→O) (γ : ℝ) (hγ:0<γ)
    (hf:RobustLaw (bosLogits (DenseDecoder.logits M)) f γ) :
    ∃ k : ℕ,∃ g : A→O,∀ i≥k,∀ s : ℕ→A,f («prefix» s i)=g (s i) :=
  DenseDecoder.model_bos_necessary M hpos f γ hγ hf

end
end LTIntRelease.LTabs.A03
