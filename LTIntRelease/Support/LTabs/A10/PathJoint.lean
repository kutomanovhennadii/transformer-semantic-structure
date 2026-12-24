/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 87, Definition 88, Theorem 89. -/
import LTIntRelease.Support.LTabs.A10.Paths
import LTIntRelease.Support.LTabs.A01.Algebra

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section

/- Paper: Definition 87 "Joint record of the computation" (Section 1.6). -/
def randomRun {Ω : Type*} {X : ℕ → Type*}
    (step : ∀ l, Ω × X l → X (l+1)) (init : Ω → X 0) :
    ∀ l, Ω → X l
  | 0, w => init w
  | l+1, w => step l (w, randomRun step init l w)

theorem randomRun_eq {Ω : Type*} {X : ℕ → Type*}
    (step : ∀ l, Ω × X l → X (l+1)) (init : Ω → X 0)
    (n : ℕ) (w : Ω) :
    randomRun step init n w = A01.simpleRun (fun l x => step l (w,x)) n (init w) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [randomRun, A01.simpleRun, ih]

theorem randomRun_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ l, MeasurableSpace (X l)]
    (step : ∀ l, Ω × X l → X (l+1)) (init : Ω → X 0)
    (hi : Measurable init) (hs : ∀ l, Measurable (step l)) (n : ℕ) :
    Measurable (randomRun step init n) := by
  induction n with
  | zero => exact hi
  | succ n ih => exact (hs n).comp (measurable_id.prodMk ih)

/- Paper: Definition 87 "Joint record of the computation" (Section 1.6). -/
theorem trace_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ l, MeasurableSpace (X l)]
    (step : ∀ l, Ω × X l → X (l+1)) (init : Ω → X 0)
    (hi : Measurable init) (hs : ∀ l, Measurable (step l)) (n : ℕ) :
    Measurable (fun w => fun l : Fin (n+1) => randomRun step init l.val w) :=
  measurable_pi_lambda _ (fun l => randomRun_measurable step init hi hs l.val)

theorem measurable_extension {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (U : Set X) (hU : MeasurableSet U) (f : U → Y) (hf : Measurable f) (y : Y) :
    Measurable (fun x => if hx : x ∈ U then f ⟨x,hx⟩ else y) := by
  classical
  exact hf.dite measurable_const hU

local instance pathJointPathFintype {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

universe u v in
def pathEquiv {A : Type u} : (n m : ℕ) →
    LTIntRelease.Literature.ModernCausal.Stochastic.Path.{u, v} A (n+m) ≃
      LTIntRelease.Literature.ModernCausal.Stochastic.Path.{u, v} A n ×
        LTIntRelease.Literature.ModernCausal.Stochastic.Path.{u, v} A m
  | 0, m =>
    (Equiv.cast (congrArg (Path A) (Nat.zero_add m))).trans
      ((Equiv.prodPUnit (Path A m)).symm.trans (Equiv.prodComm (Path A m) PUnit))
  | n+1, m =>
    (Equiv.cast (congrArg (Path A) (Nat.succ_add n m))).trans
      ((Equiv.prodCongr (Equiv.refl A) (pathEquiv n m)).trans
        (Equiv.prodAssoc A (Path A n) (Path A m)).symm)

theorem pathList_cast {A : Type*} {a b : ℕ} (h : a = b) (y : Path A a) :
    pathList b (cast (congrArg (Path A) h) y) = pathList a y := by
  subst h
  rfl

theorem pathEquiv_list {A : Type*} (n m : ℕ) (y : Path A (n+m)) :
    pathList (n+m) y =
      pathList n (pathEquiv n m y).1 ++ pathList m (pathEquiv n m y).2 := by
  induction n with
  | zero =>
    rw [← pathList_cast (Nat.zero_add m) y]
    rfl
  | succ n ih =>
    have key : ∀ c : Path A (n+m+1), pathList (n+m+1) c =
        pathList (n+1) ((c.1, (pathEquiv n m c.2).1) : Path A (n+1)) ++
          pathList m (pathEquiv n m c.2).2 := by
      intro c
      change c.1 :: pathList (n+m) c.2 = c.1 :: (pathList n (pathEquiv n m c.2).1 ++ _)
      rw [ih]
    rw [← pathList_cast (Nat.succ_add n m) y]
    exact key _

theorem pathEquiv_mass {A : Type*} (k : Kernel A)
    (n m : ℕ) (h : List A) (y : Path A (n+m)) :
    pathMass k (n+m) h y =
      pathMass k n h (pathEquiv n m y).1 *
        pathMass k m (h ++ pathList n (pathEquiv n m y).1) (pathEquiv n m y).2 := by
  simp only [pathMass_histMass]
  rw [pathEquiv_list, histMass_append]

section JointPath
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (k : Z → Kernel A) (hk : ∀ z, NormalKernel (k z))
variable (hm : ∀ h a, Measurable (fun z => k z h a))

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
def pathJoint (n : ℕ) [MeasurableSpace (Path A n)] [MeasurableSingletonClass (Path A n)] :
    Measure (Z × Path A n) :=
  joint μ (fun z => pathMass (k z) n [])
    (fun z => pathMass_normalized (k z) (hk z) n [])
    (fun y => pathMass_measurable k hm n [] y)

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
instance pathJoint_probability (n : ℕ) [MeasurableSpace (Path A n)]
    [MeasurableSingletonClass (Path A n)] :
    IsProbabilityMeasure (pathJoint μ k hk hm n) := by
  unfold pathJoint
  infer_instance

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem pathJoint_first (n : ℕ) [MeasurableSpace (Path A n)]
    [MeasurableSingletonClass (Path A n)] :
    (pathJoint μ k hk hm n).fst = μ := by
  unfold pathJoint
  exact joint_fst _ _ _ _

theorem pathJoint_mass (n : ℕ) [MeasurableSpace (Path A n)]
    [MeasurableSingletonClass (Path A n)] (y : Path A n) :
    pathJoint μ k hk hm n (Set.univ ×ˢ {y}) =
      ENNReal.ofReal (prefixProb μ k (pathList n y)) := by
  unfold pathJoint
  rw [joint_marginal_mass]
  simp [mixture, prefixProb, prefixWeight, pathMass_histMass]

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem pathJoint_rectangle (n : ℕ) [MeasurableSpace (Path A n)]
    [MeasurableSingletonClass (Path A n)] (U : Set Z) (hU : MeasurableSet U)
    (y : Path A n) :
    pathJoint μ k hk hm n (U ×ˢ {y}) =
      ∫⁻ z in U, ENNReal.ofReal (prefixWeight k (pathList n y) z) ∂μ := by
  unfold pathJoint
  rw [joint_rectangle _ _ _ _ U hU y]
  simp [prefixWeight, pathMass_histMass]

include hk in
theorem conditional_path_prefix (z : Z) (n m : ℕ) (u : Path A n) :
    (∑ v : Path A m, pathMass (k z) (n+m) [] ((pathEquiv n m).symm (u,v))) =
      pathMass (k z) n [] u := by
  classical
  have e : ∀ v : Path A m, pathMass (k z) (n+m) [] ((pathEquiv n m).symm (u,v)) =
      pathMass (k z) n [] u * pathMass (k z) m (pathList n u) v := by
    intro v
    rw [pathEquiv_mass, Equiv.apply_symm_apply] <;> rfl
  rw [Finset.sum_congr rfl (fun v _ => e v), ← Finset.mul_sum,
    (pathMass_normalized (k z) (hk z) m (pathList n u)).2, mul_one]

include hk hm in
theorem prefix_mixture_sum (n m : ℕ) (u : Path A n) :
    (∑ v : Path A m, mixture μ (fun z => pathMass (k z) (n+m) [])
      ((pathEquiv n m).symm (u,v))) =
      mixture μ (fun z => pathMass (k z) n []) u := by
  classical
  unfold mixture
  rw [← integral_finset_sum Finset.univ (fun v _ =>
    mass_integrable μ _ (fun z => pathMass_normalized (k z) (hk z) (n+m) [])
      (fun y => pathMass_measurable k hm (n+m) [] y) _)]
  apply integral_congr_ae
  exact ae_of_all μ (fun z => conditional_path_prefix k hk z n m u)

theorem posterior_rectangle_identity (n : ℕ) [MeasurableSpace (Path A n)]
    [MeasurableSingletonClass (Path A n)] (y : Path A n)
    (U : Set Z) (hU : MeasurableSet U) (hh : 0 < prefixProb μ k (pathList n y)) :
    ENNReal.ofReal (prefixProb μ k (pathList n y)) *
      posterior μ k (pathList n y) U =
      pathJoint μ k hk hm n (U ×ˢ {y}) := by
  rw [posterior_apply μ k _ U hU, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top, one_mul,
    pathJoint_rectangle μ k hk hm n U hU y]

end JointPath

/- Paper: Definition 88 "Finite generation protocol" (Section 1.6). -/
def protocolActive {Z A : Type*} (cap : Z → ℕ) (eos : A → Prop)
    (z : Z) (h : List (Option A)) : Prop :=
  h.length < cap z ∧ ∀ a ∈ h, ∃ b : A, a = some b ∧ ¬ eos b

theorem protocol_stop_persists {Z A : Type*} (cap : Z → ℕ)
    (eos : A → Prop) (z : Z) (h : List (Option A)) (a : Option A)
    (hs : ¬ protocolActive cap eos z h) :
    ¬ protocolActive cap eos z (h ++ [a]) := by
  intro ha
  apply hs
  refine ⟨?_, ?_⟩
  · simp only [protocolActive, List.length_append, List.length_singleton] at ha
    omega
  · intro b hb
    exact ha.2 b (List.mem_append_left _ hb)

theorem protocol_padding_absorbs {Z A : Type*} (cap : Z → ℕ)
    (eos : A → Prop) (z : Z) (h : List (Option A)) :
    ¬ protocolActive cap eos z (h ++ [none]) := by
  intro ha
  obtain ⟨b,hb,_⟩ := ha.2 none (by simp)
  cases hb

theorem protocol_eos_absorbs {Z A : Type*} (cap : Z → ℕ)
    (eos : A → Prop) (z : Z) (h : List (Option A)) (a : A) (he : eos a) :
    ¬ protocolActive cap eos z (h ++ [some a]) := by
  intro ha
  obtain ⟨b,hb,hn⟩ := ha.2 (some a) (by simp)
  cases hb
  exact hn he

theorem pad_measurable {Z A : Type*} [MeasurableSpace Z]
    (active : Z → List (Option A) → Prop)
    (ha : ∀ h, MeasurableSet {z | active z h})
    (k : Z → Kernel (Option A)) (hk : ∀ h a, Measurable (fun z => k z h a))
    (h : List (Option A)) (a : Option A) :
    Measurable (fun z => padKernel active k z h a) := by
  classical
  unfold padKernel
  exact Measurable.ite (ha h) (hk h a) measurable_const

end
end LTIntRelease.LTabs.A10
