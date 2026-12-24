/- Operational factorization and semantic capacity.
In the paper: Sections 4.1, 4.2, 4.3, 4.8, 5.3, 5.4, 7.1, 7.2, 8.2; Appendices G.3, H.1.
Related paper statements: Definition 307, Theorem 312, Theorem 315, Definition 320, Theorem 323,
  Definition 325, Theorem 326, Proposition 342, Theorem 343, Theorem 346, Theorem 347,
  Proposition 352, Theorem 444, Corollary 465, Theorem 476, Theorem 480, Proposition 481,
  Proposition 679, Proposition 692, Definition 693, Proposition 695, Theorem 747,
  Proposition 820, Lemma 846. -/
import LTIntRelease.Chapter04.Core.Abstract
import LTIntRelease.Chapter03.Core.Geometry
import Mathlib

namespace LTIntRelease.LTInt.P03
noncomputable section

-- Join of the two observational equivalences.
/- Paper: Definition 307 "Observation factor" (Section 4.1);
   Theorem 312 "Common factor" (Section 4.1). -/
def operationalCommonSetoid {O I R : Type*} (i : O → I) (r : O → R) :
    Setoid O :=
  Setoid.ker i ⊔ Setoid.ker r

-- The quotient projection, not an actual network decoder.
/- Paper: Theorem 312 "Common factor" (Section 4.1). -/
def operationalCommon {O I R : Type*} (i : O → I) (r : O → R) :
    O → Quotient (operationalCommonSetoid i r) :=
  Quotient.mk _

/- Paper: Theorem 312 "Common factor" (Section 4.1). -/
theorem operationalCommon_surjective {O I R : Type*} (i : O → I) (r : O → R) :
    Function.Surjective (operationalCommon i r) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

/- Paper: Theorem 312 "Common factor" (Section 4.1);
   Proposition 820 "Residual observation" (Appendix G.3). -/
theorem operationalCommon_fibers {O I R : Type*} (i : O → I) (r : O → R)
    (x y : O) :
    operationalCommon i r x = operationalCommon i r y ↔
      (operationalCommonSetoid i r).r x y := by
  constructor
  · exact Quotient.exact
  · exact Quotient.sound

-- The quotient order is the reverse of information order.
/- Paper: Theorem 312 "Common factor" (Section 4.1);
   Theorem 323 "Joint reading" (Section 4.2);
   Definition 325 "Accessibility, sufficiency, and invariance of a carrier" (Section 4.2);
   Definition 693 "Invariance and sufficiency" (Section 7.2). -/
theorem operationalCommon_kernel_iff {O I R H : Type*}
    (i : O → I) (r : O → R) (h : O → H) :
    (∀ a b, operationalCommon i r a = operationalCommon i r b → h a = h b) ↔
      (∀ a b, i a = i b → h a = h b) ∧
      (∀ a b, r a = r b → h a = h b) := by
  have key :
      (∀ a b, operationalCommon i r a = operationalCommon i r b → h a = h b) ↔
        operationalCommonSetoid i r ≤ Setoid.ker h := by
    constructor
    · intro hh a b hab
      exact hh a b ((operationalCommon_fibers i r a b).2 hab)
    · intro hh a b hab
      exact hh ((operationalCommon_fibers i r a b).1 hab)
  rw [key]
  change (Setoid.ker i ⊔ Setoid.ker r ≤ Setoid.ker h) ↔
    (Setoid.ker i ≤ Setoid.ker h ∧ Setoid.ker r ≤ Setoid.ker h)
  exact sup_le_iff

/- Paper: Theorem 312 "Common factor" (Section 4.1);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8). -/
theorem operationalCommon_universal {O I R H : Type*}
    (i : O → I) (r : O → R) (h : O → H) :
    ((∀ a b, i a = i b → h a = h b) ∧
      (∀ a b, r a = r b → h a = h b)) ↔
    ∃! g : Quotient (operationalCommonSetoid i r) → H,
      ∀ a, g (operationalCommon i r a) = h a := by
  exact (operationalCommon_kernel_iff i r h).symm.trans
    (velocity_factors_iff (operationalCommon i r) h
      (operationalCommon_surjective i r))

/- Paper: Theorem 312 "Common factor" (Section 4.1);
   Theorem 326 "Complete interval of sufficient carriers" (Section 4.2);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Definition 693 "Invariance and sufficiency" (Section 7.2);
   Lemma 846 "Algebraic selection formulas" (Appendix H.1). -/
theorem operationalCommon_space {O I R : Type*} (i : O → I) (r : O → R) :
    fiberSpace (operationalCommon i r) = fiberSpace i ⊓ fiberSpace r := by
  ext f
  change (∀ a b, operationalCommon i r a = operationalCommon i r b → f a = f b) ↔
    (∀ a b, i a = i b → f a = f b) ∧ (∀ a b, r a = r b → f a = f b)
  exact operationalCommon_kernel_iff i r f

/- Paper: Theorem 312 "Common factor" (Section 4.1). -/
theorem operationalCommon_algebra {O I R : Type*} (i : O → I) (r : O → R) :
    fiberAlgebra (operationalCommon i r) = fiberAlgebra i ⊓ fiberAlgebra r := by
  ext f
  change (∀ a b, operationalCommon i r a = operationalCommon i r b → f a = f b) ↔
    (∀ a b, i a = i b → f a = f b) ∧ (∀ a b, r a = r b → f a = f b)
  exact operationalCommon_kernel_iff i r f

/- Paper: Theorem 315 "Finite form of the common factor and selection of a given class" (Section 4.1). -/
theorem operationalCommon_finrank {O I R : Type*} [Finite O]
    (i : O → I) (r : O → R) :
    Module.finrank ℝ (fiberSpace i ⊓ fiberSpace r : Submodule ℝ (O → ℝ)) =
      Nat.card (Quotient (operationalCommonSetoid i r)) := by
  rw [← operationalCommon_space, fiberSpace_finrank]
  let f : Set.range (operationalCommon i r) ≃ Quotient (operationalCommonSetoid i r) :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, by
      intro q
      obtain ⟨a, ha⟩ := operationalCommon_surjective i r q
      exact ⟨⟨q, ⟨a, ha⟩⟩, rfl⟩⟩
  exact Nat.card_congr f

-- The exact candidate subspace, with the existing contrast map.
/- Paper: Theorem 315 "Finite form of the common factor and selection of a given class" (Section 4.1);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Definition 693 "Invariance and sufficiency" (Section 7.2). -/
theorem operationalCandidate_kernel {O R : Type*} (r : O → R)
    (V : Submodule ℝ (O → ℝ)) :
    V ⊓ fiberSpace r = V ⊓ LinearMap.ker (contrast r) := by
  rw [contrast_kernel]

-- A single joint observation, not independent purification.
/- Paper: Definition 320 "Joint type of states" (Section 4.2);
   Theorem 323 "Joint reading" (Section 4.2);
   Proposition 342 "Operator criteria of equality" (Section 4.2);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Theorem 480 "Distinguishing sets of ports" (Section 5.4). -/
theorem operationalJoint_kernel {O J : Type*} {Y : J → Type*}
    (r : ∀ j, O → Y j) (a b : O) :
    (fun j => r j a) = (fun j => r j b) ↔ ∀ j, r j a = r j b := by
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/- Paper: Definition 320 "Joint type of states" (Section 4.2);
   Theorem 323 "Joint reading" (Section 4.2). -/
theorem operationalJoint_space {O J : Type*} {Y : J → Type*}
    (r : ∀ j, O → Y j) (j : J) :
    fiberSpace (r j) ≤ fiberSpace (fun a j => r j a) := by
  apply (fiber_le_iff _ _).2
  intro a b hab
  exact congrFun hab j

/- Paper: Definition 325 "Accessibility, sufficiency, and invariance of a carrier" (Section 4.2);
   Theorem 326 "Complete interval of sufficient carriers" (Section 4.2);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8);
   Theorem 476 "Obstruction to merging" (Section 5.4);
   Proposition 679 "Information criterion on the complete boundary" (Section 7.1);
   Proposition 692 "Correspondence of classes and actual responses" (Section 7.2);
   Proposition 695 "Sufficiency and informational roles" (Section 7.2);
   Theorem 747 "Correspondence of observable responses" (Section 8.2). -/
theorem operationalCarrier_interval {O R J P : Type*}
    (r : O → R) (j : O → J) (p : O → P) :
    ((∀ a b, r a = r b → j a = j b) ∧
      (∀ a b, j a = j b → p a = p b)) ↔
      fiberSpace p ≤ fiberSpace j ∧ fiberSpace j ≤ fiberSpace r := by
  rw [fiber_le_iff, fiber_le_iff]
  exact and_comm

/- Paper: Theorem 326 "Complete interval of sufficient carriers" (Section 4.2);
   Proposition 679 "Information criterion on the complete boundary" (Section 7.1);
   Proposition 695 "Sufficiency and informational roles" (Section 7.2). -/
theorem operationalCarrier_realization {O R P : Type*} (r : O → R) (p : O → P)
    (E : Setoid O) (hR : Setoid.ker r ≤ E) (hP : E ≤ Setoid.ker p) :
    (∀ a b, r a = r b → (Quotient.mk E a : Quotient E) = Quotient.mk E b) ∧
    (∀ a b, (Quotient.mk E a : Quotient E) = Quotient.mk E b → p a = p b) ∧
    (∀ a b, (Quotient.mk E a : Quotient E) = Quotient.mk E b ↔ E.r a b) := by
  exact ⟨fun a b h => Quotient.sound (hR h),
    fun a b h => hP (Quotient.exact h),
    fun a b => ⟨Quotient.exact, Quotient.sound⟩⟩

/- Paper: Theorem 326 "Complete interval of sufficient carriers" (Section 4.2);
   Theorem 476 "Obstruction to merging" (Section 5.4);
   Theorem 480 "Distinguishing sets of ports" (Section 5.4);
   Proposition 695 "Sufficiency and informational roles" (Section 7.2);
   Lemma 846 "Algebraic selection formulas" (Appendix H.1). -/
theorem operationalCoalition_coverage {O J P : Type*} {Y : J → Type*}
    (p : O → P) (r : ∀ j, O → Y j) (S : Set J) :
    (∀ a b, (∀ j ∈ S, r j a = r j b) → p a = p b) ↔
    ∀ a b, p a ≠ p b → ∃ j ∈ S, r j a ≠ r j b := by
  classical
  constructor
  · intro h a b hp
    by_contra hn
    apply hp
    apply h a b
    intro j hj
    by_contra hne
    exact hn ⟨j, hj, hne⟩
  · intro h a b hr
    by_contra hp
    obtain ⟨j, hj, hne⟩ := h a b hp
    exact hne (hr j hj)

-- The factorization with the complete real input factored through the previous one.
/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2);
   Theorem 347 "Composition and loss of distinctions" (Section 4.3);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8);
   Corollary 465 "Transfer of the loss" (Section 5.3). -/
theorem operationalCommon_loss {O I X Y : Type*} (i : O → I) (x : O → X)
    (F : X → Y) :
    fiberSpace (operationalCommon i (F ∘ x)) ≤ fiberSpace (operationalCommon i x) := by
  rw [operationalCommon_space, operationalCommon_space]
  apply inf_le_inf_left
  exact (fiber_le_iff _ _).2 (fun a b h => congrArg F h)

-- Exact partial-operation descent on the attained quotient, including none.
-- C is the comparison type itself (a subtype of admissible tuples if needed).
/- Paper: Theorem 346 "Descent of a partial operation" (Section 4.3);
   Theorem 347 "Composition and loss of distinctions" (Section 4.3);
   Proposition 352 "Strong contextual descent" (Section 4.3);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8);
   Proposition 481 "When computational contexts preserve operations" (Section 5.4);
   Proposition 692 "Correspondence of classes and actual responses" (Section 7.2);
   Theorem 747 "Correspondence of observable responses" (Section 8.2). -/
theorem operationalPartial_descend {C Q Y T : Type*}
    (q : C → Q) (F : C → Option Y) (p : Y → T) (hq : Function.Surjective q) :
    ((∀ a b, q a = q b → (F a).isSome = (F b).isSome) ∧
      (∀ a b y z, q a = q b → F a = some y → F b = some z → p y = p z)) ↔
    ∃! f : Q → Option T, ∀ a, f (q a) = (F a).map p := by
  rw [← velocity_factors_iff q (fun a => (F a).map p) hq]
  constructor
  · rintro ⟨hd, hv⟩ a b hab
    cases ha : F a <;> cases hb : F b
    · rfl
    · have h := hd a b hab
      simp [ha, hb] at h
    · have h := hd a b hab
      simp [ha, hb] at h
    · exact congrArg some (hv a b _ _ hab ha hb)
  · intro h
    constructor
    · intro a b hab
      have e := congrArg Option.isSome (h a b hab)
      cases ha : F a <;> cases hb : F b <;> simp [ha, hb] at e ⊢
    · intro a b y z hab hy hz
      have e := h a b hab
      simpa [hy, hz] using e



-- A null forbidden union cannot cover the coefficient space.
theorem operationalScalarCompression_null {E Q : Type*} [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] (μ : MeasureTheory.Measure E)
    (ℓ : Q → E →ₗ[ℝ] ℝ) (hμ : μ Set.univ ≠ 0)
    (hbad : μ (⋃ q, {c | ℓ q c = 0}) = 0) :
    ∃ c, ∀ q, ℓ q c ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  have hcover : (⋃ q, {c | ℓ q c = 0}) = Set.univ := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact hn c
  rw [hcover] at hbad
  exact hμ hbad

-- Each nonzero linear functional defines a proper Haar-null hyperplane.
theorem operationalScalarCompression_countable {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Countable Q]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (ℓ : Q → E →ₗ[ℝ] ℝ) (hμ : μ Set.univ ≠ 0)
    (hℓ : ∀ q, ℓ q ≠ 0) : ∃ c, ∀ q, ℓ q c ≠ 0 := by
  apply operationalScalarCompression_null μ ℓ hμ
  apply MeasureTheory.measure_iUnion_null
  intro q
  change μ (↑(LinearMap.ker (ℓ q)) : Set E) = 0
  apply MeasureTheory.Measure.addHaar_submodule
  intro htop
  apply hℓ q
  ext x
  have hx : x ∈ LinearMap.ker (ℓ q) := by rw [htop]; trivial
  exact hx

-- Coefficients of an actual finite catalogue, evaluated on a contrast.
def operationalContrastFunctional {ι : Type*} [Fintype ι]
    (d : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, d j • LinearMap.proj j

theorem operationalContrastFunctional_apply {ι : Type*} [Fintype ι]
    (d c : ι → ℝ) :
    operationalContrastFunctional d c = ∑ j, c j * d j := by
  classical
  simp [operationalContrastFunctional, LinearMap.sum_apply, mul_comm]

-- The actual finite catalogue with a countable family of compared pairs.
theorem operationalCatalogue_countable {ι O Q : Type*} [Fintype ι] [Countable Q]
    (r : ι → O → ℝ) (a b : Q → O)
    (h : ∀ q, ∃ j, r j (a q) ≠ r j (b q)) :
    ∃ c : ι → ℝ, ∀ q, (∑ j, c j * r j (a q)) ≠ ∑ j, c j * r j (b q) := by
  classical
  let ℓ : Q → (ι → ℝ) →ₗ[ℝ] ℝ :=
    fun q => operationalContrastFunctional (fun j => r j (a q) - r j (b q))
  have hℓ : ∀ q, ℓ q ≠ 0 := by
    intro q hz
    obtain ⟨j, hj⟩ := h q
    let c : ι → ℝ := fun k => if k = j then 1 else 0
    have he : ℓ q c = 0 := by rw [hz]; rfl
    change operationalContrastFunctional (fun k => r k (a q) - r k (b q)) c = 0 at he
    rw [operationalContrastFunctional_apply] at he
    have hs : (∑ k, c k * (r k (a q) - r k (b q))) = r j (a q) - r j (b q) := by
      rw [Finset.sum_eq_single j]
      · simp [c]
      · intro k _ hne
        simp [c, hne]
      · simp
    rw [hs, sub_eq_zero] at he
    exact hj he
  have hbox : (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ))
      (Set.Icc (0 : ι → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  have hμ : (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)) Set.univ ≠ 0 := by
    intro hz
    have hle := MeasureTheory.measure_mono (μ := (MeasureTheory.volume :
      MeasureTheory.Measure (ι → ℝ))) (Set.subset_univ (Set.Icc (0 : ι → ℝ) 1))
    rw [hbox, hz] at hle
    simp at hle
  obtain ⟨c, hc⟩ := operationalScalarCompression_countable
    (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)) ℓ hμ hℓ
  refine ⟨c, ?_⟩
  intro q he
  apply hc q
  change operationalContrastFunctional (fun j => r j (a q) - r j (b q)) c = 0
  rw [operationalContrastFunctional_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self]

-- A finite catalogue alone does not imply a separating scalar on all R².
theorem operationalScalarCompression_plane_counterexample (a b : ℝ) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x + b*y = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  · exact ⟨b, -a, Or.inr (neg_ne_zero.mpr ha), by ring⟩

end
end LTIntRelease.LTInt.P03
