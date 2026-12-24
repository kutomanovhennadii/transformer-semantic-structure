/- Lemmas for Section 1.6: finite records, their masses and the joint measure of the common data
and a record. Helpers for Theorems 89 and 90 and Propositions 92 and 93. -/
import LTIntRelease.Chapter01.Section06.Definitions
import LTIntRelease.Support.LTabs.A10.ProbabilityClosure

namespace LTIntRelease.LTInt.Ch1
open MeasureTheory Set
open scoped BigOperators ENNReal
open LTIntRelease.LTabs.A10
open LTIntRelease.Literature.ModernCausal.Stochastic (Normalized NormalKernel)
noncomputable section

section Masses
variable {A : Type*}

theorem prod_eq_histMass (k : List A → A → ℝ) (n : ℕ) (hist : List A) (y : Fin n → A) :
    ∏ i : Fin n, k (hist ++ (List.ofFn y).take i) (y i) = histMass k hist (List.ofFn y) := by
  induction n generalizing hist with
  | zero => simp [histMass]
  | succ n ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, histMass]
    have h := ih (hist ++ [y 0]) (fun i => y i.succ)
    congr 1
    · simp
    · rw [← h]
      apply Finset.prod_congr rfl
      intro i _
      simp [List.take_succ_cons]

theorem recordMass_eq_histMass (k : List A → A → ℝ) {n : ℕ} (y : Fin n → A) :
    recordMass k y = histMass k [] (List.ofFn y) := by
  have h := prod_eq_histMass k n [] y
  simpa [recordMass, recordHistory] using h

variable [Fintype A]

theorem sum_histMass (k : List A → A → ℝ) (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    (n : ℕ) (hist : List A) : ∑ y : Fin n → A, histMass k hist (List.ofFn y) = 1 := by
  induction n generalizing hist with
  | zero => simp [histMass]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, histMass]
    simp_rw [← Finset.mul_sum, ih]
    simp [(hk hist).2]

theorem recordMass_nonneg (k : List A → A → ℝ) (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    {n : ℕ} (y : Fin n → A) : 0 ≤ recordMass k y :=
  Finset.prod_nonneg (fun i _ => (hk _).1 _)

theorem sum_recordMass (k : List A → A → ℝ) (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    (n : ℕ) : ∑ y : Fin n → A, recordMass k y = 1 := by
  simp_rw [recordMass_eq_histMass]
  exact sum_histMass k hk n []

theorem ofFn_snoc {n : ℕ} (u : Fin n → A) (a : A) :
    List.ofFn (Fin.snoc u a : Fin (n + 1) → A) = List.ofFn u ++ [a] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem recordMass_snoc (k : List A → A → ℝ) {n : ℕ} (u : Fin n → A) (a : A) :
    recordMass k (Fin.snoc u a : Fin (n + 1) → A) = recordMass k u * k (List.ofFn u) a := by
  unfold recordMass recordHistory
  rw [Fin.prod_univ_castSucc, ofFn_snoc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [List.take_append_of_le_length (by simp)]
  · rw [List.take_left' (by simp)]

theorem sum_indicator_init (k : List A → A → ℝ) (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    {n : ℕ} (u : Fin n → A) :
    ∑ y : Fin (n + 1) → A, {y | Fin.init y = u}.indicator (fun y => recordMass k y) y =
      recordMass k u := by
  classical
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => A)), Fintype.sum_prod_type]
  have heq : ∀ (x : Fin n → A) (x1 : A), (Fin.snocEquiv fun _ : Fin (n + 1) => A) (x1, x) =
      Fin.snoc x x1 := fun _ _ => rfl
  simp only [heq, Set.indicator, Set.mem_setOf_eq, Fin.init_snoc, recordMass_snoc]
  have h2 := fun h => (hk h).2
  have h3 : ∀ x : Fin n → A, (∑ x1, if x = u then recordMass k x * k (List.ofFn x) x1 else 0) =
      if x = u then recordMass k x else 0 := by
    intro x
    by_cases h : x = u
    · simp only [h, if_true]
      rw [← Finset.mul_sum, h2, mul_one]
    · simp [h]
  rw [Finset.sum_comm]
  simp_rw [h3]
  simp

end Masses

section Measures
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

theorem measurable_recordMass (k : Z → List A → A → ℝ)
    (hm : ∀ h a, Measurable (fun z => k z h a)) {n : ℕ} (y : Fin n → A) :
    Measurable (fun z => recordMass (k z) y) := by
  unfold recordMass
  exact Finset.measurable_prod _ (fun i _ => hm _ _)

theorem record_normalized (k : Z → List A → A → ℝ)
    (hk : ∀ z h, (∀ a, 0 ≤ k z h a) ∧ ∑ a, k z h a = 1) (n : ℕ) (z : Z) :
    Normalized (fun y : Fin n → A => recordMass (k z) y) :=
  ⟨fun y => recordMass_nonneg _ (hk z) y, sum_recordMass _ (hk z) n⟩

theorem ofReal_sum_indicator {α : Type*} [Fintype α] (E : Set α) (f : α → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ y, E.indicator (fun y => ENNReal.ofReal (f y)) y =
      ENNReal.ofReal (∑ y, E.indicator f y) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => Set.indicator_nonneg (fun y _ => hf y) y)]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y ∈ E <;> simp [Set.indicator_of_mem, h]

variable (μ : Measure Z) [IsProbabilityMeasure μ] (k : Z → List A → A → ℝ)
  (hk : ∀ z h, (∀ a, 0 ≤ k z h a) ∧ ∑ a, k z h a = 1)
  (hm : ∀ h a, Measurable (fun z => k z h a))

include hk hm in
theorem recordJoint_eq_joint (n : ℕ) :
    recordJoint μ k n = joint μ (fun z y => recordMass (k z) y)
      (fun z => record_normalized k hk n z) (fun y => measurable_recordMass k hm y) := by
  apply finite_product_measure_ext
  intro U hU y
  rw [joint_rectangle _ _ _ _ U hU y]
  unfold recordJoint
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single y]
  · rw [Measure.map_apply (measurable_prodMk_right) (hU.prod (measurableSet_singleton y))]
    have : (fun z => (z, y)) ⁻¹' (U ×ˢ {y}) = U := by ext z; simp
    rw [this, withDensity_apply _ hU]
  · intro b _ hb
    rw [Measure.map_apply (measurable_prodMk_right) (hU.prod (measurableSet_singleton y))]
    have : (fun z => (z, b)) ⁻¹' (U ×ˢ {y}) = ∅ := by ext z; simp [hb]
    rw [this, measure_empty]
  · simp

include hk hm in
theorem recordJoint_rect (n : ℕ) (U : Set Z) (hU : MeasurableSet U) (E : Set (Fin n → A)) :
    recordJoint μ k n (U ×ˢ E) =
      ∫⁻ z in U, ENNReal.ofReal (∑ y, E.indicator (fun y => recordMass (k z) y) y) ∂μ := by
  rw [recordJoint_eq_joint μ k hk hm n,
    joint_event_rectangle μ _ _ _ U hU E E.toFinite.measurableSet]
  apply lintegral_congr
  intro z
  exact ofReal_sum_indicator E _ (fun y => recordMass_nonneg _ (hk z) y)

include hk hm in
theorem recordJoint_init (n : ℕ) :
    (recordJoint μ k (n + 1)).map (fun w => (w.1, Fin.init w.2)) = recordJoint μ k n := by
  apply finite_product_measure_ext
  intro U hU u
  have hmeas : Measurable (fun w : Z × (Fin (n + 1) → A) => (w.1, Fin.init w.2)) :=
    measurable_fst.prodMk ((measurable_of_finite (fun y : Fin (n + 1) → A => Fin.init y)).comp
      measurable_snd)
  rw [Measure.map_apply hmeas (hU.prod (measurableSet_singleton u))]
  have hpre : (fun w : Z × (Fin (n + 1) → A) => (w.1, Fin.init w.2)) ⁻¹' (U ×ˢ {u}) =
      U ×ˢ {y | Fin.init y = u} := by
    ext w; simp
  rw [hpre, recordJoint_rect μ k hk hm (n + 1) U hU, recordJoint_rect μ k hk hm n U hU {u}]
  apply lintegral_congr
  intro z
  congr 1
  rw [sum_indicator_init _ (hk z)]
  symm
  rw [Finset.sum_eq_single u]
  · exact Set.indicator_of_mem (Set.mem_singleton u) _
  · intro b _ hb
    simp [Set.indicator, hb]
  · simp

include hk hm in
theorem recordJoint_restrict {s n : ℕ} (hs : s ≤ n) :
    (recordJoint μ k n).map (fun w => (w.1, restrictRecord hs w.2)) = recordJoint μ k s := by
  induction n, hs using Nat.le_induction with
  | base =>
    have : (fun w : Z × (Fin s → A) => (w.1, restrictRecord (le_refl s) w.2)) = id := by
      funext w; rfl
    rw [this, Measure.map_id]
  | succ n hsn ih =>
    have hm1 : Measurable (fun w : Z × (Fin (n + 1) → A) => (w.1, Fin.init w.2)) :=
      measurable_fst.prodMk ((measurable_of_finite (fun y : Fin (n + 1) → A => Fin.init y)).comp
        measurable_snd)
    have hm2 : Measurable (fun w : Z × (Fin n → A) => (w.1, restrictRecord hsn w.2)) :=
      measurable_fst.prodMk ((measurable_of_finite (fun y : Fin n → A => restrictRecord hsn y)).comp
        measurable_snd)
    have e : (fun w : Z × (Fin (n + 1) → A) =>
        (w.1, restrictRecord (hsn.trans (Nat.le_succ n)) w.2)) =
        (fun w : Z × (Fin n → A) => (w.1, restrictRecord hsn w.2)) ∘
          (fun w : Z × (Fin (n + 1) → A) => (w.1, Fin.init w.2)) := by
      funext w; rfl
    rw [e, ← Measure.map_map hm2 hm1, recordJoint_init μ k hk hm n, ih]

include hk hm in
theorem recordJoint_apply (n : ℕ) (S : Set (Z × (Fin n → A))) (hS : MeasurableSet S) :
    recordJoint μ k n S =
      ∫⁻ z, ∑ y, S.indicator (fun w => ENNReal.ofReal (recordMass (k w.1) w.2)) (z, y) ∂μ := by
  rw [recordJoint_eq_joint μ k hk hm n, joint_event μ _ _ _ S hS]
  apply lintegral_congr
  intro z
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (z, y) ∈ S <;> simp [Set.indicator, h]

include hk hm in
theorem recordJoint_fst (n : ℕ) : (recordJoint μ k n).map Prod.fst = μ := by
  rw [recordJoint_eq_joint μ k hk hm n]
  exact joint_fst μ _ _ _

include hk hm in
theorem recordJoint_isProb (n : ℕ) : IsProbabilityMeasure (recordJoint μ k n) := by
  constructor
  have h := congrArg (fun m => m Set.univ) (recordJoint_fst μ k hk hm n)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

include hk hm in
theorem recordJoint_snd (n : ℕ) (E : Set (Fin n → A)) :
    (recordJoint μ k n).map Prod.snd E =
      ∫⁻ z, ENNReal.ofReal (∑ y, E.indicator (fun y => recordMass (k z) y) y) ∂μ := by
  rw [Measure.map_apply measurable_snd E.toFinite.measurableSet]
  have : (Prod.snd : Z × (Fin n → A) → Fin n → A) ⁻¹' E = Set.univ ×ˢ E := by
    ext w; simp
  rw [this, recordJoint_rect μ k hk hm n Set.univ MeasurableSet.univ E, Measure.restrict_univ]

end Measures

section Protocol
variable {Z B : Type*} [MeasurableSpace Z] [Fintype B] (P : FiniteProtocol Z B)

/-- If the mass of the history of the first `i ≤ n` symbols of a record is zero, then one of the
factors of the mass of the record is zero. -/
theorem exists_zero_factor_of_mass_zero {A : Type*} {n : ℕ} (k : List A → A → ℝ) (y : Fin n → A)
    (i : ℕ) (hi : i ≤ n) (h0 : recordMass k ((List.ofFn y).take i).get = 0) :
    ∃ t : Fin n, k (recordHistory y t) (y t) = 0 := by
  unfold recordMass at h0
  obtain ⟨t, _, ht⟩ := Finset.prod_eq_zero_iff.1 h0
  have hlen : ((List.ofFn y).take i).length = i := by simp [hi]
  have hti : (t : ℕ) < i := by
    have := t.2
    omega
  have htn : (t : ℕ) < n := lt_of_lt_of_le hti hi
  refine ⟨⟨t, htn⟩, ?_⟩
  have e1 : recordHistory (((List.ofFn y).take i).get) t = recordHistory y t := by
    unfold recordHistory
    rw [List.ofFn_get, List.take_take, min_eq_left hti.le]
  have e2 : ((List.ofFn y).take i).get t = y ⟨t, htn⟩ := by
    simp [List.get_eq_getElem]
  rw [e1, e2] at ht
  exact ht

/-- The history before the step `i` of a record of length `n` has length `i`. -/
theorem recordHistory_length {A : Type*} {n : ℕ} (y : Fin n → A) (i : Fin n) :
    (recordHistory y i).length = i := by
  simp [recordHistory, i.2.le]

theorem FiniteProtocol.q_eq_zero_of_not_admissible (z : Z) (y : Fin P.T → Option B)
    (h : ¬ P.AdmissibleRecord z y) : P.q z y = 0 := by
  classical
  unfold FiniteProtocol.AdmissibleRecord at h
  simp only [not_forall] at h
  obtain ⟨i, hi⟩ := h
  unfold FiniteProtocol.q
  have hk : ∀ h, (∀ a, 0 ≤ P.k z h a) ∧ ∑ a, P.k z h a = 1 :=
    fun h => ⟨P.nonneg z h, P.sum_one z h⟩
  have hlen : (recordHistory y i).length < P.T := by
    rw [recordHistory_length]
    exact i.2
  by_cases hm : 0 < recordMass (P.k z) (recordHistory y i).get
  · unfold recordMass
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hadm : P.admissible z (recordHistory y i) (y i)
    · have hiff : ¬ (y i = none ↔ Stopped P.eos (P.c z) (recordHistory y i)) :=
        fun h' => hi ⟨h', hadm⟩
      by_cases hs : Stopped P.eos (P.c z) (recordHistory y i)
      · have hne : y i ≠ none := fun h0 => hiff ⟨fun _ => hs, fun _ => h0⟩
        have h1 := P.padding_one_after_stop z _ hlen hm hs
        have hsum := P.sum_one z (recordHistory y i)
        have h2 : ∑ a ∈ Finset.univ.erase none, P.k z (recordHistory y i) a = 0 := by
          have := Finset.add_sum_erase Finset.univ (P.k z (recordHistory y i))
            (Finset.mem_univ none)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => P.nonneg z _ a)).1 h2 (y i)
          (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      · have h0 : y i = none := by
          by_contra hne
          exact hiff ⟨fun h' => absurd h' hne, fun h' => absurd h' hs⟩
        rw [h0]
        exact P.padding_zero_before_stop z _ hlen hm hs
    · exact P.inadmissible_zero z _ _ hlen hm hadm
  · have h0 : recordMass (P.k z) (recordHistory y i).get = 0 :=
      le_antisymm (not_lt.1 hm) (recordMass_nonneg _ hk _)
    obtain ⟨t, ht⟩ := exists_zero_factor_of_mass_zero (P.k z) y i i.2.le h0
    exact Finset.prod_eq_zero (Finset.mem_univ t) ht

theorem FiniteProtocol.measurable_q :
    Measurable (fun w : Z × (Fin P.T → Option B) => P.q w.1 w.2) :=
  measurable_from_prod_countable (fun y => measurable_recordMass P.k P.measurable_k y)

theorem FiniteProtocol.J_inadmissible_zero :
    P.J {w | ¬ P.AdmissibleRecord w.1 w.2} = 0 := by
  haveI := P.prob
  have hk : ∀ z h, (∀ a, 0 ≤ P.k z h a) ∧ ∑ a, P.k z h a = 1 :=
    fun z h => ⟨P.nonneg z h, P.sum_one z h⟩
  set S : Set (Z × (Fin P.T → Option B)) := {w | P.q w.1 w.2 = 0} with hS
  have hSm : MeasurableSet S := P.measurable_q (measurableSet_singleton 0)
  apply measure_mono_null (t := S)
  · intro w hw
    exact P.q_eq_zero_of_not_admissible w.1 w.2 hw
  · unfold FiniteProtocol.J
    rw [recordJoint_apply P.μ P.k hk P.measurable_k P.T S hSm]
    have : ∀ z y, S.indicator (fun w : Z × (Fin P.T → Option B) =>
        ENNReal.ofReal (recordMass (P.k w.1) w.2)) (z, y) = 0 := by
      intro z y
      by_cases h : (z, y) ∈ S
      · rw [Set.indicator_of_mem h]
        have h' : P.q z y = 0 := h
        have h'' : recordMass (P.k z) y = 0 := h'
        simp [h'']
      · simp [Set.indicator, h]
    simp [this]

theorem take_ofFn_eq {A : Type*} {s n : ℕ} (hs : s ≤ n) (y : Fin n → A) :
    (List.ofFn y).take s = List.ofFn (restrictRecord hs y) := by
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    simp [restrictRecord]

theorem fiber_prefix {A : Type*} {n : ℕ} (h : List A) (hs : h.length ≤ n) :
    {y : Fin n → A | (List.ofFn y).take h.length = h} =
      (restrictRecord hs) ⁻¹' {h.get} := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
  rw [take_ofFn_eq hs y]
  constructor
  · intro e
    have e2 : List.ofFn (restrictRecord hs y) = List.ofFn h.get := by rw [List.ofFn_get, e]
    exact List.ofFn_injective e2
  · intro e
    rw [e, List.ofFn_get]

end Protocol

section SigmaRecords
variable {Ω 𝒵 𝒪 : Type*} {X E : ℕ → Type*} {L : ℕ} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒪] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSpace (E l)]

/-- The embedding of a slice into the disjoint union is measurable for the structure slice by slice. -/
theorem measurable_sigma_mk {ι : Type*} {W : ι → Type*} [∀ i, MeasurableSpace (W i)] (i : ι) :
    Measurable (Sigma.mk i : W i → Sigma W) := by
  intro s hs
  exact (MeasurableSpace.measurableSet_iInf.1 hs) i

/-- The joint record of a computation is a measurable map. -/
theorem JointRecord.measurable_W (R : JointRecord Ω 𝒵 𝒪 X E L) : Measurable R.W :=
  R.measurable_Z.prodMk
    ((measurable_pi_lambda (fun ω (l : Fin L) => R.η l ω) (fun l => R.measurable_η l)).prodMk
      ((measurable_pi_lambda (fun ω (l : Fin (L + 1)) => R.H l ω)
        (fun l => R.measurable_H l)).prodMk R.measurable_O))

end SigmaRecords

section FamilyRecords
variable {Ω : Type*} {ι : Type*} {𝒵 𝒪 : ι → Type*} {X E : ι → ℕ → Type*} {L : ι → ℕ}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (𝒵 i)] [∀ i, MeasurableSpace (𝒪 i)]
  [∀ i l, MeasurableSpace (X i l)] [∀ i l, MeasurableSpace (E i l)]

/-- The joint record `R` of a computation of the slice `i` of a family of typed spaces (the index `i`
is the pair (profile, length of the text), or whatever the reader chooses for the slices), as a record
of Definition 87 with values in the disjoint union of the typed record spaces of all the slices: its
record is `ω ↦ ⟨i, R.W ω⟩`. The other slices of the family need transitions and domains so that
the structure `FamilyRecord` can be built: they are given by the arguments `F`, `domain` with their
measurability, and the transitions and the domain of the slice `i` are required to be those of `R`.
The computation of the record in its slice `i` is the computation of `R`. -/
def JointRecord.toFamily (i : ι) (R : JointRecord Ω (𝒵 i) (𝒪 i) (X i) (E i) (L i))
    (F : (j : ι) → (l : ℕ) → X j l × 𝒵 j × E j l → X j (l + 1))
    (domain : (j : ι) → (l : ℕ) → Set (X j l × 𝒵 j × E j l))
    (hdom : ∀ j l, MeasurableSet (domain j l))
    (hF : ∀ j l, Measurable ((domain j l).restrict (F j l)))
    (hFi : F i = R.F) (hdi : domain i = R.domain) : FamilyRecord Ω 𝒵 𝒪 X E L where
  P := R.P
  prob := R.prob
  record := fun ω => ⟨i, R.W ω⟩
  measurable_record := (measurable_sigma_mk i).comp R.measurable_W
  F := F
  domain := domain
  measurable_domain := hdom
  measurable_F := hF
  computation := by
    filter_upwards [R.computation] with ω hω l
    have h := hω l l.2
    show (R.H l ω, R.Z ω, R.η l ω) ∈ domain i l ∧
      R.H (l + 1) ω = F i l (R.H l ω, R.Z ω, R.η l ω)
    rw [hFi, hdi]
    exact h

end FamilyRecords

end
end LTIntRelease.LTInt.Ch1
