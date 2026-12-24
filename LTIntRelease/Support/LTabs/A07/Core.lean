/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 80, Definition 81, Definition 82, Lemma 83. -/
import Mathlib

open Set
open scoped BigOperators
noncomputable section
namespace LTIntRelease.LTabs.A07

/- Paper: Definition 80 "Maximum selection and its uniqueness" (Section 1.6). -/
def Greedy {H A : Type*} (D : H → A) (s : H → A → ℝ) : Prop :=
  ∀ h b, s h b ≤ s h (D h)

def choiceRegion {H A : Type*} (D : H → A) (a : A) : Set H := {h | D h = a}

/- Paper: Definition 80 "Maximum selection and its uniqueness" (Section 1.6). -/
def strictRegion {H A : Type*} (s : H → A → ℝ) (a : A) : Set H :=
  {h | ∀ b, b ≠ a → s h b < s h a}

def stableRegion {H A : Type*} [TopologicalSpace H] (D : H → A) (a : A) :=
  interior (choiceRegion D a)

/- Paper: Definition 81 "Stochastic kernel" (Section 1.6). -/
def Kernel {H A : Type*} [Fintype A] (K : H → A → ℝ) : Prop :=
  ∀ h, (∀ a, 0 ≤ K h a) ∧ ∑ a, K h a = 1

/- Paper: Definition 80 "Maximum selection and its uniqueness" (Section 1.6). -/
def pointKernel {H A : Type*} [DecidableEq A] (D : H → A) (h : H) (a : A) : ℝ :=
  if D h = a then 1 else 0

/- Paper: Definition 80 "Maximum selection and its uniqueness" (Section 1.6). -/
theorem pointKernel_valid {H A : Type*} [Fintype A] [DecidableEq A] (D : H → A) :
    Kernel (pointKernel D) := by
  intro h
  constructor
  · intro a; unfold pointKernel; split <;> norm_num
  · simp [pointKernel, eq_comm]

/- Paper: Definition 80 "Maximum selection and its uniqueness" (Section 1.6). -/
theorem strict_unique {H A : Type*} (s : H → A → ℝ) {h : H} {a b : A}
    (ha : h ∈ strictRegion s a) (hb : h ∈ strictRegion s b) : a = b := by
  by_contra hn
  exact (not_lt_of_ge (le_of_lt (ha b (Ne.symm hn)))) (hb a hn)

/- Paper: Definition 80 "Maximum selection and its uniqueness" (Section 1.6). -/
theorem strict_choice {H A : Type*} (D : H → A) (s : H → A → ℝ)
    (hg : Greedy D s) (a : A) : strictRegion s a ⊆ choiceRegion D a := by
  intro h hs
  change D h = a
  by_contra hn
  exact (not_lt_of_ge (hg h a)) (hs (D h) hn)

theorem greedy_exists {H A : Type*} [Fintype A] [Nonempty A] (s : H → A → ℝ) :
    ∃ D : H → A, Greedy D s := by
  classical
  have hex (h : H) : ∃ a : A, ∀ b : A, s h b ≤ s h a := by
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      Finset.univ_nonempty (s h)
    refine ⟨a, ?_⟩
    intro b
    rw [← he]
    exact Finset.le_sup' (s h) (Finset.mem_univ b)
  exact ⟨fun h => Classical.choose (hex h), fun h => Classical.choose_spec (hex h)⟩

theorem choice_partition {H A : Type*} (D : H → A) :
    (⋃ a, choiceRegion D a) = Set.univ := by
  ext h
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨D h, rfl⟩

theorem choice_disjoint {H A : Type*} (D : H → A) {a b : A} (hn : a ≠ b) :
    Disjoint (choiceRegion D a) (choiceRegion D b) := by
  rw [Set.disjoint_left]
  intro h ha hb
  exact hn (ha.symm.trans hb)

theorem strict_disjoint {H A : Type*} (s : H → A → ℝ) {a b : A} (hn : a ≠ b) :
    Disjoint (strictRegion s a) (strictRegion s b) := by
  rw [Set.disjoint_left]
  intro h ha hb
  exact hn (strict_unique s ha hb)

theorem stable_iff_neighborhood {H A : Type*} [TopologicalSpace H] (D : H → A)
    (a : A) (h : H) : h ∈ stableRegion D a ↔
      ∃ V : Set H, IsOpen V ∧ h ∈ V ∧ V ⊆ choiceRegion D a := by
  constructor
  · intro hh
    exact ⟨_, isOpen_interior, hh, interior_subset⟩
  · rintro ⟨V, ho, hh, hs⟩
    exact interior_maximal hs ho hh

theorem strict_open {H A : Type*} [TopologicalSpace H] [Finite A]
    (s : H → A → ℝ) (a : A) (hc : ∀ b, Continuous (fun h => s h b)) :
    IsOpen (strictRegion s a) := by
  classical
  have he : strictRegion s a = ⋂ b : {b : A // b ≠ a}, {h | s h b.1 < s h a} := by
    ext h
    simp only [strictRegion, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
  rw [he]
  exact isOpen_iInter_of_finite (fun b => isOpen_lt (hc b.1) (hc a))

theorem strict_stable {H A : Type*} [TopologicalSpace H] [Finite A]
    (D : H → A) (s : H → A → ℝ) (a : A) (hg : Greedy D s)
    (hc : ∀ b, Continuous (fun h => s h b)) :
    strictRegion s a ⊆ stableRegion D a :=
  interior_maximal (strict_choice D s hg a) (strict_open s a hc)

def Priority {H A : Type*} [LinearOrder A] (D : H → A) (s : H → A → ℝ) : Prop :=
  Greedy D s ∧ ∀ h b, b < D h → s h b < s h (D h)

theorem priority_region {H A : Type*} [LinearOrder A] (D : H → A)
    (s : H → A → ℝ) (hp : Priority D s) (a : A) :
    choiceRegion D a =
      (⋂ b : {b : A // b < a}, {h | s h b.1 < s h a}) ∩
      (⋂ b : {b : A // a < b}, {h | s h b.1 ≤ s h a}) := by
  ext h
  simp only [choiceRegion, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
  constructor
  · intro hd
    subst a
    exact ⟨fun b hb => hp.2 h b hb, fun b _ => hp.1 h b⟩
  · rintro ⟨hl, hr⟩
    rcases lt_trichotomy (D h) a with hh | hh | hh
    · exact False.elim ((not_lt_of_ge (hp.1 h a)) (hl (D h) hh))
    · exact hh
    · exact False.elim ((not_lt_of_ge (hr (D h) hh)) (hp.2 h a hh))

theorem priority_measurable {H A : Type*} [MeasurableSpace H] [Finite A] [LinearOrder A]
    (D : H → A) (s : H → A → ℝ) (hp : Priority D s)
    (hm : ∀ b, Measurable (fun h => s h b)) (a : A) :
    MeasurableSet (choiceRegion D a) := by
  rw [priority_region D s hp a]
  exact MeasurableSet.inter
    (MeasurableSet.iInter (fun b => measurableSet_lt (hm b.1) (hm a)))
    (MeasurableSet.iInter (fun b => measurableSet_le (hm b.1) (hm a)))

theorem strict_measurable {H A : Type*} [MeasurableSpace H] [Finite A]
    (s : H → A → ℝ) (hm : ∀ b, Measurable (fun h => s h b)) (a : A) :
    MeasurableSet (strictRegion s a) := by
  classical
  have he : strictRegion s a = ⋂ b : {b : A // b ≠ a}, {h | s h b.1 < s h a} := by
    ext h
    simp only [strictRegion, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
  rw [he]
  exact MeasurableSet.iInter (fun b => measurableSet_lt (hm b.1) (hm a))

theorem region_eq_iff {H A : Type*} (D D' : H → A) :
    (∀ a, choiceRegion D a = choiceRegion D' a) ↔ D = D' := by
  constructor
  · intro he
    funext h
    have hm : h ∈ choiceRegion D (D h) := rfl
    rw [he] at hm
    exact hm.symm
  · intro he; subst D'; intro a; rfl

theorem observation_region {H A B : Type*} (D : H → A) (o : A → B) (b : B) :
    choiceRegion (o ∘ D) b = ⋃ a : {a : A // o a = b}, choiceRegion D a.1 := by
  ext h
  simp only [choiceRegion, Function.comp_apply, Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
  constructor
  · intro hh; exact ⟨D h, hh, rfl⟩
  · rintro ⟨a, ha, hd⟩; simpa [hd] using ha

/- Paper: Definition 82 "Pairwise and minimum margins" (Section 1.6). -/
def margin {A : Type*} (z : A → ℝ) (a b : A) : ℝ := z a - z b

theorem margin_self {A : Type*} (z : A → ℝ) (a : A) : margin z a a = 0 := by
  simp [margin]

theorem margin_swap {A : Type*} (z : A → ℝ) (a b : A) : margin z a b = -margin z b a := by
  unfold margin; ring

theorem margin_cocycle {A : Type*} (z : A → ℝ) (a b c : A) :
    margin z a b + margin z b c = margin z a c := by
  unfold margin; ring

/- Paper: Definition 82 "Pairwise and minimum margins" (Section 1.6). -/
def competitors {A : Type*} [Fintype A] [DecidableEq A] (a : A) : Finset A :=
  Finset.univ.erase a

/- Paper: Definition 82 "Pairwise and minimum margins" (Section 1.6). -/
def minMargin {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty) : ℝ :=
  (competitors a).inf' hn (margin z a)

theorem minMargin_le {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a b : A) (hn : (competitors a).Nonempty) (hb : b ≠ a) :
    minMargin z a hn ≤ margin z a b := by
  exact Finset.inf'_le _ (by simp [competitors, hb])

theorem le_minMargin {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty) (r : ℝ)
    (hr : ∀ b, b ≠ a → r ≤ margin z a b) : r ≤ minMargin z a hn := by
  apply Finset.le_inf'
  intro b hb
  exact hr b (by simpa [competitors] using hb)

theorem minMargin_attained {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty) :
    ∃ b, b ≠ a ∧ minMargin z a hn = margin z a b := by
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_inf' hn (margin z a)
  exact ⟨b, by simpa [competitors] using hb, he⟩

/- Paper: Lemma 83 "Change of margins" (Section 1.6). -/
theorem minMargin_pos_iff {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty) :
    0 < minMargin z a hn ↔ ∀ b, b ≠ a → z b < z a := by
  constructor
  · intro hp b hb
    have h := minMargin_le z a b hn hb
    unfold margin at h; linarith
  · intro hs
    obtain ⟨b,hb,he⟩ := minMargin_attained z a hn
    rw [he]; unfold margin; linarith [hs b hb]

theorem minMargin_zero_iff {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty) :
    minMargin z a hn = 0 ↔ (∀ b, z b ≤ z a) ∧ ∃ b, b ≠ a ∧ z b = z a := by
  constructor
  · intro hz
    obtain ⟨b,hb,he⟩ := minMargin_attained z a hn
    refine ⟨?_,b,hb,?_⟩
    · intro c
      by_cases hc : c = a
      · simp [hc]
      · have h := minMargin_le z a c hn hc
        unfold margin at h; linarith
    · unfold margin at he; linarith
  · rintro ⟨hmax,b,hb,he⟩
    have h1 := minMargin_le z a b hn hb
    have h2 := le_minMargin z a hn 0 (fun c _ => sub_nonneg.mpr (hmax c))
    unfold margin at h1; linarith

theorem minMargin_neg_iff {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty) :
    minMargin z a hn < 0 ↔ ∃ b, b ≠ a ∧ z a < z b := by
  constructor
  · intro hh
    obtain ⟨b,hb,he⟩ := minMargin_attained z a hn
    exact ⟨b,hb,by unfold margin at he; linarith⟩
  · rintro ⟨b,hb,he⟩
    have hl := minMargin_le z a b hn hb
    unfold margin at hl; linarith

theorem margin_continuous {H A : Type*} [TopologicalSpace H]
    (s : H → A → ℝ) (hc : ∀ a, Continuous (fun h => s h a)) (a b : A) :
    Continuous (fun h => margin (s h) a b) := (hc a).sub (hc b)

theorem minMargin_continuous {H A : Type*} [TopologicalSpace H] [Fintype A] [DecidableEq A]
    (s : H → A → ℝ) (hc : ∀ a, Continuous (fun h => s h a)) (a : A)
    (hn : (competitors a).Nonempty) :
    Continuous (fun h => minMargin (s h) a hn) :=
  Continuous.finset_inf'_apply hn (fun b _ => margin_continuous s hc a b)

theorem minMargin_change_bound {A : Type*} [Fintype A] [DecidableEq A]
    (z w : A → ℝ) (a : A) (hn : (competitors a).Nonempty) (e : ℝ)
    (he : ∀ b, b ≠ a → |margin z a b - margin w a b| ≤ e) :
    |minMargin z a hn - minMargin w a hn| ≤ e := by
  obtain ⟨b,hb,hbmin⟩ := minMargin_attained z a hn
  obtain ⟨c,hc,hcmin⟩ := minMargin_attained w a hn
  have hb1 := minMargin_le w a b hn hb
  have hc1 := minMargin_le z a c hn hc
  have hbe := abs_le.mp (he b hb)
  have hce := abs_le.mp (he c hc)
  apply abs_le.mpr
  constructor <;> linarith

theorem singleton_strict {H A : Type*} [Subsingleton A] (s : H → A → ℝ) (a : A) :
    strictRegion s a = Set.univ := by
  ext h; simp only [strictRegion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro b hb; exact False.elim (hb (Subsingleton.elim b a))

theorem singleton_choice {H A : Type*} [Subsingleton A] (D : H → A) (a : A) :
    choiceRegion D a = Set.univ := by
  ext h; simp only [choiceRegion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact Subsingleton.elim _ _

end LTIntRelease.LTabs.A07
