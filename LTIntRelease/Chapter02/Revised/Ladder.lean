/- Language and semantic patterns.
Related numbered paper statements: 127, 128, 129, 130, 131, 132, 133. -/
import LTIntRelease.Chapter02.Revised.Recognition
import LTIntRelease.Chapter02.Revised.Contrasts

/-! Additional results for chapter 2 of the paper.
The finite realization law is the existing cylP law; no new language. -/
namespace LTIntRelease.LTInt.P01R
noncomputable section
open Finset

section Ladder
variable {Ω A T U : Type*} [Fintype Ω] [Fintype A] [Fintype T] [Fintype U]
  [DecidableEq A] [DecidableEq T] [DecidableEq U] [DecidableEq Ω]

/- Paper statement 128 (partial). -/
def ladderUnit (types : Ω → ℕ → T) (k : ℕ) (ω : Ω) : Fin k → T :=
  fun i => types ω i.val

/- Paper statement 128 (partial). -/
def ladderTruncate (k : ℕ) (s : Fin (k+1) → T) : Fin k → T :=
  fun i => s i.castSucc

/- Paper statement 129 (partial). -/
theorem ladder_truncate (types : Ω → ℕ → T) (k : ℕ) (ω : Ω) :
    ladderTruncate k (ladderUnit types (k+1) ω) = ladderUnit types k ω := rfl

/-- Finite expected count, M identically distributed observations. -/
theorem expected_repetition (M : ℕ) (p : ℝ) :
    (∑ _ : Fin M, p) = (M : ℝ) * p := by simp

/-- An unfinished prefix of a terminal string has a unique next symbol. -/
theorem prefix_next_unique {x y : List A} (h : x <+: y)
    (hlen : x.length < y.length) : ∃! a, x ++ [a] <+: y := by
  obtain ⟨w, hw⟩ := h
  cases w with
  | nil =>
    simp at hw
    subst y
    exact (lt_irrefl _ hlen).elim
  | cons a w =>
    refine ⟨a, ⟨w, by simpa [List.append_assoc] using hw⟩, ?_⟩
    intro b hb
    rw [← hw] at hb
    have h' := (List.prefix_append_right_inj x).mp hb
    exact (List.cons_prefix_cons.mp h').1

/- Paper statement 127 (partial). -/
/-- A text ends with EOS, so a prefix containing no EOS is unfinished.
The existing cylinder law is partitioned by the next symbol. -/
theorem cylP_sum_next (μ : Ω → ℝ) (Y : Ω → List A) (eos : A)
    (hend : ∀ ω, ∃ w, Y ω = w ++ [eos])
    (x : List A) (hx : eos ∉ x) :
    cylP μ Y x = ∑ a : A, cylP μ Y (x ++ [a]) := by
  classical
  have hn : ∀ ω ∈ cyl Y x, ∃! a, x ++ [a] <+: Y ω := by
    intro ω hω
    have hp : x <+: Y ω := by simpa [cyl] using hω
    apply prefix_next_unique hp
    apply lt_of_le_of_ne hp.length_le
    intro he
    have hxy := hp.eq_of_length he
    obtain ⟨w, hw⟩ := hend ω
    apply hx
    rw [hxy, hw]
    simp
  let next : Ω → A := fun ω => if h : ω ∈ cyl Y x then
    Classical.choose (hn ω h).exists else eos
  have hnext : ∀ ω (h : ω ∈ cyl Y x), x ++ [next ω] <+: Y ω := by
    intro ω h
    simpa [next, h] using (Classical.choose_spec (hn ω h).exists)
  have hf : ∀ a : A, (cyl Y x).filter (fun ω => next ω = a) = cyl Y (x ++ [a]) := by
    intro a
    ext ω
    constructor
    · intro hm
      obtain ⟨hω, ha⟩ := mem_filter.mp hm
      have hp := hnext ω hω
      rw [ha] at hp
      simpa [cyl] using hp
    · intro hm
      have hp : x ++ [a] <+: Y ω := by simpa [cyl] using hm
      have hω : ω ∈ cyl Y x := cyl_append_subset Y x [a] hm
      obtain ⟨b, hb, hu⟩ := hn ω hω
      exact mem_filter.mpr ⟨hω, (hu _ (hnext ω hω)).trans (hu _ hp).symm⟩
  unfold cylP
  rw [← Finset.sum_fiberwise (cyl Y x) next μ]
  simp_rw [hf]

/- Paper statement 130 (partial). -/
/-- The upper unit is a pair of the previous unit and its refinement.
Use the proved type-mass marginalization rather than duplicating it. -/
def positiveRefinements (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (x : List A) (t : T) : Finset U :=
  univ.filter fun u => 0 < resMass μ Y lower upper x t u

/- Paper statement 128 (partial). -/
def nestingMultiplicity (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (t : T) : ℕ :=
  (positiveRefinements μ Y lower upper [] t).card

/- Paper statements 129 (partial), 131 (partial). -/
theorem ladder_mass_marginal (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (x : List A) (t : T) :
    typeMass μ Y lower x t = ∑ u ∈ univ.image upper, resMass μ Y lower upper x t u :=
  typeMass_eq_sum μ Y lower upper x t

/- Paper statement 129 (partial). -/
theorem ladder_mass_lower_ge (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (hn : ∀ ω, 0 ≤ μ ω)
    (x : List A) (t : T) (u : U) :
    resMass μ Y lower upper x t u ≤ typeMass μ Y lower x t := by
  unfold resMass typeMass
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hn ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.1⟩

/- Paper statement 131 (partial). -/
/-- Refinements of a fixed lower unit never increase under textual continuation. -/
theorem refinements_mono (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (hn : ∀ ω, 0 ≤ μ ω)
    (x w : List A) (t : T) :
    positiveRefinements μ Y lower upper (x ++ w) t ⊆
      positiveRefinements μ Y lower upper x t := by
  intro u hu
  simp only [positiveRefinements, mem_filter, mem_univ, true_and] at hu ⊢
  exact lt_of_lt_of_le hu (resMass_mono Y lower upper hn x w t u)

/- Paper statement 131 (partial). -/
theorem refinements_count_le (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (hn : ∀ ω, 0 ≤ μ ω)
    (x : List A) (t : T) :
    (positiveRefinements μ Y lower upper x t).card ≤
      nestingMultiplicity μ Y lower upper t := by
  unfold nestingMultiplicity
  apply Finset.card_le_card
  simpa using refinements_mono μ Y lower upper hn [] x t

/- Paper statements 131 (partial), 132 (full). -/
/-- Joint conditional type and next refinement, with zero mass convention. -/
theorem ladder_conditional_factor (μ : Ω → ℝ) (Y : Ω → List A)
    (lower : Ω → T) (upper : Ω → U) (hn : ∀ ω, 0 ≤ μ ω)
    (x : List A) (t : T) (u : U) :
    resMass μ Y lower upper x t u / cylP μ Y x =
      postType μ Y lower x t *
        condLaw μ Y lower x t (univ.filter (fun ω => upper ω = u)) := by
  rw [condTerm Y lower hn]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [resMass, mem_filter, mem_inter, mem_univ, true_and]
  tauto

/- Paper statement 132 (full). -/
/-- Next symbol law is a mixture over the independently defined unit. -/
theorem next_mixture (μ : Ω → ℝ) (Y : Ω → List A)
    (unit : Ω → T) (hn : ∀ ω, 0 ≤ μ ω) (x : List A) (a : A) :
    contP μ Y x [a] = ∑ t ∈ univ.image unit,
      postType μ Y unit x t * condLaw μ Y unit x t (cyl Y (x ++ [a])) := by
  rw [← future_mixture Y unit hn]
  unfold contP condP cylP
  rw [inter_eq_right.mpr (cyl_append_subset Y x [a])]

end Ladder

section Interpretation
variable {W S Ω : Type*} [Fintype W] [Fintype S] [Fintype Ω]
  [DecidableEq W] [DecidableEq S]

/- Paper statement 133 (partial). -/
/-- A finite stochastic interpretation, with Option.none for a non-language string. -/
def interpretation (μ : Ω → ℝ) (text : Ω → W) (unit : Ω → S)
    (w : W) (s : Option S) : ℝ :=
  if h : push text μ w = 0 then (if s = none then 1 else 0)
  else push (fun ω => (text ω, some (unit ω))) μ (w,s) / push text μ w

/- Paper statement 133 (partial). -/
/-- Apply the same independent language interpretation to either continuation law. -/
def interpreted (κ : W → S → ℝ) (p : W → ℝ) (s : S) : ℝ :=
  ∑ w, p w * κ w s

/- Paper statement 133 (partial). -/
theorem interpreted_sum (κ : W → S → ℝ) (p : W → ℝ)
    (hκ : ∀ w, ∑ s, κ w s = 1) :
    ∑ s, interpreted κ p s = ∑ w, p w := by
  unfold interpreted
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hκ, mul_one]

end Interpretation
end
end LTIntRelease.LTInt.P01R
