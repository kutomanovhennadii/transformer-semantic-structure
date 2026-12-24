/- Auxiliary lemmas for the proofs of Section 8.5 of the paper. They are not statements of the paper;
the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter08.Section05.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P01R
noncomputable section
universe u v w x y z

/-! ### Theorem 760. Autoregressive correspondence -/

/-- The mass of the continuations that begin with a given string is nonnegative. -/
theorem autoregressive_correspondence_prefixMass_nonneg {S : Type u} [DecidableEq S]
    (p : List S →₀ ℝ) (hp : ∀ t, 0 ≤ p t) (a : List S) : 0 ≤ prefixMass p a :=
  Finset.sum_nonneg (fun t _ => hp t)

/-- A longer prefix has a smaller mass. -/
theorem autoregressive_correspondence_prefixMass_le {S : Type u} [DecidableEq S]
    (p : List S →₀ ℝ) (hp : ∀ t, 0 ≤ p t) {a b : List S} (hab : a <+: b) :
    prefixMass p b ≤ prefixMass p a := by
  unfold prefixMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hp t)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, hab.trans ht.2⟩

/-- The value of the law at a string is at most the mass of any of its prefixes. -/
theorem autoregressive_correspondence_law_le {S : Type u} [DecidableEq S]
    (p : List S →₀ ℝ) (hp : ∀ t, 0 ≤ p t) {a u : List S} (h : a <+: u) :
    p u ≤ prefixMass p a := by
  by_cases hu : u ∈ p.support
  · unfold prefixMass
    exact Finset.single_le_sum (f := fun t => p t) (fun t _ => hp t)
      (Finset.mem_filter.mpr ⟨hu, h⟩)
  · have h0 : p u = 0 := by
      by_contra hne
      exact hu (Finsupp.mem_support_iff.mpr hne)
    rw [h0]
    exact autoregressive_correspondence_prefixMass_nonneg p hp a

/-- The masses of the prefixes after one update are the shifted masses divided by the mass of
the token. -/
theorem autoregressive_correspondence_update_prefixMass {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) (s : P.State) (a : S)
    (hpos : 0 < prefixMass (P.law s) [a]) (t : List S) :
    prefixMass (P.law (P.update s a)) t = prefixMass (P.law s) (a :: t) / prefixMass (P.law s) [a] := by
  have key : ∑ u ∈ (P.law (P.update s a)).support.filter (fun u => t <+: u), P.law s (a :: u) =
      prefixMass (P.law s) (a :: t) := by
    unfold prefixMass
    refine Finset.sum_bij_ne_zero (fun u _ _ => a :: u) ?_ ?_ ?_ ?_
    · intro u hu hne
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hu ⊢
      refine ⟨hne, ?_⟩
      obtain ⟨l, hl⟩ := hu.2
      exact ⟨l, by rw [List.cons_append, hl]⟩
    · intro u₁ _ _ u₂ _ _ h
      exact (List.cons.inj h).2
    · intro v hv hne
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hv
      obtain ⟨l, rfl⟩ := hv.2
      refine ⟨t ++ l, ?_, ?_, rfl⟩
      · simp only [Finset.mem_filter, Finsupp.mem_support_iff]
        refine ⟨?_, ⟨l, rfl⟩⟩
        rw [P.refine _ _ hpos]
        exact div_ne_zero hne hpos.ne'
      · exact hne
    · intro u _ _
      rfl
  have h1 : prefixMass (P.law (P.update s a)) t =
      (∑ u ∈ (P.law (P.update s a)).support.filter (fun u => t <+: u), P.law s (a :: u)) /
        prefixMass (P.law s) [a] := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun u _ => P.refine s a hpos u)
  rw [h1, key]

/-- A positive string after one token leaves a positive token and a positive remainder. -/
theorem autoregressive_correspondence_pos_update {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) (s : P.State) (a : S) (t : List S)
    (h : 0 < prefixMass (P.law s) (a :: t)) :
    0 < prefixMass (P.law s) [a] ∧ 0 < prefixMass (P.law (P.update s a)) t := by
  have h1 : 0 < prefixMass (P.law s) [a] :=
    lt_of_lt_of_le h (autoregressive_correspondence_prefixMass_le _ (P.nonneg s) ⟨t, rfl⟩)
  refine ⟨h1, ?_⟩
  rw [autoregressive_correspondence_update_prefixMass P s a h1 t]
  exact div_pos h h1

/-- The masses of the prefixes after a positive string. -/
theorem autoregressive_correspondence_after_prefixMass {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) :
    ∀ (t : List S) (s : P.State), 0 < prefixMass (P.law s) t → ∀ u,
      prefixMass (P.law (P.after s t)) u =
        prefixMass (P.law s) (t ++ u) / prefixMass (P.law s) t := by
  intro t
  induction t with
  | nil =>
    intro s _ u
    show prefixMass (P.law s) u = prefixMass (P.law s) ([] ++ u) / prefixMass (P.law s) []
    rw [P.total s, List.nil_append, div_one]
  | cons a t ih =>
    intro s h u
    obtain ⟨h1, h2⟩ := autoregressive_correspondence_pos_update P s a t h
    have e : P.after s (a :: t) = P.after (P.update s a) t := rfl
    rw [e, ih (P.update s a) h2 u, autoregressive_correspondence_update_prefixMass P s a h1 (t ++ u),
      autoregressive_correspondence_update_prefixMass P s a h1 t, List.cons_append]
    have h3 : prefixMass (P.law s) [a] ≠ 0 := h1.ne'
    have h4 : prefixMass (P.law s) (a :: t) ≠ 0 := h.ne'
    field_simp

/-- The law after a positive string. -/
theorem autoregressive_correspondence_after_law {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) :
    ∀ (t : List S) (s : P.State), 0 < prefixMass (P.law s) t → ∀ w,
      P.law (P.after s t) w = P.law s (t ++ w) / prefixMass (P.law s) t := by
  intro t
  induction t with
  | nil =>
    intro s _ w
    show P.law s w = P.law s ([] ++ w) / prefixMass (P.law s) []
    rw [P.total s, List.nil_append, div_one]
  | cons a t ih =>
    intro s h w
    obtain ⟨h1, h2⟩ := autoregressive_correspondence_pos_update P s a t h
    have e : P.after s (a :: t) = P.after (P.update s a) t := rfl
    rw [e, ih (P.update s a) h2 w, P.refine s a h1 (t ++ w),
      autoregressive_correspondence_update_prefixMass P s a h1 t, List.cons_append]
    have h3 : prefixMass (P.law s) [a] ≠ 0 := h1.ne'
    have h4 : prefixMass (P.law s) (a :: t) ≠ 0 := h.ne'
    field_simp

/-- The generation probability of a text is the law of the process. -/
theorem autoregressive_correspondence_generated {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) :
    ∀ (t : List S) (z : P.State), P.generated z t = P.law z t := by
  intro t
  induction t with
  | nil => intro z; rfl
  | cons a t ih =>
    intro z
    rw [ContinuationProcess.generated, ih]
    rcases (autoregressive_correspondence_prefixMass_nonneg _ (P.nonneg z) [a]).lt_or_eq with h | h
    · rw [P.refine z a h t]
      field_simp
    · have hle := autoregressive_correspondence_law_le (P.law z) (P.nonneg z)
        (show [a] <+: a :: t from ⟨t, rfl⟩)
      rw [← h] at hle
      have h0 : P.law z (a :: t) = 0 := le_antisymm hle (P.nonneg z _)
      rw [← h, zero_mul, h0]

/-- One token after a string is the update of the state after the string. -/
theorem autoregressive_correspondence_after_append {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) (s : P.State) (t : List S) (a : S) :
    P.after s (t ++ [a]) = P.update (P.after s t) a := by
  simp [ContinuationProcess.after, List.foldl_append]

/-! ### Lemma 762. Calibrated transitions -/

/-- An actual history of a calibrated word projects onto the graph of the composition. -/
theorem calibrated_transitions_history (W : TransitionWord.{u, v}) (hW : W.Calibrated) :
    ∀ (n : ℕ) (x : W.State 0) (y : W.State n), W.History n x y →
      W.composite n (W.π 0 x) = some (W.π n y) := by
  intro n
  induction n with
  | zero =>
    intro x y h
    cases h
    rfl
  | succ n ih =>
    intro x y h
    obtain ⟨z, hz, ht⟩ := h
    show (W.composite n (W.π 0 x)).bind (W.action n) = _
    rw [ih x z hz]
    exact hW n z y ht

end
end LTIntRelease.LTInt.Ch8
