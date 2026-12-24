/- Chapter 8, Section 8.5 of the paper: "Correspondence in Text Generation".
Theorem 760, Lemma 761, Lemma 762. -/
import LTIntRelease.Chapter08.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P01R
noncomputable section
universe u v w x y z

/-! ### Continuation laws and their refinement -/

/-! ### Theorem 760. Autoregressive correspondence -/

/-- Theorem 760. Autoregressive correspondence. -/
theorem autoregressive_correspondence {S : Type u} [DecidableEq S]
    (P : ContinuationProcess.{u, v} S) (Q : ContinuationProcess.{u, w} S)
    (s₀ : P.State) (z₀ : Q.State) (hlaw : P.law s₀ = Q.law z₀) :
    -- 1. the prefix probabilities and the continuation laws after them coincide
    (∀ t, prefixMass (P.law s₀) t = prefixMass (Q.law z₀) t ∧
      (P.Positive s₀ t → P.law (P.after s₀ t) = Q.law (Q.after z₀ t))) ∧
    -- 2. on a distinguishable covered quotient the behavioral correspondence is preserved
    (∀ {K : Type v} (cls : P.State → K),
      (∀ t t', P.Positive s₀ t → P.Positive s₀ t' →
        (cls (P.after s₀ t) = cls (P.after s₀ t') ↔
          P.law (P.after s₀ t) = P.law (P.after s₀ t'))) →
      (∃! φ : {k // ∃ t, P.Positive s₀ t ∧ cls (P.after s₀ t) = k} ≃
          {q // ∃ t, P.Positive s₀ t ∧ Q.law (Q.after z₀ t) = q},
        ∀ t (ht : P.Positive s₀ t),
          φ ⟨cls (P.after s₀ t), t, ht, rfl⟩ = ⟨Q.law (Q.after z₀ t), t, ht, rfl⟩) ∧
      ∀ t t' a, P.Positive s₀ (t ++ [a]) → P.Positive s₀ (t' ++ [a]) →
        cls (P.after s₀ t) = cls (P.after s₀ t') →
          cls (P.after s₀ (t ++ [a])) = cls (P.after s₀ (t' ++ [a])) ∧
          Q.law (Q.after z₀ (t ++ [a])) = Q.law (Q.after z₀ (t' ++ [a]))) ∧
    -- 3. the laws of the generated texts and of every structural event coincide
    ((∀ t, Q.generated z₀ t = P.law s₀ t) ∧
      ∀ {E : Type w} (B : List S → E → ℝ) (e : E),
        Q.eventProbability z₀ B e = ∑ t ∈ (Q.law z₀).support, Q.law z₀ t * B t e ∧
        Q.eventProbability z₀ B e = ∑ t ∈ (P.law s₀).support, P.law s₀ t * B t e) ∧
    -- 4. if the actual subsequent acts satisfy the conditions of Theorem 752, the internal
    -- correspondence is preserved in its domain
    (∀ text, Q.Positive z₀ text →
      ∀ {T : Type u} {A : LanguageAlgebra.{u, v, w, x, y} T} (M : SiteSystem.{u, v, w, x, y, z} A)
        {V : Type z} [DecidableEq V] (H : SemanticHistory A V) (R : HistoryRealization M H),
      R.Transfer → ∀ phys : ∀ i, Q.State → R.Phys i,
      -- `σ n` tokens of the text are read before the act `n`; reading the tokens up to
      -- `σ (n + 1)` executes the act `n` on the reached state
      ∀ σ : ℕ → ℕ, Monotone σ →
      (∀ n, n < H.length → σ (n + 1) ≤ text.length →
        R.step n (phys n (Q.after z₀ (text.take (σ n)))) =
          some (phys (n + 1) (Q.after z₀ (text.take (σ (n + 1)))))) →
      phys 0 (Q.after z₀ (text.take (σ 0))) ∈ R.admissible 0 →
      ∀ s, R.RepresentsState 0 (phys 0 (Q.after z₀ (text.take (σ 0)))) s →
      ∀ n, n ≤ H.length → σ n ≤ text.length →
        R.RepresentsState n (phys n (Q.after z₀ (text.take (σ n)))) (H.joint.compose n s)) := by
  classical
  have hPQ : ∀ t, P.Positive s₀ t → P.law (P.after s₀ t) = Q.law (Q.after z₀ t) := by
    intro t ht
    have ht' : 0 < prefixMass (Q.law z₀) t := by rw [← hlaw]; exact ht
    ext w
    rw [autoregressive_correspondence_after_law P t s₀ ht w,
      autoregressive_correspondence_after_law Q t z₀ ht' w, hlaw]
  have hgen : ∀ (E : Type w) (B : List S → E → ℝ) (e : E),
      Q.eventProbability z₀ B e = ∑ t ∈ (Q.law z₀).support, Q.law z₀ t * B t e := by
    intro E B e
    unfold ContinuationProcess.eventProbability
    exact Finset.sum_congr rfl (fun t _ => by rw [autoregressive_correspondence_generated Q t z₀])
  refine ⟨fun t => ⟨by rw [hlaw], hPQ t⟩, ?_, ⟨fun t => ?_, ?_⟩, ?_⟩
  · -- item 2
    intro K cls hcls
    have hf : ∃ φ : {k // ∃ t, P.Positive s₀ t ∧ cls (P.after s₀ t) = k} ≃
        {q // ∃ t, P.Positive s₀ t ∧ Q.law (Q.after z₀ t) = q},
        ∀ t (ht : P.Positive s₀ t),
          φ ⟨cls (P.after s₀ t), t, ht, rfl⟩ = ⟨Q.law (Q.after z₀ t), t, ht, rfl⟩ := by
      let f : {k // ∃ t, P.Positive s₀ t ∧ cls (P.after s₀ t) = k} →
          {q // ∃ t, P.Positive s₀ t ∧ Q.law (Q.after z₀ t) = q} :=
        fun k => ⟨Q.law (Q.after z₀ k.2.choose), k.2.choose, k.2.choose_spec.1, rfl⟩
      have key : ∀ (k : {k // ∃ t, P.Positive s₀ t ∧ cls (P.after s₀ t) = k}) t
          (ht : P.Positive s₀ t), k.1 = cls (P.after s₀ t) →
          f k = ⟨Q.law (Q.after z₀ t), t, ht, rfl⟩ := by
        intro k t ht hk
        apply Subtype.ext
        obtain ⟨h1, h2⟩ := k.2.choose_spec
        show Q.law (Q.after z₀ k.2.choose) = Q.law (Q.after z₀ t)
        rw [← hPQ _ h1, ← hPQ _ ht]
        exact (hcls _ _ h1 ht).mp (h2.trans hk)
      have hinj : Function.Injective f := by
        intro k k' hkk
        obtain ⟨h1, h2⟩ := k.2.choose_spec
        obtain ⟨h1', h2'⟩ := k'.2.choose_spec
        have h3 : Q.law (Q.after z₀ k.2.choose) = Q.law (Q.after z₀ k'.2.choose) :=
          congrArg Subtype.val hkk
        rw [← hPQ _ h1, ← hPQ _ h1'] at h3
        apply Subtype.ext
        rw [← h2, ← h2']
        exact (hcls _ _ h1 h1').mpr h3
      have hsurj : Function.Surjective f := by
        rintro ⟨q, t, ht, rfl⟩
        exact ⟨⟨cls (P.after s₀ t), t, ht, rfl⟩, key _ t ht rfl⟩
      exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun t ht => key _ t ht rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨φ, hφ⟩ := hf
      refine ⟨φ, hφ, fun φ' hφ' => Equiv.ext fun x => ?_⟩
      obtain ⟨k, t, ht, rfl⟩ := x
      exact (hφ' t ht).trans (hφ t ht).symm
    · intro t t' a ht ht' hc
      have hpt : P.Positive s₀ t :=
        lt_of_lt_of_le ht (autoregressive_correspondence_prefixMass_le _ (P.nonneg s₀)
          (List.prefix_append t [a]))
      have hpt' : P.Positive s₀ t' :=
        lt_of_lt_of_le ht' (autoregressive_correspondence_prefixMass_le _ (P.nonneg s₀)
          (List.prefix_append t' [a]))
      have hL : P.law (P.after s₀ t) = P.law (P.after s₀ t') := (hcls t t' hpt hpt').mp hc
      have hstep : ∀ t : List S, P.Positive s₀ (t ++ [a]) → P.Positive s₀ t →
          ∀ w, P.law (P.after s₀ (t ++ [a])) w =
            P.law (P.after s₀ t) (a :: w) / prefixMass (P.law (P.after s₀ t)) [a] := by
        intro t ht hpt w
        have h1 : 0 < prefixMass (P.law (P.after s₀ t)) [a] := by
          rw [autoregressive_correspondence_after_prefixMass P t s₀ hpt [a]]
          exact div_pos ht hpt
        rw [autoregressive_correspondence_after_append]
        exact P.refine _ a h1 w
      have hL' : P.law (P.after s₀ (t ++ [a])) = P.law (P.after s₀ (t' ++ [a])) := by
        ext w
        rw [hstep t ht hpt w, hstep t' ht' hpt' w, hL]
      exact ⟨(hcls _ _ ht ht').mpr hL', (hPQ _ ht).symm.trans (hL'.trans (hPQ _ ht'))⟩
  · -- item 3, generated texts
    rw [autoregressive_correspondence_generated Q t z₀, ← hlaw]
  · -- item 3, events
    intro E B e
    refine ⟨hgen E B e, ?_⟩
    rw [hlaw]
    exact hgen E B e
  · -- item 4
    intro text _ T A M V _ H R hT phys σ hσ hstep hadm0 s hs0
    have key : ∀ n, n ≤ H.length → σ n ≤ text.length →
        phys n (Q.after z₀ (text.take (σ n))) ∈ R.admissible n ∧
          R.RepresentsState n (phys n (Q.after z₀ (text.take (σ n)))) (H.joint.compose n s) := by
      intro n
      induction n with
      | zero =>
        intro _ _
        exact ⟨hadm0, hs0⟩
      | succ n ih =>
        intro hn ht
        obtain ⟨hadm, hrep⟩ := ih (by omega) ((hσ (Nat.le_succ n)).trans ht)
        obtain ⟨o, ho, hadm', hrep'⟩ := internal_hom_step hT (show n < H.length by omega) hadm hrep
        have hs := hstep n (by omega) ht
        have h2 : R.step n (phys n (Q.after z₀ (text.take (σ n)))) =
            some (R.next n (phys n (Q.after z₀ (text.take (σ n)))) o) := by
          simp [HistoryRealization.step, ho]
        rw [h2] at hs
        rw [← Option.some.inj hs]
        exact ⟨hadm', hrep'⟩
    exact fun n hn ht => (key n hn ht).2

/-! ### Lemma 761. Availability of natural continuations -/

/-- Lemma 761. Availability of natural continuations. The language is given by a finite set of
realizations with weights `μ` and texts `Y`; a manifestation is a prefix of positive
probability. -/
theorem availability_of_continuations {Ω : Type u} {S : Type v} [Fintype Ω] [DecidableEq S]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (Y : Ω → List S) :
    -- 1. a continuation of positive conditional mass is available to both manifestations
    (∀ (x x' : List S) (h : ℕ), 0 < cylP μ Y x → 0 < cylP μ Y x' →
      (∀ t : List S, t.length ≤ h → contP μ Y x t = contP μ Y x' t) →
      ∀ c : List S, c.length ≤ h → 0 < contP μ Y x c →
        0 < contP μ Y x' c ∧ 0 < cylP μ Y (x ++ c) ∧ 0 < cylP μ Y (x' ++ c) ∧
        ∀ t : List S, t.length ≤ h - c.length →
          contP μ Y (x ++ c) t = contP μ Y (x' ++ c) t) ∧
    -- 2. on a chain of refinements positive conditional masses keep the full prefix natural
    (∀ (x : List S), 0 < cylP μ Y x → ∀ r : List (List S),
      (∀ k (hk : k < r.length), 0 < contP μ Y (x ++ (r.take k).flatten) (r.get ⟨k, hk⟩)) →
        ∀ k ≤ r.length, 0 < cylP μ Y (x ++ (r.take k).flatten)) := by
  refine ⟨?_, ?_⟩
  · intro x x' h _ _ heq c hc hpos
    obtain ⟨_, hpos', hrest⟩ := refine_horizon Y hμ heq hc hpos
    exact ⟨hpos', cylP_pos_of_contP_pos Y hμ hpos, cylP_pos_of_contP_pos Y hμ hpos', hrest⟩
  · intro x hx r hr k
    induction k with
    | zero =>
      intro _
      simpa using hx
    | succ k ih =>
      intro hk
      have hk' : k < r.length := hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := cylP_pos_of_contP_pos Y hμ (hr k hk')
      have e : r.take (k + 1) = r.take k ++ [r.get ⟨k, hk'⟩] := by
        rw [List.take_succ]
        simp [List.getElem?_eq_getElem hk']
      rw [e, List.flatten_append, ← List.append_assoc]
      simpa using h2

/-! ### Lemma 762. Calibrated transitions -/

/-- Lemma 762. Calibrated transitions. The declared domain `D` consists of input classes on which
the composition is defined. -/
theorem calibrated_transitions (W : TransitionWord.{u, v}) (hW : W.Calibrated) (n : ℕ) :
    (∀ a b, W.Projection n a b → W.composite n a = some b) ∧
    ∀ D : Set (W.Cls 0), (∀ a ∈ D, (W.composite n a).isSome) →
      ((∀ a ∈ D, ∀ b, W.Projection n a b ↔ W.composite n a = some b) ↔
        ∀ a ∈ D, ∃ x y, W.π 0 x = a ∧ W.History n x y) := by
  have h1 : ∀ a b, W.Projection n a b → W.composite n a = some b := by
    rintro a b ⟨x, y, hxy, rfl, rfl⟩
    exact calibrated_transitions_history W hW n x y hxy
  refine ⟨h1, fun D hD => ⟨fun h a ha => ?_, fun h a ha b => ⟨h1 a b, fun hb => ?_⟩⟩⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hD a ha)
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (h a ha b).mpr hb
    exact ⟨x, y, rfl, hxy⟩
  · obtain ⟨x, y, hx, hxy⟩ := h a ha
    have hc := calibrated_transitions_history W hW n x y hxy
    rw [hx, hb] at hc
    rw [Option.some.inj hc]
    exact ⟨x, y, hxy, hx, rfl⟩

end
end LTIntRelease.LTInt.Ch8
