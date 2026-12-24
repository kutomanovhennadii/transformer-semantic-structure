/- Section G.3 (How the Observation Is Chosen): Proposition 820, Corollary 823, Lemmas 824 and 825, Proposition 826,
Corollary 827, Proposition 828, Corollary 829. Propositions 821 and 822 are known facts. -/
import LTIntRelease.AppendixG.Section03.Lemmas

namespace LTIntRelease.LTInt.AppG
open Finset P01R Ch2
noncomputable section
universe u v w

/-! ### Proposition 820. Residual observation -/

/-- Proposition 820 (Residual observation). Let `R j = R (j + 1) ∘ T j`.
1. The transition `T j` preserves the distances of the responses.
2. It induces a map of the quotient of `S j` by equality of the responses `R j` into the next quotient; this map is
   injective and preserves the distance of the responses, so it is an isometry onto its image.
3. For local comparison errors `e j` along the actual modified trace the finite defect is at most their sum. -/
theorem residual_observation {Y : Type*} [PseudoMetricSpace Y] (S : ℕ → Type*) (T : ∀ j, S j → S (j + 1))
    (R : ∀ j, S j → Y) (hR : ∀ j a, R j a = R (j + 1) (T j a)) :
    (∀ j a b, dist (R j a) (R j b) = dist (R (j + 1) (T j a)) (R (j + 1) (T j b))) ∧
    (∀ j, ∃ Φ : Quotient (Setoid.ker (R j)) → Quotient (Setoid.ker (R (j + 1))),
      (∀ a, Φ (Quotient.mk _ a) = Quotient.mk _ (T j a)) ∧ Function.Injective Φ ∧
      ∀ a b, dist (Quotient.lift (R (j + 1)) (fun _ _ h => h) (Φ a)) (Quotient.lift (R (j + 1)) (fun _ _ h => h) (Φ b)) =
        dist (Quotient.lift (R j) (fun _ _ h => h) a) (Quotient.lift (R j) (fun _ _ h => h) b)) ∧
    ∀ (A : ∀ j, S j → S j) (x : ∀ j, S j), (∀ j, x (j + 1) = T j (x j)) → ∀ (e : ℕ → ℝ) (n : ℕ),
      (∀ j < n, dist (R (j + 1) (T j (A j (x j)))) (R (j + 1) (A (j + 1) (T j (x j)))) ≤ e j) →
      dist (R 0 (A 0 (x 0))) (R n (A n (x n))) ≤ ∑ j ∈ range n, e j := by
  refine ⟨fun j a b => (P05.readerFactor_transport S T R hR j a b).2, fun j => ?_, fun A x hx e n he => ?_⟩
  · refine ⟨Quotient.lift (fun a => Quotient.mk _ (T j a)) fun a b hab => ?_, fun _ => rfl, ?_, ?_⟩
    · exact Quotient.sound ((P05.readerFactor_transport S T R hR j a b).1.1 hab)
    · intro a b
      refine Quotient.inductionOn₂ a b fun a b hab => ?_
      exact Quotient.sound ((P05.readerFactor_transport S T R hR j a b).1.2 (Quotient.exact hab))
    · intro a b
      refine Quotient.inductionOn₂ a b fun a b => ?_
      exact (P05.readerFactor_transport S T R hR j a b).2.symm
  · exact (P05.readerFactor_defect_chain S T R hR A x hx n).trans
      (sum_le_sum fun j hj => he j (mem_range.1 hj))

/-! ### Corollary 823. Ambiguity of normalization -/

/-- Corollary 823 (Ambiguity of normalization). For kernels `K`, `L` with positive row sums the identity
`Φ_K = Φ_L` on all distributions, `Φ_K(p) = pK / (pK 1)`, means either a common positive scale of the kernels or one
and the same normalized row in all rows of both kernels. -/
theorem ambiguity_of_normalization {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] (K L : Matrix S T ℝ)
    (hK : ∀ s, 0 < ∑ t, K s t) (hL : ∀ s, 0 < ∑ t, L s t) :
    (∀ p, IsDist p → fragOp K p = fragOp L p) ↔
      (∃ c : ℝ, 0 < c ∧ K = c • L) ∨ ∃ r : T → ℝ, ∀ s, normRow K s = r ∧ normRow L s = r :=
  fragOp_identification K L hK hL

section Language
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg PT : Type w} {Fill : PT → Type w}
  (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-! ### Lemma 824. Continuation and type -/

/-- Lemma 824 (Continuation and type). For a positive mass of the continuation the unique possible type is preserved.
If the probability of the type `p` is at least `1 - ε`, the probability of any future event `E` deviates from the
prediction under this type by at most `ε`. -/
theorem continuation_and_type (x : List Sym) (hx : 0 < L.P x) (p : PT) :
    (∀ y, 0 < L.P (x ++ y) → L.ExactlyRecognized x p → L.ExactlyRecognized (x ++ y) p) ∧
    ∀ ε, L.RecognizedWithReliability x p ε → ∀ E : Finset L.Ω, |L.postProb x E - L.typeLaw x p E| ≤ ε := by
  classical
  refine ⟨fun y hy h => (posterior_distribution L x y hx hy).1.2.2.2.2.1 p h, fun ε h E => ?_⟩
  have h1 : 1 - ε ≤ L.postType x p := h
  rw [FiniteLanguage.postType_eq] at h1
  have h2 := P01R.future_close L.str L.ptype L.μ_nonneg x p E hx
  exact h2.trans (by linarith)

/-! ### Lemma 825. Simultaneous protection up to the horizon -/

open Classical in
/-- Lemma 825 (Simultaneous protection up to the horizon). At a prefix `x` of positive mass let the probability of the
type `p` be at least `1 - ε`. The nested observations are the first `t` symbols of the text. The probability, given
`x`, of at least one drop of the probability of the type to `1 - δ` or below up to the horizon `N` is at most
`ε / δ`. -/
theorem simultaneous_protection (x : List Sym) (hx : 0 < L.P x) (p : PT) {ε δ : ℝ} (hδ : 0 < δ)
    (hr : L.RecognizedWithReliability x p ε) :
    (∑ ω ∈ (L.cyl x).filter (fun ω => ∃ t ∈ Icc x.length N,
      L.postAt (univ.filter fun ω' => L.ptype ω' = p) t ω ≤ 1 - δ), L.μ ω) / L.P x ≤ ε / δ := by
  refine Ch2.early_recognition_stable L (univ.filter fun ω' => L.ptype ω' = p) x hx hδ ?_
  have h1 : 1 - ε ≤ L.postType x p := hr
  rw [FiniteLanguage.postType_eq] at h1
  have h2 := P05.cylinder_type_mass L.μ L.str L.ptype p x
  unfold P01R.postType at h1
  rw [← h2] at h1
  convert h1 using 2

/-! ### Proposition 826. Recognition by tests -/

/-- Proposition 826 (Recognition by tests). `Bt j` are the events of the tests, `Cs q` the nonempty set of admissible
probability vectors of the type `q`; the sets of different types are at distance at least `γ` in the max norm, and the
vector of conditional probabilities for the true type `p` lies in its set. For a response error `η` and a type
uncertainty `ε` with `2 (ε + η) < γ` the type `p` is the unique nearest one. -/
theorem recognition_by_tests (x : List Sym) (hx : 0 < L.P x) {J : Type*} [Fintype J] (Bt : J → Finset L.Ω)
    (Cs : PT → Set (J → ℝ)) (hne : ∀ q, (Cs q).Nonempty) {γ ε η : ℝ}
    (hsep : ∀ q q', q ≠ q' → ∀ y ∈ Cs q, ∀ z ∈ Cs q', γ ≤ dist y z) (p : PT)
    (hp : (fun j => L.typeLaw x p (Bt j)) ∈ Cs p) (hr : L.RecognizedWithReliability x p ε) (E : J → ℝ)
    (hE : dist E (fun j => L.postProb x (Bt j)) ≤ η) (hγ : 2 * (ε + η) < γ) :
    ∀ q, q ≠ p → Metric.infDist E (Cs p) < Metric.infDist E (Cs q) := by
  classical
  intro q hq
  have h1 : 1 - ε ≤ L.postType x p := hr
  rw [FiniteLanguage.postType_eq] at h1
  exact P01R.type_tests_unique L.str L.ptype L.μ_nonneg Bt x hx Cs p hp hne hsep h1 E hE hγ q hq

/-! ### Corollary 827. Preservation of recognition -/

open Classical in
/-- Corollary 827 (Preservation of recognition). At the prefix `x` the probability of the type `p` is at least `1 - ε`.
At every attainable prefix `y`, the first `t` symbols of a text that continues `x`, the test conditions hold: the
vector of conditional probabilities of the type lies in its set, the sets are nonempty and separated by `γ`, the
response error is at most `η`, and `2 (δ + η) < γ`. Then with probability at least `1 - ε / δ`, given `x`, the type is
the unique nearest one at all these steps of the observed path. -/
theorem preservation_of_recognition (x : List Sym) (hx : 0 < L.P x) (p : PT) {ε δ η γ : ℝ} (hδ : 0 < δ)
    (hγ : 2 * (δ + η) < γ) (hr : L.RecognizedWithReliability x p ε) {J : Type*} [Fintype J]
    (Bt : ℕ → List Sym → J → Finset L.Ω) (Cs : ℕ → List Sym → PT → Set (J → ℝ)) (E : ℕ → List Sym → J → ℝ)
    (h : ∀ ω ∈ L.cyl x, ∀ t ∈ Icc x.length N, t ≤ (L.str ω).length →
      (fun j => L.typeLaw ((L.str ω).take t) p (Bt t ((L.str ω).take t) j)) ∈ Cs t ((L.str ω).take t) p ∧
      (∀ q, (Cs t ((L.str ω).take t) q).Nonempty) ∧
      (∀ q q', q ≠ q' → ∀ a ∈ Cs t ((L.str ω).take t) q, ∀ b ∈ Cs t ((L.str ω).take t) q', γ ≤ dist a b) ∧
      dist (E t ((L.str ω).take t)) (fun j => L.postProb ((L.str ω).take t) (Bt t ((L.str ω).take t) j)) ≤ η) :
    1 - ε / δ ≤ (∑ ω ∈ (L.cyl x).filter (fun ω => ∀ t ∈ Icc x.length N, t ≤ (L.str ω).length →
      ∀ q, q ≠ p → Metric.infDist (E t ((L.str ω).take t)) (Cs t ((L.str ω).take t) p) <
        Metric.infDist (E t ((L.str ω).take t)) (Cs t ((L.str ω).take t) q)), L.μ ω) / L.P x := by
  have h1 : 1 - ε ≤ L.postType x p := hr
  rw [FiniteLanguage.postType_eq] at h1
  have h2 := P05.stable_observed_type L.μ L.str L.ptype L.μ_nonneg p x hx ε δ η γ hδ hγ h1 N Bt Cs E
    (fun ω hω hpos t ht hlen => by
      have hcyl : ω ∈ P01R.cyl L.str ((L.str ω).take t) :=
        mem_filter.2 ⟨mem_univ _, List.take_prefix _ _⟩
      have hP : 0 < P01R.cylP L.μ L.str ((L.str ω).take t) :=
        lt_of_lt_of_le hpos (single_le_sum (f := L.μ) (fun ω' _ => L.μ_nonneg ω') hcyl)
      exact ⟨hP, h ω hω t ht hlen⟩)
  exact h2

end Language

/-! ### Proposition 828. At which step the responses diverge -/

open Classical in
/-- Proposition 828 (At which step the responses diverge). Two laws `Q`, `Q'` on the texts of length `l ≥ 1` differ by
`d > 0` on an event `E`. Then at some step `j`, given a common attainable past `u`, the total variation of the
conditional laws is at least `1 - (1 - d)^(1/l) ≥ d / l`. For an identical first law and `l ≥ 2` such a step exists
among the remaining ones with the exponent `1 / (l - 1)` and, in particular, with the threshold `d / (l - 1)`. -/
theorem step_of_divergence {α : Type u} [Fintype α] (l : ℕ) (hl : 1 ≤ l) (Q Q' : List α → ℝ) (hQ : ∀ w, 0 ≤ Q w)
    (hQ' : ∀ w, 0 ≤ Q' w) (h1 : wsum l Q = 1) (h1' : wsum l Q' = 1) (E : Set (List α)) {d : ℝ} (hd : 0 < d)
    (hE : |wsum l (fun w => if w ∈ E then Q w else 0) - wsum l (fun w => if w ∈ E then Q' w else 0)| = d) :
    (∃ (j : ℕ) (u : List α), 1 ≤ j ∧ j ≤ l ∧ u.length = j - 1 ∧ 0 < pmass l Q u ∧ 0 < pmass l Q' u ∧
      1 - (1 - d) ^ ((1 : ℝ) / l) ≤ Dstep l Q Q' u ∧ d / l ≤ 1 - (1 - d) ^ ((1 : ℝ) / l)) ∧
    (cond1 l Q [] = cond1 l Q' [] → 2 ≤ l →
      ∃ (j : ℕ) (u : List α), 2 ≤ j ∧ j ≤ l ∧ u.length = j - 1 ∧ 0 < pmass l Q u ∧ 0 < pmass l Q' u ∧
        1 - (1 - d) ^ ((1 : ℝ) / ((l : ℝ) - 1)) ≤ Dstep l Q Q' u ∧
        d / ((l : ℝ) - 1) ≤ 1 - (1 - d) ^ ((1 : ℝ) / ((l : ℝ) - 1))) := by
  have h2 : tvW l Q' Q = tvW l Q Q' := by
    unfold tvW
    simp only [abs_sub_comm]
  have h3 : d ≤ tvW l Q Q' := by
    rw [← hE]
    refine abs_le'.2 ⟨event_le_tvW l Q Q' (h1.trans h1'.symm) E, ?_⟩
    have h4 := event_le_tvW l Q' Q (h1'.trans h1.symm) E
    rw [h2] at h4
    linarith
  obtain ⟨-, h4, h5⟩ := late_contrast_lemma l hl Q Q' hQ hQ' h1 h1'
  exact ⟨h4 d hd.le h3, fun hc hl2 => h5 hc hl2 d hd.le h3⟩

/-! ### Corollary 829. First access to old memory -/

/-- Corollary 829 (First access to old memory). `z j` is the tuple of all states of the new positions before the step
`j`. A step reads the old memory only through the marked access: with the query `query j (z j)`, the new keys and
values `newKV j (z j)` and the old memory `old j` it computes `att` and then `post`. All these maps and the initial
state coincide in the two computations.
1. If the computations `z` with the memory `old` and `z'` with the memory `old'` differ, then there is a step before
   which all states, queries, new keys and values coincide and at which the responses to the old memory differ.
2. After the complete substitution of the old memory the computation coincides with that of the donor. -/
theorem first_access_to_old_memory {X K A B H : Type*} (query : ℕ → X → A) (newKV : ℕ → X → B)
    (att : ℕ → A → B → K → H) (post : ℕ → X → H → X) (old old' : ℕ → K) (z z' : ℕ → X) (h0 : z 0 = z' 0)
    (hz : ∀ j, z (j + 1) = post j (z j) (att j (query j (z j)) (newKV j (z j)) (old j)))
    (hz' : ∀ j, z' (j + 1) = post j (z' j) (att j (query j (z' j)) (newKV j (z' j)) (old' j))) :
    (∀ n, z n ≠ z' n → ∃ j < n, (∀ i ≤ j, z i = z' i) ∧ query j (z j) = query j (z' j) ∧
      newKV j (z j) = newKV j (z' j) ∧
      att j (query j (z j)) (newKV j (z j)) (old j) ≠ att j (query j (z' j)) (newKV j (z' j)) (old' j) ∧
      old j ≠ old' j) ∧
    ∀ s : ℕ → X, s 0 = z 0 →
      (∀ j, s (j + 1) = post j (s j) (att j (query j (s j)) (newKV j (s j)) (old' j))) → ∀ j, s j = z' j := by
  refine ⟨fun n hn => ?_, fun s hs0 hs j => ?_⟩
  · obtain ⟨j, hj, h1, h2, h3, h4, h5⟩ :=
      P05.first_old_cache_read (N := n) z z' old old' query newKV att post h0 hn hz hz'
    refine ⟨j, hj, h1, h2, h3, ?_, h5⟩
    rw [← h2, ← h3]
    exact h4
  · induction j with
    | zero => exact hs0.trans h0
    | succ j ih => rw [hs, hz', ih]

end
end LTIntRelease.LTInt.AppG
