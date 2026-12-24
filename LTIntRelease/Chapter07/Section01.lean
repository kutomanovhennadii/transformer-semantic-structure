/- Chapter 7, Section 7.1 of the paper: "Content, attainable interface and the action of the reader". The statements in
the order of the paper. -/
import LTIntRelease.Chapter02.Section10.Definitions
import LTIntRelease.Chapter04.Section02.Lemmas
import LTIntRelease.Chapter07.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset
open Ch4 (eqRel IsCarrier isCarrier_iff)
open Ch2 (FragmentKernel IsMoorePenrose eucl wnorm kmap kmap_sub)
noncomputable section
universe u v w z

/-! ### Proposition 679. Information criterion on the complete boundary -/

/-- Proposition 679 (Information criterion on the complete boundary). `K_V` is `eqRel V`, and the inclusion of the
relations is `≤`. The reading `R` is computed from the state `Z` by `r`, the response is `Y = G(R)`. -/
theorem information_criterion {D : Type u} {State : Type v} {Reading : Type w} {Sig : Type z} (Z : D → State)
    (r : State → Reading) (R : D → Reading) (hR : ∀ x, R x = r (Z x)) (G : Reading → Sig) (Y : D → Sig)
    (hY : ∀ x, Y x = G (R x)) (P : D → Sig) :
    -- 1. exact learning
    ((∀ x, Y x = P x) → eqRel Z ≤ eqRel R ∧ eqRel R ≤ eqRel P) ∧
    -- 2. the unique consistent map of the images
    (eqRel R ≤ eqRel P ↔ ∃! f : Set.range R → Set.range P, ∀ x, f ⟨R x, x, rfl⟩ = ⟨P x, x, rfl⟩) ∧
    -- 3. an accessible sufficient intermediate carrier
    ∀ {Q : Type*} (I : D → Q), IsCarrier R P I ↔ eqRel R ≤ eqRel I ∧ eqRel I ≤ eqRel P := by
  refine ⟨fun h => ⟨fun {a b} hab => ?_, fun {a b} hab => ?_⟩, ⟨fun h => ?_, ?_⟩, fun I => isCarrier_iff R P I⟩
  · show R a = R b
    rw [hR, hR, show Z a = Z b from hab]
  · show P a = P b
    rw [← h, ← h, hY, hY, show R a = R b from hab]
  · refine ⟨fun y => ⟨P y.2.choose, y.2.choose, rfl⟩, fun x => Subtype.ext ?_, fun f hf => funext ?_⟩
    · have h1 : R (⟨R x, x, rfl⟩ : Set.range R).2.choose = R x := (⟨R x, x, rfl⟩ : Set.range R).2.choose_spec
      exact h h1
    · rintro ⟨_, x, rfl⟩
      have h1 : R (⟨R x, x, rfl⟩ : Set.range R).2.choose = R x := (⟨R x, x, rfl⟩ : Set.range R).2.choose_spec
      exact (hf x).trans (Subtype.ext (h h1).symm)
  · rintro ⟨f, hf, -⟩ a b hab
    have h1 : (⟨R a, a, rfl⟩ : Set.range R) = ⟨R b, b, rfl⟩ := Subtype.ext hab
    have h2 := (hf a).symm.trans ((congrArg f h1).trans (hf b))
    exact congrArg Subtype.val h2

/-! ### Proposition 680. Refinement by the continuation law -/

/-- Proposition 680 (Refinement by the continuation law).

`M.state p` is an attained live state; `h + 1` is its residual horizon, so that `h` symbols remain after `a`. The first
two statements identify the law: the admissible completions have the total mass one, and the law of the live state is
the law of the text. The step is admissible if `a` is not the end symbol. In item 1 an event is a finite set `W` of
words of the residual continuation; the type of an event is a label of its words and does not change. In item 2 the
signature contains the probabilities of all prefix events of length at most `h`; the case of one symbol `u = [a]` gives
the passage from `h` to `h - 1`. -/
theorem refinement_by_the_continuation_law {A : Type u} {State : Type v} [Fintype A] [DecidableEq A]
    (M : LiveModel A State) (eos : A) :
    (∀ (h : ℕ) z, ∑ v ∈ completions eos h, M.wordLaw z v = 1) ∧
    (∀ p w, M.wordLaw (M.state p) w = textLaw M.law p w) ∧
    -- 1. the update
    (∀ (h : ℕ) (p : List A) (a : A), a ≠ eos → 0 < M.firstMass eos h (M.state p) a →
      M.step (M.state p) a = M.state (p ++ [a]) ∧ ∀ W : Finset (List A),
        ∑ w ∈ W, M.wordLaw (M.step (M.state p) a) w =
          (∑ w ∈ W, M.wordLaw (M.state p) (a :: w)) / M.firstMass eos h (M.state p) a) ∧
    -- 2. the update is correct on the classes
    ∀ (h : ℕ) (z z' : State), (∀ w : List A, w.length ≤ h → M.wordLaw z w = M.wordLaw z' w) →
      ∀ u : List A, u.length ≤ h → 0 < M.wordLaw z u →
        ∀ w : List A, w.length ≤ h - u.length → M.wordLaw (M.run z u) w = M.wordLaw (M.run z' u) w := by
  refine ⟨fun h z => M.total_mass eos h z, fun p w => M.wordLaw_state w p, fun h p a _ ha =>
    ⟨(M.state_append p a).symm, fun W => ?_⟩, fun h z z' hz u hu hpos w hw => ?_⟩
  · rw [M.firstMass_eq] at ha ⊢
    rw [eq_div_iff ha.ne', sum_mul]
    exact sum_congr rfl fun w _ => mul_comm _ _
  · have h1 := hz (u ++ w) (by rw [List.length_append]; omega)
    rw [M.wordLaw_append, M.wordLaw_append, ← hz u hu] at h1
    exact mul_left_cancel₀ hpos.ne' h1

/-! ### Corollary 681. Joint masses and contrasts -/

/-- Corollary 681 (Joint masses and contrasts). `K.operator π` is `Φ_K(π)`; the hypotheses are the positivity of the
denominators of `Φ_K(π)` and `Φ_{KL}(π)`, and the denominator of `Φ_L(Φ_K(π))` is then positive too. -/
theorem joint_masses_and_contrasts {S : Type u} {T : Type v} {U : Type w} [Fintype S] [Fintype T] [Fintype U]
    (K : FragmentKernel S T) (L : FragmentKernel T U) (π : S → ℝ) (hK : 0 < P01R.tot (Matrix.vecMul π K.mat))
    (hKL : 0 < P01R.tot (Matrix.vecMul π (K.mat * L.mat))) :
    0 < P01R.tot (Matrix.vecMul (K.operator π) L.mat) ∧ L.operator (K.operator π) = (K.comp L).operator π :=
  P01R.fragOp_comp K.mat L.mat π hK hKL

/-! ### Lemma 682. Change of the upper observation -/

/-- Lemma 682 (Change of the upper observation). `laws t c` is the law that the model produces on the trace `t` in the
context `c`. -/
theorem change_of_the_upper_observation {Trace : Type u} {C : Type v} {Law : Type w} {Obs : Type z}
    (laws : Trace → C → Law) (obs : Trace → Obs) (F : (C → Law) → Obs) (h : ∀ t, obs t = F (laws t)) {t t' : Trace}
    (hne : obs t ≠ obs t') : ∃ c, laws t c ≠ laws t' c := by
  by_contra hno
  push_neg at hno
  exact hne (by rw [h, h, funext hno])

/-! ### Corollary 684. Stable reconstruction of a joint measure -/

/-- Corollary 684 (Stable reconstruction of a joint measure). `K c` are the observation matrices, `kmap K` is the
composite operator into `L²(ν)`, `R s₀` is the reference measure of the family and `V` the span of the attained
differences; `P` is the Moore--Penrose pseudoinverse of the restriction to `V`. The stochasticity of the matrices and
the normalization of the measures are not needed. -/
theorem stable_reconstruction {S : Type w} {𝒮 : Type u} {ι : Type v} [Fintype 𝒮] [Fintype ι] {m : ℕ} (ν : ι → ℝ)
    (hν : ∀ c, 0 < ν c) (K : ι → Matrix (Fin m) 𝒮 ℝ) (R : S → 𝒮 → ℝ) (s₀ : S) {σ : ℝ} (hσ : 0 < σ)
    (hV : ∀ v ∈ Submodule.span ℝ (Set.range fun s => R s - R s₀), σ * eucl v ≤ wnorm ν (kmap K v)) :
    (∃! P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ),
      IsMoorePenrose ν K (Submodule.span ℝ (Set.range fun s => R s - R s₀)) P) ∧
    ∀ P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ),
      IsMoorePenrose ν K (Submodule.span ℝ (Set.range fun s => R s - R s₀)) P →
      ∀ Q : ι → Fin m → ℝ,
        (∀ s, eucl (R s₀ + P (Q - kmap K (R s₀)) - R s) ≤ σ⁻¹ * wnorm ν (Q - kmap K (R s))) ∧
        ∀ Q', eucl (R s₀ + P (Q - kmap K (R s₀)) - (R s₀ + P (Q' - kmap K (R s₀)))) ≤ σ⁻¹ * wnorm ν (Q - Q') := by
  obtain ⟨h1, h2⟩ := pseudoinverse_facts ν hν K _ hσ hV
  refine ⟨h1, fun P hP Q => ⟨fun s => ?_, fun Q' => ?_⟩⟩
  · obtain ⟨h3, h4⟩ := h2 P hP
    have h5 := h4 (R s - R s₀) (Submodule.subset_span ⟨s, rfl⟩)
    have h6 : R s₀ + P (Q - kmap K (R s₀)) - R s = P (Q - kmap K (R s)) := by
      have e : Q - kmap K (R s₀) = Q - kmap K (R s) + kmap K (R s - R s₀) := by
        rw [kmap_sub]
        abel
      rw [e, map_add, h5]
      abel
    rw [h6]
    exact h3 _
  · have h6 : R s₀ + P (Q - kmap K (R s₀)) - (R s₀ + P (Q' - kmap K (R s₀))) = P (Q - Q') := by
      rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [h6]
    exact (h2 P hP).1 _

end
end LTIntRelease.LTInt.Ch7
