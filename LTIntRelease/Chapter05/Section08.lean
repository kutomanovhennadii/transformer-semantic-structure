/- Chapter 5, Section 5.8 of the paper: "Limits of inference from trainedness".
Definitions 529, 532, 540, Theorems 530, 534, 538, 539, 541, Proposition 533, Corollaries 535, 536. -/
import LTIntRelease.Chapter05.Section08.Lemmas
import LTIntRelease.Chapter05.Section08.Lemmas.Contrast

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset P04
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section

/-! ### Definition 529. Accuracy at a level -/

/- Definition 529: `AccurateAt` in `Section08/Lemmas/Tangent.lean`; the hierarchy of observations is
`IsObservationHierarchy` of Section 5.3. -/

/-! ### Theorem 530. Tangent directions of the prediction -/

/-- Theorem 530. Tangent directions of the prediction. `q θ` is the family of positive predictions, `V`
the set of admissible two-sided variations, `𝒮 = scoreSpace`, `W_J = levelSpace`. -/
theorem tangent_directions {X Y B Θ : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (μ : FinWeight X) (n : ℕ) (C : ℕ → Y → B) (_hC : IsObservationHierarchy n C)
    (J : Set ℕ) (_hJ : J ⊆ Set.Icc 1 n) (q : Θ → X → Y → ℝ) (hq : ∀ θ, IsPositiveLaw (q θ))
    (θ : Θ) (V : Set Θ) (hV : ∀ v ∈ V, ∀ x y, LineDifferentiableAt ℝ (fun θ' => q θ' x y) θ v) :
    ((∀ p, IsPositiveLaw p → IsStationaryAlong μ p q V θ → ∀ j ∈ J, AccurateAt C p (q θ) j) ↔
      levelSpace μ (q θ) (hq θ) C J ≤ scoreSpace μ q hq V θ) ∧
    ((∀ p, IsPositiveLaw p → (∀ j ∈ J, AccurateAt C p (q θ) j) → IsStationaryAlong μ p q V θ) ↔
      scoreSpace μ q hq V θ ≤ levelSpace μ (q θ) (hq θ) C J) := by
  have hS : scoreSpace μ q hq V θ ≤ zeroCondMean μ (q θ) (hq θ) := scoreSpace_le hV
  have hW : levelSpace μ (q θ) (hq θ) C J ≤ zeroCondMean μ (q θ) (hq θ) := levelSpace_le C J
  constructor
  · rw [← cover_iff _ _ hS hW]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    rw [stationary_iff (hq := hq) hV, accurate_all_iff (μ := μ) (hq := hq θ) hp J]
  · rw [← cover_iff _ _ hW hS]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    rw [stationary_iff (hq := hq) hV, accurate_all_iff (μ := μ) (hq := hq θ) hp J]

/-! ### Definition 532. Two prefixes and the removal contrast -/

/- Definition 532: `TwoPrefixes`, `CausalNet`, the removal `CausalNet.stateRem`, the contrasts
`CausalNet.alpha`, `CausalNet.beta`, the programs `IsCausalProgram` and the transformer `transformer` in
`Section08/Lemmas/Network.lean`. -/

/-! ### Proposition 533. Two computations on a finite language -/

/-- Proposition 533. Two computations on a finite language. `P` is any finite set of admissible prefixes that
contains the eight second prefixes, `T` is any table of logits with `α > 0`, the contrast is taken for the
responses `a`, `b` in the units `c`. -/
theorem two_computations {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] (ℒ : TwoPrefixes A)
    (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) (hx : ∀ s, ℒ.x₂ s ∈ P) (a b : O) (c : ℝ)
    (T : List A → O → ℝ) (_hα : 0 < tauMean fun s => gap a b c (T (ℒ.x₂ s))) :
    ∃ (D : ℕ) (N₀ N₁ : CausalNet A (Fin D → ℝ) (Fin D → ℝ) O),
      (IsCausalProgram N₀ ∧ (∀ p ∈ P, N₀.response p = T p) ∧ N₀.beta ℒ a b c = 0) ∧
      (IsCausalProgram N₁ ∧ (∀ p ∈ P, N₁.response p = T p) ∧ N₁.beta ℒ a b c = N₁.alpha ℒ a b c) := by
  obtain ⟨d, w, θ₀, hθ⟩ := exists_realization (O := O) ℒ P hP (ε := 1) one_pos
  have hn : ∀ U p, (programOf 1 (withOutput θ₀ U)).response p =
      (transformer 1 (withOutput θ₀ U)).response p := fun U p =>
    congrArg (transformer 1 (withOutput θ₀ U)).readout
      ((programOf_states 1 (withOutput θ₀ U) hθ.mean ℒ (true, true) 6 le_rfl).1 p)
  have hr : ∀ U s, (programOf 1 (withOutput θ₀ U)).responseRem ℒ s =
      (transformer 1 (withOutput θ₀ U)).responseRem ℒ s := fun U s =>
    congrArg (transformer 1 (withOutput θ₀ U)).readout
      ((programOf_states 1 (withOutput θ₀ U) hθ.mean ℒ s.1 6 le_rfl).2 (ℒ.x₂ s))
  obtain ⟨U₀, h0, h0'⟩ := hθ.table T fun _ _ => 0
  obtain ⟨U₁, h1, h1'⟩ := hθ.table T fun s => T (ℒ.x₂ s)
  refine ⟨d + 1, programOf 1 (withOutput θ₀ U₀), programOf 1 (withOutput θ₀ U₁),
    ⟨programOf_isProgram _ _, fun p hp => (hn U₀ p).trans (h0 p hp), ?_⟩,
    programOf_isProgram _ _, fun p hp => (hn U₁ p).trans (h1 p hp), ?_⟩
  · unfold CausalNet.beta
    simp only [hr, h0']
    exact tauMean_zero a b c
  · unfold CausalNet.beta CausalNet.alpha
    simp only [hr, h1', hn, h1 _ (hx _)]

/-! ### Theorem 534. Exact coincidence of predictions -/

/-- Theorem 534. Exact coincidence of predictions. One architecture of six independent blocks realizes both
programs for every table `T`: the natural responses are `T`, the changed ones are a common constant for the
first program (`β = 0`) and the natural ones for the second (`β = α`). -/
theorem exact_coincidence {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] (ℒ : TwoPrefixes A)
    (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) (hx : ∀ s, ℒ.x₂ s ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ), ∀ (T : List A → O → ℝ), ∃ θ₀ θ₁ : Theta A O d 6 w,
      ((∀ p ∈ P, (transformer ε θ₀).response p = T p) ∧
        (∀ s, (transformer ε θ₀).responseRem ℒ s = fun _ => 0) ∧
        ∀ a b c, (transformer ε θ₀).beta ℒ a b c = 0) ∧
      (∀ p ∈ P, (transformer ε θ₁).response p = T p) ∧
        (∀ s, (transformer ε θ₁).responseRem ℒ s = (transformer ε θ₁).response (ℒ.x₂ s)) ∧
        ∀ a b c, (transformer ε θ₁).beta ℒ a b c = (transformer ε θ₁).alpha ℒ a b c := by
  obtain ⟨d, w, θ, hθ⟩ := exists_realization (O := O) ℒ P hP hε
  refine ⟨d, w, fun T => ?_⟩
  obtain ⟨U₀, h0, h0'⟩ := hθ.table T fun _ _ => 0
  obtain ⟨U₁, h1, h1'⟩ := hθ.table T fun s => T (ℒ.x₂ s)
  have h2 : ∀ s, (transformer ε (withOutput θ U₁)).responseRem ℒ s =
      (transformer ε (withOutput θ U₁)).response (ℒ.x₂ s) := fun s => (h1' s).trans (h1 _ (hx s)).symm
  refine ⟨withOutput θ U₀, withOutput θ U₁, ⟨h0, h0', fun a b c => ?_⟩, h1, h2, fun a b c => ?_⟩
  · unfold CausalNet.beta
    simp only [h0']
    exact tauMean_zero a b c
  · unfold CausalNet.beta CausalNet.alpha
    simp only [h2]

/-! ### Corollary 535. External criterion -/

/-- Corollary 535. External criterion. The two mechanisms have different contrasts after the removal, but every
functional of the complete table of probabilities on `P` takes one value on them. -/
theorem external_criterion {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] (ℒ : TwoPrefixes A)
    (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) (hx : ∀ s, ℒ.x₂ s ∈ P) (a b : O) (c : ℝ)
    (T : List A → O → ℝ) (hα : 0 < tauMean fun s => gap a b c (T (ℒ.x₂ s))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ) (θ₀ θ₁ : Theta A O d 6 w),
      ((transformer ε θ₀).beta ℒ a b c = 0 ∧
        (transformer ε θ₁).beta ℒ a b c = (transformer ε θ₁).alpha ℒ a b c ∧
        0 < (transformer ε θ₁).alpha ℒ a b c) ∧
      ∀ {Z : Type*} (Φ : (P → O → ℝ) → Z), Φ (fun p => softmax ((transformer ε θ₀).response p.1)) =
        Φ fun p => softmax ((transformer ε θ₁).response p.1) := by
  obtain ⟨d, w, h⟩ := exact_coincidence (O := O) ℒ P hP hx hε
  obtain ⟨θ₀, θ₁, ⟨h0, -, h0'⟩, h1, -, h1'⟩ := h T
  refine ⟨d, w, θ₀, θ₁, ⟨h0' a b c, h1' a b c, ?_⟩, fun Φ => congrArg Φ (funext fun p => ?_)⟩
  · unfold CausalNet.alpha
    simp only [h1 _ (hx _)]
    exact hα
  · rw [h0 _ p.2, h1 _ p.2]

/-! ### Corollary 536. Coincidence of states -/

/-- Corollary 536. Coincidence of states. The internal weights `θ₀` are fixed; two output matrices keep all
natural states and all natural logits and give any two values of `β`. -/
theorem coincidence_of_states {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (ℒ : TwoPrefixes A) (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) {a b : O} (hab : a ≠ b)
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ) (θ₀ : Theta A O d 6 w), ∀ (T : List A → O → ℝ) (β₁ β₂ : ℝ), ∃ U₁ U₂,
      (∀ k p, (transformer ε (withOutput θ₀ U₁)).state k p = (transformer ε (withOutput θ₀ U₂)).state k p) ∧
      (∀ p ∈ P, (transformer ε (withOutput θ₀ U₁)).response p = T p ∧
        (transformer ε (withOutput θ₀ U₂)).response p = T p) ∧
      (transformer ε (withOutput θ₀ U₁)).beta ℒ a b c = β₁ ∧
      (transformer ε (withOutput θ₀ U₂)).beta ℒ a b c = β₂ := by
  obtain ⟨d, w, θ₀, hθ⟩ := exists_realization (O := O) ℒ P hP hε
  refine ⟨d, w, θ₀, fun T β₁ β₂ => ?_⟩
  obtain ⟨U₁, h1, h1'⟩ := hθ.table T fun s o => if o = a then β₁ * tau s * c else 0
  obtain ⟨U₂, h2, h2'⟩ := hθ.table T fun s o => if o = a then β₂ * tau s * c else 0
  refine ⟨U₁, U₂, fun k p => state_withOutput ε θ₀ U₁ U₂ k p, fun p hp => ⟨h1 p hp, h2 p hp⟩, ?_, ?_⟩
  · unfold CausalNet.beta
    simp only [h1']
    exact tauMean_gap hab hc β₁
  · unfold CausalNet.beta
    simp only [h2']
    exact tauMean_gap hab hc β₂

/-! ### Theorem 538. Local set of optima -/

/-- Theorem 538. Local set of optima. `θ₀` are the internal weights of Corollary 536: the output matrix alone
gives exact solutions with every value of `β`. Near each exact solution the set of minima of the excess risk `L`
is the zero set of a smooth map with a surjective differential onto a space of dimension `|P|(|O| - 1)`, all
critical points lie on this set, and the kernel of the Hessian is its tangent space. -/
theorem local_set_of_optima {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (ℒ : TwoPrefixes A) (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) (_hx : ∀ s, ℒ.x₂ s ∈ P)
    {a b : O} (hab : a ≠ b) {c : ℝ} (hc : 0 < c) (ω : List A → ℝ) (hω : ∀ p ∈ P, 0 < ω p)
    (q : List A → O → ℝ) (hq : ∀ p ∈ P, ∀ o, 0 < q p o) (h1 : ∀ p ∈ P, ∑ o, q p o = 1)
    (_hα : 0 < tauMean fun s => gap a b c fun o => Real.log (q (ℒ.x₂ s) o)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ) (θ₀ : Theta A O d 6 w),
      (∀ β, ∃ U, IsExact ε P q (toPar (withOutput θ₀ U)) ∧
        (transformer ε (withOutput θ₀ U)).beta ℒ a b c = β) ∧
      ∀ U, IsExact ε P q (toPar (withOutput θ₀ U)) →
        ∃ W, IsOpen W ∧ toPar (withOutput θ₀ U) ∈ W ∧
          ∃ G : ParSpace A O d 6 w → RedSpace P b, ContDiff ℝ ⊤ G ∧
            Module.finrank ℝ (RedSpace P b) = P.card * (Fintype.card O - 1) ∧
            ∀ θ ∈ W, Function.Surjective (fderiv ℝ G θ) ∧
              (IsMinOn (excessRisk ε P ω q) Set.univ θ ↔ G θ = 0) ∧
              (gradient (excessRisk ε P ω q) θ = 0 → G θ = 0) ∧
              (G θ = 0 → LinearMap.ker (hessOp (excessRisk ε P ω q) θ) =
                LinearMap.ker (fderiv ℝ G θ : ParSpace A O d 6 w →ₗ[ℝ] RedSpace P b)) := by
  obtain ⟨d, w, θ₀, hθ⟩ := exists_realization (O := O) ℒ P hP hε
  refine ⟨d, w, θ₀, fun β => ?_, fun U hU => ?_⟩
  · obtain ⟨U, h2, h3⟩ := hθ.table (fun p o => Real.log (q p o)) fun s o => if o = a then β * tau s * c else 0
    refine ⟨U, fun p hp => ?_, ?_⟩
    · show softmax ((transformer ε (withOutput θ₀ U)).response p) = q p
      rw [h2 p hp]
      exact softmax_log (hq p hp) (h1 p hp)
    · unfold CausalNet.beta
      simp only [h3]
      exact tauMean_gap hab hc β
  · obtain ⟨-, hnn, W, hWo, hxW, c', -, hW⟩ := risk_local b hε hθ.natural hω hq h1 hU
    refine ⟨W, hWo, hxW, logitDev b ε P q, logitDev_contDiff b hε P q, redSpace_finrank b P, fun θ hθW => ?_⟩
    obtain ⟨h2, h3, h4, -, h5⟩ := hW θ hθW
    refine ⟨h2, ⟨fun h => h4.1 (le_antisymm ?_ (hnn θ)), fun h => ?_⟩, h3, h5⟩
    · have h6 : excessRisk ε P ω q (toPar (withOutput θ₀ U)) = 0 :=
        (hW _ hxW).2.2.1.2 ((logitDev_eq_zero b hq h1 _).2 hU)
      rw [← h6]
      exact h (Set.mem_univ _)
    · intro θ' _
      show excessRisk ε P ω q θ ≤ excessRisk ε P ω q θ'
      rw [h4.2 h]
      exact hnn θ'

/-! ### Theorem 539. Two basins of attraction -/

/-- Theorem 539. Two basins of attraction. All parameters are trained on the complete law. `Attains L η₀ S θ`
says that the gradient flow and gradient descent with every constant step up to `η₀` converge from `θ` to a
point of `S`. -/
theorem two_basins {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (ℒ : TwoPrefixes A) (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible ℒ.bos p) (hx : ∀ s, ℒ.x₂ s ∈ P)
    {a b : O} (hab : a ≠ b) (c : ℝ) (ω : List A → ℝ) (hω : ∀ p ∈ P, 0 < ω p)
    (q : List A → O → ℝ) (hq : ∀ p ∈ P, ∀ o, 0 < q p o) (h1 : ∀ p ∈ P, ∑ o, q p o = 1)
    (hα : 0 < tauMean fun s => gap a b c fun o => Real.log (q (ℒ.x₂ s) o)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 6 → ℕ) (V₀ V₁ : Set (ParSpace A O d 6 w)), ∃ η₀ > 0,
      (IsOpen V₀ ∧ V₀.Nonempty ∧ ∀ θ ∈ V₀, 0 < excessRisk ε P ω q θ ∧
        Attains (excessRisk ε P ω q) η₀ {θ | IsExact ε P q θ ∧
          0 < (transformer ε (asTheta θ)).alpha ℒ a b c / 2 - (transformer ε (asTheta θ)).beta ℒ a b c} θ) ∧
      IsOpen V₁ ∧ V₁.Nonempty ∧ ∀ θ ∈ V₁, 0 < excessRisk ε P ω q θ ∧
        Attains (excessRisk ε P ω q) η₀ {θ | IsExact ε P q θ ∧
          (transformer ε (asTheta θ)).alpha ℒ a b c / 2 - (transformer ε (asTheta θ)).beta ℒ a b c < 0} θ := by
  obtain ⟨d, w, θ₀, hθ⟩ := exists_realization (O := O) ℒ P hP hε
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = tauMean fun s => gap a b c fun o => Real.log (q (ℒ.x₂ s) o) := ⟨_, rfl⟩
  rw [← hA₀] at hα
  obtain ⟨U₀, h2, h2'⟩ := hθ.table (fun p o => Real.log (q p o)) fun _ _ => 0
  obtain ⟨U₁, h3, h3'⟩ := hθ.table (fun p o => Real.log (q p o)) fun s o => Real.log (q (ℒ.x₂ s) o)
  have hex : ∀ U, (∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = fun o => Real.log (q p o)) →
      IsExact ε P q (toPar (withOutput θ₀ U)) := fun U hU p hp => by
    show softmax ((transformer ε (withOutput θ₀ U)).response p) = q p
    rw [hU p hp]
    exact softmax_log (hq p hp) (h1 p hp)
  have ha : ∀ U, (∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = fun o => Real.log (q p o)) →
      (transformer ε (withOutput θ₀ U)).alpha ℒ a b c = A₀ := fun U hU => by
    unfold CausalNet.alpha
    simp only [hU _ (hx _)]
    exact hA₀.symm
  have hb₀ : (transformer ε (withOutput θ₀ U₀)).beta ℒ a b c = 0 := by
    unfold CausalNet.beta
    simp only [h2']
    exact tauMean_zero a b c
  have hb₁ : (transformer ε (withOutput θ₀ U₁)).beta ℒ a b c = A₀ := by
    unfold CausalNet.beta
    simp only [h3']
    exact hA₀.symm
  have hcont := contrasts_continuous (d := d) (w := w) hε ℒ a b c
  obtain ⟨V₀, ho₀, hn₀, hp₀, η, hη, hV₀⟩ := risk_basin b hε hθ.natural hω hq h1 (hex U₀ h2)
    (hx ((true, true), true)) hab hcont (by
      show 0 < (transformer ε (withOutput θ₀ U₀)).alpha ℒ a b c / 2 -
        (transformer ε (withOutput θ₀ U₀)).beta ℒ a b c
      rw [ha U₀ h2, hb₀]
      linarith)
  obtain ⟨V₁, ho₁, hn₁, hp₁, η', hη', hV₁⟩ := risk_basin b hε hθ.natural hω hq h1 (hex U₁ h3)
    (hx ((true, true), true)) hab hcont.neg (by
      show 0 < -((transformer ε (withOutput θ₀ U₁)).alpha ℒ a b c / 2 -
        (transformer ε (withOutput θ₀ U₁)).beta ℒ a b c)
      rw [ha U₁ h3, hb₁]
      linarith)
  refine ⟨d, w, V₀, V₁, min η η', lt_min hη hη', ⟨ho₀, closure_nonempty_iff.1 ⟨_, hn₀⟩, fun θ h => ⟨hp₀ θ h, ?_⟩⟩,
    ho₁, closure_nonempty_iff.1 ⟨_, hn₁⟩,
    fun θ h => ⟨hp₁ θ h, ?_⟩⟩
  · exact (hV₀ θ h).mono (min_le_left _ _) fun _ h' => h'
  · exact (hV₁ θ h).mono (min_le_right _ _) fun _ h' => ⟨h'.1, neg_pos.1 h'.2⟩

/-! ### Definition 540. Cyclic task -/

/- Definition 540: `Cyclic.target`, `Cyclic.gammaCoef`, `Cyclic.classSpace` in
`Section08/Lemmas/Cyclic.lean`; the identity `softmax T_* = ē + γ T_*` is `Cyclic.softmax_target`. -/

/-! ### Theorem 541. Cost of removal and sign -/

/-- Theorem 541. Cost of removal and sign. `Y`, `Ym` are the tables of centered logits before and after the
removal. -/
theorem removal_cost_and_sign (k : ℕ) [NeZero k] (_hk : 2 ≤ k) (d : ℝ) (hd : 0 < d)
    (Y Ym : Cyclic.Table k) (hY : ∀ p, ∑ i, Y p i = 0) (hYm : ∀ p, ∑ i, Ym p i = 0)
    (ha : 0 < ‖Cyclic.Q k Y‖) :
    let R := Cyclic.risk k d Y
    let Rm := Cyclic.risk k d Ym
    let γ := Cyclic.gammaCoef k d
    let D₀ := Cyclic.Q k (Y - Ym)
    let EΦ := fun T : Cyclic.Table k =>
      ∑ p, ((Cyclic.inputs k).prod (Cyclic.contexts k)).mass p * Cyclic.Phi k (T p)
    (γ * ‖Cyclic.Q k Y‖ * Cyclic.effect k Y Ym =
        Rm - R - (EΦ Ym - EΦ Y) + γ * ⟪Cyclic.Q k Y - Cyclic.target k d, D₀⟫_ℝ ∧
      2 * (max (Cyclic.rmsTV k Y Ym - Real.sqrt (R / 2)) 0) ^ 2 - R ≤ Rm - R) ∧
    (Real.sqrt (2 * R) < Cyclic.rmsTV k Y Ym → R < Rm) ∧
    (EΦ Ym ≤ EΦ Y → γ * ‖Cyclic.Q k Y - Cyclic.target k d‖ * ‖D₀‖ < Rm - R →
      0 < Cyclic.effect k Y Ym) := by
  intro R Rm γ D₀ EΦ
  have hγ : 0 < γ := Cyclic.gammaCoef_pos hd
  have hR0 : 0 ≤ R := Cyclic.risk_nonneg d Y
  have hRm0 : 0 ≤ Rm := Cyclic.risk_nonneg d Ym
  have h1 : Rm - R = γ * ⟪Cyclic.target k d, D₀⟫_ℝ + (EΦ Ym - EΦ Y) := by
    have e1 := Cyclic.risk_formula hd Y hY
    have e2 := Cyclic.risk_formula hd Ym hYm
    have e3 : ⟪Cyclic.target k d, D₀⟫_ℝ = ⟪Cyclic.target k d, Y⟫_ℝ - ⟪Cyclic.target k d, Ym⟫_ℝ := by
      rw [show D₀ = Cyclic.Q k (Y - Ym) from rfl, Cyclic.inner_target_Q, inner_sub_right]
    rw [show Rm = Cyclic.risk k d Ym from rfl, show R = Cyclic.risk k d Y from rfl, e1, e2, e3]
    ring
  have h2 : γ * ‖Cyclic.Q k Y‖ * Cyclic.effect k Y Ym = γ * ⟪Cyclic.Q k Y, D₀⟫_ℝ := by
    unfold Cyclic.effect
    rw [real_inner_smul_left, mul_assoc, ← mul_assoc ‖Cyclic.Q k Y‖, mul_inv_cancel₀ ha.ne', one_mul]
  have h3 : γ * ‖Cyclic.Q k Y‖ * Cyclic.effect k Y Ym =
      Rm - R - (EΦ Ym - EΦ Y) + γ * ⟪Cyclic.Q k Y - Cyclic.target k d, D₀⟫_ℝ := by
    rw [h2, h1, inner_sub_left]
    ring
  have h4 := Cyclic.rmsTV_le d Y Ym
  have h5 : 2 * (max (Cyclic.rmsTV k Y Ym - Real.sqrt (R / 2)) 0) ^ 2 ≤ Rm := by
    have h6 : max (Cyclic.rmsTV k Y Ym - Real.sqrt (R / 2)) 0 ≤ Real.sqrt (Rm / 2) :=
      max_le (by linarith) (Real.sqrt_nonneg _)
    have h7 := pow_le_pow_left₀ (le_max_right _ _) h6 2
    rw [Real.sq_sqrt (by linarith)] at h7
    linarith
  refine ⟨⟨h3, by linarith⟩, fun h => ?_, fun h h' => ?_⟩
  · have h6 : Real.sqrt (2 * R) = 2 * Real.sqrt (R / 2) := by
      rw [show 2 * R = 2 ^ 2 * (R / 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    have h7 : Real.sqrt (R / 2) < Real.sqrt (Rm / 2) := by linarith
    have h8 := (Real.sqrt_lt_sqrt_iff (by linarith)).1 h7
    linarith
  · have h6 := (abs_le.1 (abs_real_inner_le_norm (Cyclic.Q k Y - Cyclic.target k d) D₀)).1
    have h7 := mul_le_mul_of_nonneg_left h6 hγ.le
    have h8 : 0 < γ * ‖Cyclic.Q k Y‖ * Cyclic.effect k Y Ym := by
      rw [h3]
      nlinarith
    exact pos_of_mul_pos_right h8 (mul_pos hγ ha).le

end
end LTIntRelease.LTInt.Ch5
