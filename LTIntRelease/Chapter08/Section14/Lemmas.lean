/- Auxiliary lemmas for the proofs of Section 8.14 of the paper. They are not statements of the paper;
the statements are in `Section14.lean`. -/
import LTIntRelease.Chapter08.Section14.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v w x y z s r
section Data
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
  {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : TrialCatalog.{z}} {X : CatalogExecution C E} {θ : ℕ → E}

/-! ### Theorem 801. Accommodative homomorphism -/

/-- A trial catalog has a history. -/
theorem accommodative_homomorphism_nonempty (C₁ : TrialCatalog.{z}) : Nonempty C₁.History := by
  by_contra h
  haveI : IsEmpty C₁.History := not_nonempty_iff.1 h
  have := C₁.μ_sum
  simp at this

/-- The saving at execution is nonnegative. -/
theorem accommodative_homomorphism_saving_nonneg (W₁ : ExecutionWays.{r}) : 0 ≤ W₁.saving := by
  unfold ExecutionWays.saving
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- The defect is nonnegative. -/
theorem accommodative_homomorphism_defect_nonneg (θ₁ : E) : 0 ≤ X.defect θ₁ := by
  rw [(X.defect_eq_norm_sq θ₁).1]
  exact sq_nonneg _

/-- The mean square of the discrepancy of a history is nonnegative. -/
theorem accommodative_homomorphism_e_nonneg (θ₁ : E) (h : C.History) : 0 ≤ X.e θ₁ h :=
  Finset.sum_nonneg fun j _ => mul_nonneg (C.lam_pos h j).le (sq_nonneg _)

/-- The error weighted by the saving is nonnegative. -/
theorem accommodative_homomorphism_savingError_nonneg
    (W₁ : ℕ → C.History → ExecutionWays.{r}) (t : ℕ) : 0 ≤ savingError X W₁ θ t :=
  Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg (C.μ_pos h).le
    (accommodative_homomorphism_saving_nonneg _)) (accommodative_homomorphism_e_nonneg _ h)

/-- A common lower bound `g` of the saving gives `g D_t ≤ S_t`. -/
theorem accommodative_homomorphism_savingError_ge
    (W₁ : ℕ → C.History → ExecutionWays.{r}) (t : ℕ) (g : ℝ)
    (hg : ∀ h, g ≤ (W₁ t h).saving) : g * X.defect (θ t) ≤ savingError X W₁ θ t := by
  rw [(X.defect_eq_norm_sq (θ t)).2.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have h1 := mul_le_mul_of_nonneg_right (hg h) (accommodative_homomorphism_e_nonneg (X := X) (θ t) h)
  have h2 := mul_le_mul_of_nonneg_left h1 (C.μ_pos h).le
  nlinarith [h2]

/-- The descent lemma along a segment with a Lipschitz gradient. -/
theorem accommodative_homomorphism_descent {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] (D : E₁ → ℝ) (x gv : E₁) (η M : ℝ)
    (hη : 0 < η) (hM : 0 ≤ M)
    (hsm : ∀ z ∈ segment ℝ x (x - η • gv), DifferentiableAt ℝ D z)
    (hlip : ∀ z ∈ segment ℝ x (x - η • gv), ∀ z' ∈ segment ℝ x (x - η • gv),
      ‖gradient D z - gradient D z'‖ ≤ M * ‖z - z'‖) :
    D (x - η • gv) ≤ D x - η * @inner ℝ E₁ _ (gradient D x) gv + M / 2 * η ^ 2 * ‖gv‖ ^ 2 := by
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) η, x - s • gv ∈ segment ℝ x (x - η • gv) := by
    intro s hs
    rw [segment_eq_image']
    refine ⟨s / η, ⟨div_nonneg hs.1 hη.le, (div_le_one hη).mpr hs.2⟩, ?_⟩
    dsimp only
    have h1 : x - η • gv - x = -(η • gv) := by abel
    rw [h1, smul_neg, smul_smul, div_mul_cancel₀ s hη.ne']
    abel
  have hxm : x ∈ segment ℝ x (x - η • gv) := left_mem_segment ℝ _ _
  exact P07.Asymptotic.directional_descent D (gradient D) x gv η M hη hM
    (fun s hs => (hsm _ (hpt s hs)).hasGradientAt)
    (fun s hs => hlip _ (hpt s hs) _ hxm)

/-- The estimate of the defect at one step of training. -/
theorem accommodative_homomorphism_step (L : PredictionSetting Ω Tok E)
    (P : TracedExecution A X θ) (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ)
    (ε j : ℕ → ℝ) (H : AccommodationConditions L P K W η χ M t₀ ε j) (t : ℕ) (ht : t₀ ≤ t) :
    X.defect (θ (t + 1)) ≤ X.defect (θ t) - η * χ * savingError X W θ t +
      accommodationRemainder L θ H.route η M ε j t := by
  classical
  by_cases hRC : RouteChange H.route θ t
  · have h := H.changed t ht hRC
    have : accommodationRemainder L θ H.route η M ε j t = j t := by
      unfold accommodationRemainder; rw [if_pos hRC]
    rw [this]; exact h
  · have hη : 0 < η := H.training.step_pos
    haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hstep : θ (t + 1) = θ t - η • gradient L.R (θ t) := H.training.step t
    have hsm := H.differentiable t ht hRC
    have hlip := H.lipschitz t ht hRC
    rw [hstep] at hsm hlip
    have hdesc : ‖X.Y (θ (t + 1))‖ ^ 2 ≤ ‖X.Y (θ t)‖ ^ 2 -
        η * @inner ℝ E _ (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (gradient L.R (θ t)) +
          M / 2 * η ^ 2 * ‖gradient L.R (θ t)‖ ^ 2 := by
      rw [hstep]
      exact accommodative_homomorphism_descent (fun z => ‖X.Y z‖ ^ 2) (θ t)
        (gradient L.R (θ t)) η M hη H.M_nonneg hsm hlip
    have hc := H.consistent t ht hRC
    have hr : accommodationRemainder L θ H.route η M ε j t =
        η * ε t + M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2 := by
      unfold accommodationRemainder; rw [if_neg hRC]
    rw [hr, (X.defect_eq_norm_sq (θ (t + 1))).1, (X.defect_eq_norm_sq (θ t)).1]
    have h2 := mul_le_mul_of_nonneg_left hc hη.le
    nlinarith [hdesc, h2]

/-- The remainder is nonnegative. -/
theorem accommodative_homomorphism_remainder_nonneg (L : PredictionSetting Ω Tok E)
    (P : TracedExecution A X θ) (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ)
    (ε j : ℕ → ℝ) (H : AccommodationConditions L P K W η χ M t₀ ε j) (t : ℕ) :
    0 ≤ accommodationRemainder L θ H.route η M ε j t := by
  classical
  have hη : 0 < η := H.training.step_pos
  have hnn : 0 ≤ η * ε t + M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2 :=
    add_nonneg (mul_nonneg hη.le (H.ε_nonneg t))
      (mul_nonneg (div_nonneg (mul_nonneg H.M_nonneg (sq_nonneg η)) (by norm_num)) (sq_nonneg _))
  unfold accommodationRemainder
  split_ifs with h
  · exact H.j_nonneg t
  · exact hnn

/-- The remainder is summable. -/
theorem accommodative_homomorphism_remainder_summable (L : PredictionSetting Ω Tok E)
    (P : TracedExecution A X θ) (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ)
    (ε j : ℕ → ℝ) (H : AccommodationConditions L P K W η χ M t₀ ε j) :
    Summable (accommodationRemainder L θ H.route η M ε j) := by
  classical
  have hη : 0 < η := H.training.step_pos
  have hsq : Summable (fun t => ‖gradient L.R (θ t)‖ ^ 2) :=
    (risk_decrease L η H.Λ θ H.training).2.1.1
  have hb : Summable (fun t => j t + (η * ε t + M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2)) :=
    H.j_summable.add ((H.ε_summable.mul_left η).add (hsq.mul_left (M * η ^ 2 / 2)))
  refine Summable.of_nonneg_of_le
    (fun t => accommodative_homomorphism_remainder_nonneg L P K W η χ M t₀ ε j H t) (fun t => ?_) hb
  have hnn : 0 ≤ η * ε t + M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2 :=
    add_nonneg (mul_nonneg hη.le (H.ε_nonneg t))
      (mul_nonneg (div_nonneg (mul_nonneg H.M_nonneg (sq_nonneg η)) (by norm_num)) (sq_nonneg _))
  unfold accommodationRemainder
  split_ifs with h
  · linarith
  · linarith [H.j_nonneg t]

/-- The tail of a summable series is its first term and the tail after it. -/
theorem accommodative_homomorphism_tail {ρ : ℕ → ℝ} (hρ : Summable ρ) (t : ℕ) :
    ∑' k, ρ (t + k) = ρ t + ∑' k, ρ (t + 1 + k) := by
  have hs : Summable (fun k => ρ (t + k)) := hρ.comp_injective (add_right_injective t)
  rw [hs.tsum_eq_zero_add]
  simp only [add_zero]
  congr 1
  refine tsum_congr fun k => ?_
  rw [show t + (k + 1) = t + 1 + k by omega]

/-- The bound of the defect is nonnegative and not less than the defect. -/
theorem accommodative_homomorphism_bound_nonneg (ρ : ℕ → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (t : ℕ) :
    X.defect (θ t) ≤ defectBound X θ ρ t ∧ 0 ≤ defectBound X θ ρ t := by
  have h0 : 0 ≤ ∑' k, ρ (t + k) := tsum_nonneg fun k => hρ _
  have hd := accommodative_homomorphism_defect_nonneg (X := X) (θ t)
  unfold defectBound
  exact ⟨le_add_of_nonneg_right h0, add_nonneg hd h0⟩

/-- The nonincreasing bound of the defect: the inequality of the step. -/
theorem accommodative_homomorphism_bound_step (L : PredictionSetting Ω Tok E)
    (P : TracedExecution A X θ) (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ)
    (ε j : ℕ → ℝ) (H : AccommodationConditions L P K W η χ M t₀ ε j) (t : ℕ) (ht : t₀ ≤ t) :
    defectBound X θ (accommodationRemainder L θ H.route η M ε j) (t + 1) ≤
      defectBound X θ (accommodationRemainder L θ H.route η M ε j) t -
        η * χ * savingError X W θ t := by
  have hρs := accommodative_homomorphism_remainder_summable L P K W η χ M t₀ ε j H
  have h1 := accommodative_homomorphism_step L P K W η χ M t₀ ε j H t ht
  have h2 := accommodative_homomorphism_tail hρs t
  unfold defectBound
  rw [h2]
  linarith

/-- Convergence of the nonincreasing bound under a divergent sum of the savings. -/
theorem accommodative_homomorphism_limit (D S g ρ : ℕ → ℝ) (a : ℝ) (t₀ : ℕ) (ha : 0 < a)
    (hD0 : ∀ t, 0 ≤ D t) (hρ0 : ∀ t, 0 ≤ ρ t) (hg0 : ∀ t, 0 ≤ g t)
    (hS : ∀ t, g t * D t ≤ S t)
    (hstep : ∀ t, t₀ ≤ t → D (t + 1) + ∑' k, ρ (t + 1 + k) ≤ D t + ∑' k, ρ (t + k) - a * S t)
    (hG : Tendsto (fun n => ∑ t ∈ range n, g t) atTop atTop) :
    Tendsto (fun t => D t + ∑' k, ρ (t + k)) atTop (𝓝 0) := by
  set B : ℕ → ℝ := fun t => D t + ∑' k, ρ (t + k) with hB
  have hT0 : ∀ t, 0 ≤ ∑' k, ρ (t + k) := fun t => tsum_nonneg fun k => hρ0 _
  have hB0 : ∀ t, 0 ≤ B t := fun t => add_nonneg (hD0 t) (hT0 t)
  have hS0 : ∀ t, 0 ≤ S t := fun t => (mul_nonneg (hg0 t) (hD0 t)).trans (hS t)
  have hBstep : ∀ t, t₀ ≤ t → B (t + 1) ≤ B t - a * S t := fun t ht => hstep t ht
  have htele : ∀ T, t₀ ≤ T → ∀ n, a * ∑ k ∈ range n, S (T + k) ≤ B T - B (T + n) := by
    intro T hT n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 := hBstep (T + n) (by omega)
      have e : T + (n + 1) = T + n + 1 := by omega
      rw [e]; linarith
  have hanti : Antitone (fun n => B (n + t₀)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h1 := hBstep (n + t₀) (by omega)
    have h2 := mul_nonneg ha.le (hS0 (n + t₀))
    have e : n + 1 + t₀ = n + t₀ + 1 := by omega
    show B (n + 1 + t₀) ≤ B (n + t₀)
    rw [e]; linarith
  have hbdd : BddBelow (Set.range fun n => B (n + t₀)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hB0 _⟩
  have hlim' := tendsto_atTop_ciInf hanti hbdd
  set ℓ := ⨅ n, B (n + t₀) with hℓ
  have hBl : Tendsto B atTop (𝓝 ℓ) := (tendsto_add_atTop_iff_nat t₀).1 hlim'
  have hℓ0 : 0 ≤ ℓ := ge_of_tendsto' hBl hB0
  have htail : Tendsto (fun t => ∑' k, ρ (t + k)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add ρ).congr fun t => tsum_congr fun k => by rw [add_comm]
  have hDl : Tendsto D atTop (𝓝 ℓ) := by
    have h1 := hBl.sub htail
    rw [sub_zero] at h1
    exact h1.congr fun t => by simp only [hB]; ring
  have hℓ_eq : ℓ = 0 := by
    by_contra hne
    have hℓpos : 0 < ℓ := lt_of_le_of_ne hℓ0 (Ne.symm hne)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hDl.eventually (lt_mem_nhds (half_lt_self hℓpos)))
    have hTt₀ : t₀ ≤ max N t₀ := le_max_right _ _
    have hTN : ∀ t, max N t₀ ≤ t → ℓ / 2 < D t := fun t ht => hN t ((le_max_left _ _).trans ht)
    have hbd : ∀ n, ∑ t ∈ range (max N t₀ + n), g t ≤
        ∑ t ∈ range (max N t₀), g t + B (max N t₀) / (a * (ℓ / 2)) := by
      intro n
      rw [Finset.sum_range_add]
      have hpos : 0 < a * (ℓ / 2) := by positivity
      have h1 : a * (ℓ / 2) * ∑ k ∈ range n, g (max N t₀ + k) ≤ B (max N t₀) := by
        calc a * (ℓ / 2) * ∑ k ∈ range n, g (max N t₀ + k)
            = ∑ k ∈ range n, a * (ℓ / 2) * g (max N t₀ + k) := by rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ range n, a * S (max N t₀ + k) := Finset.sum_le_sum fun k _ => by
              have h2 := hTN (max N t₀ + k) (by omega)
              have h5 : g (max N t₀ + k) * (ℓ / 2) ≤ S (max N t₀ + k) :=
                (mul_le_mul_of_nonneg_left h2.le (hg0 _)).trans (hS _)
              nlinarith [mul_le_mul_of_nonneg_left h5 ha.le]
          _ = a * ∑ k ∈ range n, S (max N t₀ + k) := by rw [Finset.mul_sum]
          _ ≤ B (max N t₀) - B (max N t₀ + n) := htele _ hTt₀ n
          _ ≤ B (max N t₀) := by linarith [hB0 (max N t₀ + n)]
      have h2 : ∑ k ∈ range n, g (max N t₀ + k) ≤ B (max N t₀) / (a * (ℓ / 2)) := by
        rw [le_div_iff₀ hpos]; linarith
      linarith
    have hlim := (tendsto_add_atTop_iff_nat (max N t₀)).2 hG
    obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop
      (∑ t ∈ range (max N t₀), g t + B (max N t₀) / (a * (ℓ / 2)))).exists
    have hn' : ∑ t ∈ range (max N t₀), g t + B (max N t₀) / (a * (ℓ / 2)) <
        ∑ t ∈ range (max N t₀ + n), g t := by
      simpa only [add_comm n (max N t₀)] using hn
    exact absurd (hbd n) (not_le.2 hn')
  rw [hℓ_eq] at hBl
  exact hBl

/-- The summability of the defect from the step on, under a lower bound of the saving. -/
theorem accommodative_homomorphism_sum (D S ρ : ℕ → ℝ) (a g₀ : ℝ) (t₁ : ℕ) (ha : 0 < a)
    (hg₀ : 0 < g₀) (hD0 : ∀ t, 0 ≤ D t) (hρ0 : ∀ t, 0 ≤ ρ t)
    (hS : ∀ t, t₁ ≤ t → g₀ * D t ≤ S t)
    (hstep : ∀ t, t₁ ≤ t → D (t + 1) + ∑' k, ρ (t + 1 + k) ≤ D t + ∑' k, ρ (t + k) - a * S t) :
    Summable (fun t => D (t₁ + t)) ∧
      a * g₀ * ∑' t, D (t₁ + t) ≤ D t₁ + ∑' k, ρ (t₁ + k) := by
  set B : ℕ → ℝ := fun t => D t + ∑' k, ρ (t + k) with hB
  have hB0 : ∀ t, 0 ≤ B t := fun t => add_nonneg (hD0 t) (tsum_nonneg fun k => hρ0 _)
  have hpart : ∀ n, ∑ k ∈ range n, a * g₀ * D (t₁ + k) ≤ B t₁ - B (t₁ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : B (t₁ + n + 1) ≤ B (t₁ + n) - a * S (t₁ + n) := hstep (t₁ + n) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (hS (t₁ + n) (by omega)) ha.le
      have e : t₁ + (n + 1) = t₁ + n + 1 := by omega
      rw [e]; nlinarith
  have hbound : ∀ n, ∑ k ∈ range n, a * g₀ * D (t₁ + k) ≤ B t₁ := fun n => by
    linarith [hpart n, hB0 (t₁ + n)]
  have hf0 : ∀ k, 0 ≤ a * g₀ * D (t₁ + k) := fun k =>
    mul_nonneg (mul_nonneg ha.le hg₀.le) (hD0 _)
  have hsum := summable_of_sum_range_le hf0 hbound
  have hne : a * g₀ ≠ 0 := (mul_pos ha hg₀).ne'
  refine ⟨(summable_mul_left_iff hne).1 hsum, ?_⟩
  have := Real.tsum_le_of_sum_range_le hf0 hbound
  rwa [tsum_mul_left] at this

/-- The Euclidean norm of a finite vector as the norm of the Euclidean space. -/
theorem accommodative_homomorphism_euclid_eq {B : Type*} [Fintype B] (v : B → ℝ) :
    euclidNorm v = ‖(WithLp.equiv 2 (B → ℝ)).symm v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm]

/-- The triangle inequality for the distance of laws. -/
theorem accommodative_homomorphism_lawDist_tri {B : Type*} [Fintype B] (x y z : B → ℝ) :
    lawDist x z ≤ lawDist x y + lawDist y z := by
  unfold lawDist
  have e : (fun a => x a - z a) = fun a => (x a - y a) + (y a - z a) := by
    funext a; ring
  rw [e, accommodative_homomorphism_euclid_eq, accommodative_homomorphism_euclid_eq,
    accommodative_homomorphism_euclid_eq]
  have e2 : (WithLp.equiv 2 (B → ℝ)).symm (fun a => (x a - y a) + (y a - z a)) =
      (WithLp.equiv 2 (B → ℝ)).symm (fun a => x a - y a) +
        (WithLp.equiv 2 (B → ℝ)).symm (fun a => y a - z a) := rfl
  rw [e2]
  exact norm_add_le _ _

/-- The distance of laws is symmetric. -/
theorem accommodative_homomorphism_lawDist_comm {B : Type*} [Fintype B] (q p : B → ℝ) :
    lawDist q p = lawDist p q := by
  unfold lawDist euclidNorm
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The distance of laws is nonnegative. -/
theorem accommodative_homomorphism_lawDist_nonneg {B : Type*} [Fintype B] (q p : B → ℝ) :
    0 ≤ lawDist q p := Real.sqrt_nonneg _

/-- The distance of laws does not change under a renaming of the outcomes. -/
theorem accommodative_homomorphism_lawDist_equiv {B B' : Type*} [Fintype B] [Fintype B']
    (e : B' ≃ B) (a b : B → ℝ) : lawDist (a ∘ e) (b ∘ e) = lawDist a b := by
  unfold lawDist euclidNorm
  congr 1
  exact Equiv.sum_comp e (fun x => (a x - b x) ^ 2)

/-- The four-point triangle inequality for the distance of laws. -/
theorem accommodative_homomorphism_lawDist_tri4 {B : Type*} [Fintype B] (x y z w : B → ℝ) :
    lawDist x w ≤ lawDist x y + lawDist y z + lawDist z w := by
  have h1 := accommodative_homomorphism_lawDist_tri x z w
  have h2 := accommodative_homomorphism_lawDist_tri x y z
  linarith

/-- A function that tends to zero at zero along a set is small near zero. -/
theorem accommodative_homomorphism_nhds (S : Set ℝ) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[S] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, |x| < δ → |f x| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hf ε hε
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have := h hx (by rwa [Real.dist_eq, sub_zero])
  rwa [Real.dist_eq, sub_zero] at this

/-- The accounted result of a trial outside the absent links is its result. -/
theorem accommodative_homomorphism_accounted {θ₁ : E} {i : C.Index}
    (h : i.1 ∉ X.linkAbsent θ₁) : X.accounted θ₁ i = X.result θ₁ i := by
  unfold CatalogExecution.accounted
  rw [if_neg h]

/-- A row with a small discrepancy is not a failure and its law or its representation is
close to the target. -/
theorem accommodative_homomorphism_row (θ₁ : E) (i : C.Index) {ε : ℝ} (hε : 0 < ε)
    (hy : ‖X.y θ₁ i‖ ^ 2 < min (1 / 2) (min (ε ^ 2 / 2) (ε ^ 2 / (1 + ε ^ 2)))) :
    i.1 ∉ X.linkAbsent θ₁ ∧ X.result θ₁ i ≠ TrialResult.failure ∧
      (∀ q p hq hp, X.result θ₁ i = TrialResult.law q p hq hp → lawDist q p < ε) ∧
      (∀ d, X.result θ₁ i = TrialResult.representation d → ‖d‖ < ε) := by
  have h1 : ‖X.y θ₁ i‖ ^ 2 < 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : ‖X.y θ₁ i‖ ^ 2 < ε ^ 2 / 2 :=
    lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ‖X.y θ₁ i‖ ^ 2 < ε ^ 2 / (1 + ε ^ 2) :=
    lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
  have hn := TrialResult.discrepancy_norm_sq (W := X.Outcome i) (E := X.Port i)
  have hnot : i.1 ∉ X.linkAbsent θ₁ := by
    intro hmem
    have e : X.accounted θ₁ i = TrialResult.failure := by
      unfold CatalogExecution.accounted
      rw [if_pos hmem]
    have : ‖X.y θ₁ i‖ ^ 2 = 1 := by
      unfold CatalogExecution.y
      rw [e]
      exact hn.2.2.1
    linarith
  have hacc : X.accounted θ₁ i = X.result θ₁ i := accommodative_homomorphism_accounted hnot
  have hy_eq : ‖X.y θ₁ i‖ = ‖(X.result θ₁ i).discrepancy‖ := by
    unfold CatalogExecution.y
    rw [hacc]
  refine ⟨hnot, ?_, ?_, ?_⟩
  · intro hf
    have : ‖X.y θ₁ i‖ ^ 2 = 1 := by
      rw [hy_eq, hf]
      exact hn.2.2.1
    linarith
  · intro q p hq hp hl
    have e : ‖X.y θ₁ i‖ ^ 2 = (∑ a, (q a - p a) ^ 2) / 2 := by
      rw [hy_eq, hl]
      exact hn.1 q p hq hp
    have : ∑ a, (q a - p a) ^ 2 < ε ^ 2 := by linarith
    unfold lawDist euclidNorm
    exact (Real.sqrt_lt' hε).2 this
  · intro d hd
    have e : ‖X.y θ₁ i‖ ^ 2 = ‖d‖ ^ 2 / (1 + ‖d‖ ^ 2) := by
      rw [hy_eq, hd]
      exact hn.2.1 d
    rw [e] at h3
    by_contra hge
    push_neg at hge
    have hab : ε ^ 2 ≤ ‖d‖ ^ 2 := by nlinarith
    have : ε ^ 2 / (1 + ε ^ 2) ≤ ‖d‖ ^ 2 / (1 + ‖d‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- When the defect tends to zero, from some step on all the rows are small. -/
theorem accommodative_homomorphism_small (hD : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i : C.Index, i.1 ∉ X.linkAbsent (θ t) ∧
      X.result (θ t) i ≠ TrialResult.failure ∧
      (∀ q p hq hp, X.result (θ t) i = TrialResult.law q p hq hp → lawDist q p < ε) ∧
      (∀ d, X.result (θ t) i = TrialResult.representation d → ‖d‖ < ε) := by
  have hε' : 0 < min (1 / 2 : ℝ) (min (ε ^ 2 / 2) (ε ^ 2 / (1 + ε ^ 2))) :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  rw [Filter.eventually_all]
  intro i
  have hw : 0 < C.weight i := mul_pos (C.μ_pos _) (C.lam_pos _ _)
  have h1 := hD.div_const (C.weight i)
  rw [zero_div] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε')] with t ht
  refine accommodative_homomorphism_row (θ t) i hε ?_
  exact lt_of_le_of_lt ((estimates_by_histories X (θ t)).2 i.1 i.2) ht

/-- A finite family of eventual statements. -/
theorem accommodative_homomorphism_forall_le {p : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ i, i ≤ n → ∀ᶠ t in atTop, p i t) : ∀ᶠ t in atTop, ∀ i, i ≤ n → p i t := by
  have := (Filter.eventually_all_finset (Finset.range (n + 1))).2
    (fun i hi => h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  exact this.mono fun t ht i hi => ht i (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))

/-- A direct check gives the closeness of the reading to the reference representation. -/
theorem accommodative_homomorphism_direct_close {P : TracedExecution A X θ}
    (hD : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0)) {h : C.History} {i : ℕ}
    {r : P.Role h} {c : A.SemClass ((P.history h).roleType r)} {j : C.Trial h}
    (hdc : P.DirectCheck h i r c j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, P.Close ε t h i r c := by
  filter_upwards [accommodative_homomorphism_small hD hε] with t ht
  unfold TracedExecution.Close
  rcases hdc t with ⟨v, w, d, hv, hw, hd, hn⟩ | hf
  · exact ⟨v, w, hv, hw, by rw [← hn]; exact (ht ⟨h, j⟩).2.2.2 d hd⟩
  · exact absurd hf (ht ⟨h, j⟩).2.1

/-- A check by responses gives the closeness of the reading to the reference representation. -/
theorem accommodative_homomorphism_response_close {P : TracedExecution A X θ} {ψ : ℝ → ℝ}
    (hψ0 : ψ 0 = 0) (hψ : Tendsto ψ (𝓝[>] 0) (𝓝 0))
    (hD : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0)) {h : C.History} {i : ℕ}
    {r : P.Role h} {c : A.SemClass ((P.history h).roleType r)}
    (R : P.ResponseCheck ψ h i r c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, P.Close ε t h i r c := by
  obtain ⟨δ', hδ'pos, hδ'⟩ := accommodative_homomorphism_nhds (Set.Ioi 0) ψ hψ hε
  have hψlt : ∀ s : ℝ, 0 ≤ s → s < δ' → ψ s < ε := by
    intro s hs0 hs
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0, hψ0]; exact hε
    · have := hδ' s hpos (by rwa [abs_of_pos hpos])
      exact (abs_lt.1 this).2
  set n : ℝ := (Fintype.card R.Probe : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hn1 : 0 < n + 1 := by linarith
  set η₀ : ℝ := δ' / (n + 1) with hη₀
  have hη₀pos : 0 < η₀ := div_pos hδ'pos hn1
  filter_upwards [accommodative_homomorphism_small hD (half_pos hη₀pos)] with t ht
  unfold TracedExecution.Close
  rcases R.recorded t with ⟨v, w, hv, hw, hvi, hwi, hk⟩ | ⟨k, hk⟩
  · have hd : ∀ k, lawDist (R.reader t k v) (R.reader t k w) < η₀ := by
      intro k
      obtain ⟨⟨hq, hp, h1⟩, ⟨hq', hp', h2⟩⟩ := hk k
      have d1 := (ht (R.actualTrial k)).2.2.1 _ _ _ _ h1
      have d2 := (ht (R.refTrial k)).2.2.1 _ _ _ _ h2
      rw [accommodative_homomorphism_lawDist_equiv] at d2
      have h3 := accommodative_homomorphism_lawDist_tri (R.reader t k v) (R.target k)
        (R.reader t k w)
      rw [accommodative_homomorphism_lawDist_comm (R.target k)] at h3
      linarith
    have hsq : ∑ k, lawDist (R.reader t k v) (R.reader t k w) ^ 2 < δ' ^ 2 := by
      calc ∑ k, lawDist (R.reader t k v) (R.reader t k w) ^ 2 ≤ ∑ _k : R.Probe, η₀ ^ 2 :=
            Finset.sum_le_sum fun k _ => by
              have h0 := accommodative_homomorphism_lawDist_nonneg (R.reader t k v)
                (R.reader t k w)
              nlinarith [hd k]
        _ = n * η₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < δ' ^ 2 := by
            have hk0 : 0 < (n + 1) ^ 2 - n := by nlinarith
            rw [hη₀, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
            nlinarith [mul_pos (pow_pos hδ'pos 2) hk0]
    have hs : Real.sqrt (∑ k, lawDist (R.reader t k v) (R.reader t k w) ^ 2) < δ' :=
      (Real.sqrt_lt' hδ'pos).2 hsq
    exact ⟨v, w, hv, hw, lt_of_le_of_lt (R.stable t v hvi w hwi) (hψlt _ (Real.sqrt_nonneg _) hs)⟩
  · rcases hk with hk | hk
    · exact absurd hk (ht (R.actualTrial k)).2.1
    · exact absurd hk (ht (R.refTrial k)).2.1

/-- The reading of each defined live role is close to the reference representation of its
value. -/
theorem accommodative_homomorphism_defined_close {P : TracedExecution A X θ} {ψ : ℝ → ℝ}
    (hψ0 : ψ 0 = 0) (hψ : Tendsto ψ (𝓝[>] 0) (𝓝 0))
    (hD : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0))
    (amb : Set C.History)
    (hdef : ∀ h ∉ amb, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i, ∀ c,
      P.semantic h i r = some c →
        (∃ k, P.DirectCheck h i r c k) ∨ Nonempty (P.ResponseCheck ψ h i r c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ h ∉ amb, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i, ∀ c,
      P.semantic h i r = some c → P.Close ε t h i r c := by
  rw [Filter.eventually_all]
  intro h
  by_cases hh : h ∈ amb
  · exact Filter.Eventually.of_forall fun t hn => absurd hh hn
  · have key : ∀ᶠ t in atTop, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i, ∀ c,
        P.semantic h i r = some c → P.Close ε t h i r c := by
      refine accommodative_homomorphism_forall_le _ fun i hi => ?_
      refine (Filter.eventually_all_finset ((P.history h).live i)).2 fun r hr => ?_
      by_cases hs : ∃ c, P.semantic h i r = some c
      · obtain ⟨c, hc⟩ := hs
        have hmain : ∀ᶠ t in atTop, P.Close ε t h i r c := by
          rcases hdef h hh i hi r hr c hc with ⟨k, hk⟩ | hne
          · exact accommodative_homomorphism_direct_close hD hk hε
          · exact accommodative_homomorphism_response_close hψ0 hψ hD hne.some hε
        refine hmain.mono fun t ht c' hc' => ?_
        have : c' = c := Option.some.inj (hc'.symm.trans hc)
        subst this
        exact ht
      · exact Filter.Eventually.of_forall fun t c hc => absurd ⟨c, hc⟩ hs
    exact key.mono fun t ht _ => ht

/-- On the undefined roles the prescribed value is reproduced. -/
theorem accommodative_homomorphism_undefined {P : TracedExecution A X θ}
    (hD : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0))
    (amb : Set C.History)
    (hund : ∀ h ∉ amb, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i,
      P.semantic h i r = none → ∃ k, P.UndefinedCheck h i r k) :
    ∀ᶠ t in atTop, ∀ h ∉ amb, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i,
      P.semantic h i r = none → P.actual t h i r = some none := by
  filter_upwards [accommodative_homomorphism_small hD one_pos] with t ht h hh i hi r hr hn
  obtain ⟨k, hk⟩ := hund h hh i hi r hr hn
  rcases hk t with ⟨ha, _⟩ | hf
  · exact ha
  · exact absurd hf (ht ⟨h, k⟩).2.1

/-- A separating use of two classes keeps their references at a distance bounded below. -/
theorem accommodative_homomorphism_separate {P : TracedExecution A X θ}
    (hD : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0)) {q : Q} {i : P.Site q}
    {c c' : A.SemClass q} (U : P.SeparatingUse q i c c') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∃ v w, P.ref t q i c = some v ∧ P.ref t q i c' = some w ∧
      δ ≤ ‖v - w‖ := by
  have hg4 : 0 < U.gap / 4 := by linarith [U.gap_pos]
  obtain ⟨δ, hδpos, hδ⟩ := accommodative_homomorphism_nhds (Set.Ici 0) U.modulus
    U.modulus_tendsto (half_pos U.gap_pos)
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [accommodative_homomorphism_small hD hg4] with t ht
  rcases U.recorded t with ⟨v, w, hv, hw, hvs, hws, ⟨hq, hp, h1⟩, ⟨hq', hp', h2⟩⟩ | hf | hf
  · refine ⟨v, w, hv, hw, ?_⟩
    by_contra hlt
    push_neg at hlt
    have d1 := (ht U.first).2.2.1 _ _ _ _ h1
    have d2 := (ht U.second).2.2.1 _ _ _ _ h2
    rw [accommodative_homomorphism_lawDist_equiv] at d2
    have hm : U.modulus ‖v - w‖ < U.gap / 2 := by
      have := hδ ‖v - w‖ (Set.mem_Ici.2 (norm_nonneg _))
        (by rw [abs_of_nonneg (norm_nonneg _)]; exact hlt)
      exact lt_of_le_of_lt (le_abs_self _) this
    have hc := U.continuous t v hvs w hws
    have htri := accommodative_homomorphism_lawDist_tri4 U.target (U.reader t v) (U.reader t w)
      U.target'
    have e1 := accommodative_homomorphism_lawDist_comm U.target (U.reader t v)
    have hs := U.separated
    linarith
  · exact absurd hf (ht U.first).2.1
  · exact absurd hf (ht U.second).2.1

/-- The value of the result role after a step of the joint history. -/
theorem accommodative_homomorphism_step_result {V : Type*} [DecidableEq V] {Cr : V → Type*}
    (T : JointHistory V Cr) (i : ℕ) (s : T.State i) (hr : T.result i ∈ T.live (i + 1)) :
    T.value (T.step i s) (T.result i) =
      strictApply (T.op i) (fun j => T.value s (T.operand i j)) := by
  unfold JointHistory.value
  rw [dif_pos hr]
  exact dif_pos rfl

/-- Strict application commutes with a pointwise change of the arguments. -/
theorem accommodative_homomorphism_strictApply_map {n : ℕ} {D D' : Fin n → Type*} {B : Type*}
    (g : (∀ j, D' j) → Option B) (φ : ∀ j, D j → D' j) (v : ∀ j, Option (D j)) :
    strictApply (fun a => g (fun j => φ j (a j))) v = strictApply g (fun j => (v j).map (φ j)) := by
  unfold strictApply
  by_cases h : ∀ j, (v j).isSome
  · have h' : ∀ j, ((v j).map (φ j)).isSome := fun j => by simpa using h j
    rw [dif_pos h, dif_pos h']
    refine congrArg g (funext fun j => ?_)
    have key : ∀ (o : Option (D j)) (ho : o.isSome = true) (ho' : (o.map (φ j)).isSome = true),
        φ j (o.get ho) = (o.map (φ j)).get ho' := by
      intro o ho ho'
      cases o with
      | none => simp at ho
      | some a => rfl
    exact key _ (h j) (h' j)
  · have h' : ¬ ∀ j, ((v j).map (φ j)).isSome := fun hh => h fun j => by simpa using hh j
    rw [dif_neg h, dif_neg h']

/-- The semantic value of the result role after an act is the result of the row of the act. -/
theorem accommodative_homomorphism_semantic_rowOf {P : TracedExecution A X θ} (h : C.History)
    (i : ℕ) (hres : (P.history h).result i ∈ (P.history h).live (i + 1)) :
    P.semantic h (i + 1) ((P.history h).result i) = (P.rowOf h i).result := by
  have hres' : (P.history h).result i ∈ (P.history h).joint.live (i + 1) := hres
  show (P.history h).joint.value ((P.history h).joint.step i
    ((P.history h).joint.compose i (P.start h))) ((P.history h).result i) = _
  refine (accommodative_homomorphism_step_result _ i _ hres').trans ?_
  exact accommodative_homomorphism_strictApply_map (A.quotientOp ((P.history h).constructor i))
    (fun j => A.castClass ((P.history h).operand_type i j)) _

/-- A history has at least one trial. -/
theorem accommodative_homomorphism_trial_nonempty (h : C.History) : Nonempty (C.Trial h) := by
  by_contra hne
  haveI : IsEmpty (C.Trial h) := not_nonempty_iff.1 hne
  have := C.lam_sum h
  simp at this

/-- An accepted reading is traced. -/
theorem accommodative_homomorphism_traced {P : TracedExecution A X θ} {t : ℕ} {h : C.History}
    {i : ℕ} {r : P.Role h} (ha : (P.actual t h i r).isSome) : P.Traced t h i r := by
  unfold TracedExecution.actual at ha
  rcases hrc : P.reached t h i with _ | p0
  · rw [hrc] at ha
    simp at ha
  · rw [hrc] at ha
    exact P.read_traced t h i r p0 (by simpa using ha)

end Data

/-! ### Lemma 803. Sufficient criteria of consistency -/

section Criteria
variable {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : PredictionSetting Ω Tok E} {C : TrialCatalog.{z}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- The sum of the squared norms of the blocks of a history in the vector of discrepancies is
its weighted mean square error. -/
theorem sufficient_criteria_weightedBlocks {C₁ : TrialCatalog.{z}} {Θ₁ : Type s}
    (X₁ : CatalogExecution C₁ Θ₁) (G : C₁.History → ℝ) (θ₁ : Θ₁) :
    weightedBlocks (X := X₁) G (X₁.Y θ₁) = ∑ h, C₁.μ h * G h * X₁.e θ₁ h := by
  have hY : ∀ i : C₁.Index, ‖X₁.Y θ₁ i‖ ^ 2 = C₁.weight i * ‖X₁.y θ₁ i‖ ^ 2 := by
    intro i
    simp only [CatalogExecution.Y, WithLp.equiv_symm_pi_apply]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (show 0 ≤ C₁.weight i from (mul_pos (C₁.μ_pos _) (C₁.lam_pos _ _)).le)]
  unfold weightedBlocks
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : ∑ j, ‖X₁.Y θ₁ ⟨h, j⟩‖ ^ 2 = C₁.μ h * X₁.e θ₁ h := by
    simp only [hY]
    unfold CatalogExecution.e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TrialCatalog.weight]
    ring
  rw [h1]
  ring

/-- The weighted blocks of the vector of discrepancies are the error weighted by the saving. -/
theorem sufficient_criteria_saving {C₁ : TrialCatalog.{z}} {Θ₁ : Type s}
    (X₁ : CatalogExecution C₁ Θ₁) (W : ℕ → C₁.History → ExecutionWays.{r}) (θ₁ : ℕ → Θ₁)
    (t : ℕ) :
    weightedBlocks (X := X₁) (fun h => (W t h).saving) (X₁.Y (θ₁ t)) = savingError X₁ W θ₁ t :=
  sufficient_criteria_weightedBlocks X₁ _ (θ₁ t)

/-- The gradient of the defect `D = ‖Y‖²` is `2 U* Y`. -/
theorem sufficient_criteria_gradient_D (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I) :
    gradient (fun z => ‖X.Y z‖ ^ 2) (θ t) = (2 : ℝ) • adjoint (g.U t) (X.Y (θ t)) := by
  have hd := (g.hU t ht).norm_sq
  have hdiff : DifferentiableAt ℝ (fun z => ‖X.Y z‖ ^ 2) (θ t) := hd.differentiableAt
  refine ext_inner_right ℝ fun v => ?_
  rw [← progress_fderiv_apply _ _ hdiff v, hd.fderiv, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  simp [innerSL_apply]

/-- The gradient of the risk is `C Y + e`. -/
theorem sufficient_criteria_gradient_R (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I)
    (hθ : θ t ∈ L.Θ) :
    gradient L.R (θ t) = g.contractMap t (X.Y (θ t)) + g.remainder t := by
  rw [g.gradient_eq t ht hθ]
  show adjoint (g.Az t) (naturalError L (θ t)) =
    adjoint (g.Az t) (g.T (X.Y (θ t))) + adjoint (g.Az t) (naturalError L (θ t) - g.T (X.Y (θ t)))
  rw [← map_add, add_sub_cancel]

/-- The adjoint of `T* A - U` is `C - U*`. -/
theorem sufficient_criteria_adjoint_sub (g : TrialGeometry L X θ I) (t : ℕ) (u : X.Space) :
    adjoint ((adjoint g.T).comp (g.Az t) - g.U t) u = g.contractMap t u - adjoint (g.U t) u := by
  rw [map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  try rfl

/-- A vector close to `u` has the inner product with `u` bounded from below. -/
theorem sufficient_criteria_inner_lower {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u p : F) (ρ : ℝ) (hρ : ‖p - u‖ ≤ ρ * ‖u‖) :
    (1 - ρ) * ‖u‖ ^ 2 ≤ @inner ℝ F _ u p := by
  have h1 : @inner ℝ F _ u p = ‖u‖ ^ 2 + @inner ℝ F _ u (p - u) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have h2 := abs_real_inner_le_norm u (p - u)
  have h3 := neg_abs_le (@inner ℝ F _ u (p - u))
  have h4 : ‖u‖ * ‖p - u‖ ≤ ‖u‖ * (ρ * ‖u‖) := mul_le_mul_of_nonneg_left hρ (norm_nonneg u)
  nlinarith

/-- The core estimate: the inner product of `2u` and `p + e`. -/
theorem sufficient_criteria_core {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u p e : F) (κ b m S : ℝ) (hκ : 0 < κ)
    (hp : κ * ‖u‖ ^ 2 ≤ @inner ℝ F _ u p) (he : |@inner ℝ F _ u e| ≤ b * ‖u‖)
    (hS : m * S ≤ ‖u‖ ^ 2) :
    κ * m * S - b ^ 2 / κ ≤ @inner ℝ F _ ((2 : ℝ) • u) (p + e) := by
  rw [real_inner_smul_left, inner_add_right]
  have hAM : 2 * b * ‖u‖ ≤ κ * ‖u‖ ^ 2 + b ^ 2 / κ := by
    have h : κ * ‖u‖ ^ 2 + b ^ 2 / κ - 2 * b * ‖u‖ = (κ * ‖u‖ - b) ^ 2 / κ := by
      field_simp
      ring
    have : 0 ≤ (κ * ‖u‖ - b) ^ 2 / κ := by positivity
    linarith
  have h1 := neg_abs_le (@inner ℝ F _ u e)
  have h2 := mul_le_mul_of_nonneg_left hS hκ.le
  nlinarith

/-- The remainder of Theorem 801 is the remainder of the piecewise smooth route. -/
theorem sufficient_criteria_remainder {Route : Type z} (route : E → Route) (t₀ : ℕ)
    (hI : ∀ t, t₀ ≤ t → (t ∈ I ↔ ¬ RouteChange route θ t)) (b j : ℕ → ℝ) (η M κ : ℝ) (t : ℕ)
    (ht : t₀ ≤ t) :
    accommodationRemainder L θ route η M (fun t => b t ^ 2 / κ) j t =
      routedRemainder I
        (fun t => η * b t ^ 2 / κ + M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2) j t := by
  unfold accommodationRemainder routedRemainder
  by_cases h : RouteChange route θ t
  · rw [if_pos h, if_neg (fun h' => (hI t ht).1 h' h)]
  · rw [if_neg h, if_pos ((hI t ht).2 h)]
    beta_reduce
    ring

end Criteria

/-! ### Lemma 804. Target concentrated on the stop symbol -/

/-- The value of the masked softmax at an allowed token. -/
theorem target_on_stop_symbol_apply {W : Type u} [Fintype W] (S : Finset W) (l : W → ℝ) (a : W)
    (ha : a ∈ S) : maskedSoftmax S l a = Real.exp (l a) / ∑ b ∈ S, Real.exp (l b) := by
  unfold maskedSoftmax
  rw [if_pos ha]

/-- At finite logits the stop symbol gets a mass below one when another token is allowed. -/
theorem target_on_stop_symbol_lt_one {W : Type u} [Fintype W] (S : Finset W) (eos : W)
    (heos : eos ∈ S) (hS : ∃ a ∈ S, a ≠ eos) (l : W → ℝ) : maskedSoftmax S l eos < 1 := by
  classical
  obtain ⟨a, haS, hne⟩ := hS
  rw [target_on_stop_symbol_apply S l eos heos,
    div_lt_one (Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨eos, heos⟩)]
  have hsub : ({eos, a} : Finset W) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact heos
    · rw [Finset.mem_singleton.1 hx]; exact haS
  have hpair : Real.exp (l eos) + Real.exp (l a) ≤ ∑ b ∈ S, Real.exp (l b) :=
    calc Real.exp (l eos) + Real.exp (l a) = ∑ b ∈ ({eos, a} : Finset W), Real.exp (l b) := by
          rw [Finset.sum_pair hne.symm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => (Real.exp_pos _).le)
  linarith [Real.exp_pos (l a)]

/-- The mass of the stop symbol is continuous in the logits of the allowed tokens. -/
theorem target_on_stop_symbol_tendsto {W : Type u} [Fintype W] (S : Finset W) (eos : W)
    (heos : eos ∈ S) (l : ℕ → W → ℝ) (lInf : W → ℝ)
    (hl : ∀ a ∈ S, Tendsto (fun t => l t a) atTop (𝓝 (lInf a))) :
    Tendsto (fun t => maskedSoftmax S (l t) eos) atTop (𝓝 (maskedSoftmax S lInf eos)) := by
  have hnum : Tendsto (fun t => Real.exp (l t eos)) atTop (𝓝 (Real.exp (lInf eos))) :=
    (Real.continuous_exp.tendsto _).comp (hl eos heos)
  have hden : Tendsto (fun t => ∑ b ∈ S, Real.exp (l t b)) atTop
      (𝓝 (∑ b ∈ S, Real.exp (lInf b))) :=
    tendsto_finset_sum S fun b hb => (Real.continuous_exp.tendsto _).comp (hl b hb)
  have hpos : (∑ b ∈ S, Real.exp (lInf b)) ≠ 0 :=
    (Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨eos, heos⟩).ne'
  have e : ∀ l' : W → ℝ, maskedSoftmax S l' eos = Real.exp (l' eos) / ∑ b ∈ S, Real.exp (l' b) :=
    fun l' => target_on_stop_symbol_apply S l' eos heos
  simp only [e]
  exact hnum.div hden hpos

/-- The defect is at least the weighted squared discrepancy of one trial. -/
theorem target_on_stop_symbol_defect_ge {C : TrialCatalog.{u}} {Θ : Type v}
    (X : CatalogExecution C Θ) (θ : Θ) (i : C.Index) :
    C.weight i * ‖X.y θ i‖ ^ 2 ≤ X.defect θ := by
  obtain ⟨h, j⟩ := i
  have h1 := (estimates_by_histories X θ).2 h j
  rw [le_div_iff₀ (mul_pos (C.μ_pos h) (C.lam_pos h j))] at h1
  show C.μ h * C.lam h j * ‖X.y θ ⟨h, j⟩‖ ^ 2 ≤ X.defect θ
  linarith

/-- A trial with a law whose target is concentrated on `eos` has the squared discrepancy
at least half of the squared complement of the probability of `eos`. -/
theorem target_on_stop_symbol_y_sq {C : TrialCatalog.{u}} {Θ : Type v}
    (X : CatalogExecution C Θ) (θ : Θ) (i : C.Index) (eos : X.Outcome i)
    (q p : X.Outcome i → ℝ) (hq : IsLaw q) (hp : IsLaw p) (hp1 : p eos = 1)
    (hres : X.result θ i = .law q p hq hp) :
    (1 - q eos) ^ 2 / 2 ≤ ‖X.y θ i‖ ^ 2 := by
  have hy : X.y θ i = (X.accounted θ i).discrepancy := rfl
  have hq1 : q eos ≤ 1 := by
    have := Finset.single_le_sum (f := q) (fun a _ => hq.nonneg a) (mem_univ eos)
    rwa [hq.total] at this
  have hq0 := hq.nonneg eos
  by_cases hab : i.1 ∈ X.linkAbsent θ
  · have hf : X.accounted θ i = .failure := by
      unfold CatalogExecution.accounted
      exact if_pos hab
    rw [hy, hf, (TrialResult.discrepancy_norm_sq (W := X.Outcome i) (E := X.Port i)).2.2.1]
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hq1)]
  · have hf : X.accounted θ i = X.result θ i := by
      unfold CatalogExecution.accounted
      exact if_neg hab
    rw [hy, hf, hres,
      (TrialResult.discrepancy_norm_sq (W := X.Outcome i) (E := X.Port i)).1 q p hq hp]
    have h1 := Finset.single_le_sum (f := fun a => (q a - p a) ^ 2) (fun a _ => sq_nonneg _)
      (mem_univ eos)
    simp only [hp1] at h1
    linarith

end
end LTIntRelease.LTInt.Ch8
