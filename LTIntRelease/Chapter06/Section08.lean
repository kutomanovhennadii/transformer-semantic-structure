/- Chapter 6, Section 6.8 of the paper: "The Price of Reading and the Possibility of Exchange".
Theorem 652 `price_of_residual_path`, Corollary 653 `two_independent_roles`, Proposition 654
`payment_for_two_ways_of_reading`, Lemma 655 `natural_donor_comparison`, Lemma 657
`comparison_of_complete_computations`, Proposition 658 `linear_accessibility`, Proposition 660
`free_coordinates`, Theorem 661 `sufficient_reserve`, Corollary 662 `exact_substitution_at_minimum`, Theorem 664 `joint_economic_gap`,
Propositions 665 `budget_without_neutral_deletion`, 666 `spectral_budget`, 667 `assembly_from_donors`. -/
import LTIntRelease.Chapter06.Section08.Lemmas.Reading

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w z

/-! ### Definition 650. Price on a complete live boundary -/

/- Definition 650: `PortPrice` in `Section08/Definitions.lean`. -/

section Statements
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### Theorem 652. Price of the residual path -/

open Classical in
/-- Theorem 652. Price of the residual path. The kernel `k`, the number `M` and the coefficient `α`
are `T.H.kernel`, `T.H.offDiagonal` and `T.H.α`. -/
theorem price_of_residual_path (T : PortPrice X C I K W) (hT : T.Independent) (ha : 0 < T.a) :
    -- 1. the estimates of the price
    ((0 ≤ T.H.α ∧ T.H.α < 1) ∧
      tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ T.H.α * T.B ∧
      T.a ≤ T.b + T.H.α * T.B ∧
      T.a + (1 - T.H.α) * T.B ≤ T.cost ∧
      (T.a - T.H.α * T.cost) / (1 - T.H.α) ≤ T.participation) ∧
    -- 2. the kernel and the coefficient for the full space `U`
    (T.H.Full →
      (∀ x y, T.H.kernel x y =
        (if T.S x = T.S y then (valueMass T.μ T.S (T.S x))⁻¹ else 0) - 1) ∧
      (∀ m, IsLeast (valueMass T.μ T.S '' {s | ∃ x y, x ≠ y ∧ T.S x = s ∧ T.S y = s}) m →
        T.H.α = Real.sqrt (1 - m)) ∧
      ((∀ x y, T.S x = T.S y → x = y) → T.H.α = 0)) := by
  have hα := alpha_lt_one T.H
  obtain ⟨he1, he2⟩ := price_estimates T hT
  have h3 := price_cost_ge T hT
  have hpart := price_participation_ge T hT ha
  refine ⟨⟨hα, he1, he2, h3, ?_⟩, ?_⟩
  · have h4 : (T.a - T.H.α * T.cost) / (1 - T.H.α) ≤ T.a - T.H.α * T.B := by
      rw [div_le_iff₀ (by linarith [hα.2])]
      nlinarith [mul_le_mul_of_nonneg_left h3 hα.1]
    exact h4.trans hpart
  · intro hF
    exact ⟨fun x y => price_kernel_full T.μ_pos T.μ_sum T.H hF x y,
      fun m hm => price_alpha_full T.μ_pos T.μ_sum T.H hF m hm,
      fun hinj => price_alpha_inj T.μ_pos T.μ_sum T.H hF hinj⟩

/-! ### Corollary 653. Two independent roles -/

open Classical in
/-- Corollary 653. Two independent roles. The residuals of the ports `G₁` are functions of the role `p₁`, those of
the other ports are functions of the role `p₂`; every function of one role is orthogonal to `H`; the ports of
each group may be set to zero. The proof does not use the independence of the roles from each other. -/
theorem two_independent_roles (T : PortPrice X C I K W) (ha : 0 < T.a) {U₁ U₂ : Type*} (p₁ : X → U₁)
    (p₂ : X → U₂) (G₁ : Finset I) (h₁ : ∀ i ∈ G₁, ∀ x y, p₁ x = p₁ y → T.R i x = T.R i y)
    (h₂ : ∀ i ∈ G₁ᶜ, ∀ x y, p₂ x = p₂ y → T.R i x = T.R i y)
    (ho₁ : ∀ (j : Fin T.r) (f : U₁ → ℝ), ∑ x, T.μ x * T.H.h j x * f (p₁ x) = 0)
    (ho₂ : ∀ (j : Fin T.r) (f : U₂ → ℝ), ∑ x, T.μ x * T.H.h j x * f (p₂ x) = 0)
    (hreg : ∀ j r : ∀ i, K i, (∀ i, j i = 0 ∨ ∃ x, j i = T.J i x) → (∀ i, r i = 0 ∨ ∃ x, r i = T.R i x) →
      (j, r) ∈ T.region) :
    let b₁ := ∑ i ∈ G₁, T.LR i * rowNorm T.μ (T.R i)
    let b₂ := ∑ i ∈ G₁ᶜ, T.LR i * rowNorm T.μ (T.R i)
    T.a + max b₁ b₂ ≤ T.cost ∧ 2 * T.a - T.cost ≤ T.participation ∧
      (T.cost < 2 * T.a → 0 < T.participation) ∧
      (T.cost < 3 * T.a / 2 → T.a / 2 < T.participation) := by
  intro b₁ b₂
  have hT : T.Independent := fun j r hj hr => hreg j r hj fun i => Or.inr (hr i)
  have hreg0 : ∀ r : ∀ i, K i, (∀ i, r i = 0 ∨ ∃ x, r i = T.R i x) → (0, r) ∈ T.region := fun r hr =>
    hreg 0 r (fun i => Or.inl rfl) hr
  have h3 : tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ b₂ :=
    price_one_group T G₁ hreg0 fun j => role_sum_zero p₁ _ (ho₁ j) _ fun x y hxy =>
      congrArg (T.G 0) (funext fun i => by
        by_cases hi : i ∈ G₁
        · rw [if_pos hi, if_pos hi, h₁ i hi x y hxy]
        · rw [if_neg hi, if_neg hi])
  have h4 : tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ b₁ := by
    have h5 := price_one_group T G₁ᶜ hreg0 fun j => role_sum_zero p₂ _ (ho₂ j) _ fun x y hxy =>
      congrArg (T.G 0) (funext fun i => by
        by_cases hi : i ∈ G₁ᶜ
        · rw [if_pos hi, if_pos hi, h₂ i hi x y hxy]
        · rw [if_neg hi, if_neg hi])
    rwa [compl_compl] at h5
  have h5 := price_a_le T hT
  have h6 := price_participation_neg T.toPortState ha
  have h7 : T.cost = T.b + (b₁ + b₂) := by
    unfold PortPrice.cost PortPrice.B
    rw [← sum_add_sum_compl G₁]
  have h8 : T.a + max b₁ b₂ ≤ T.cost := by
    rcases max_choice b₁ b₂ with h | h <;> rw [h] <;> linarith
  have h9 : 2 * T.a - T.cost ≤ T.participation := by
    have := le_max_right b₁ b₂
    linarith
  exact ⟨h8, h9, fun h => by linarith, fun h => by linarith⟩

/-! ### Proposition 654. Simultaneous payment for two ways of reading -/

/-- Proposition 654. Simultaneous payment for two ways of reading, `H = U`. `D` is the ensemble of prefixes and
contexts, `V` is the table of the responses of the output to the substitution of a record; the responses of an
arbitrary group are given by an arbitrary continuation of the same ports. -/
theorem payment_for_two_ways_of_reading (T : PortPrice X C I K W) [Fintype T.Label]
    (hS : Function.Surjective T.S) (hn : 2 ≤ Fintype.card T.Label) (hF : T.H.Full) (hT : T.Independent) :
    let D := T.contrasts hS hn
    let V := T.response hS hn T.G
    let σ := min 2 (T.H.α * Real.sqrt (Fintype.card T.Label - 1))
    let Δ := (T.cost - T.a) / (1 - T.H.α)
    -- 1. a residual independent of the value
    (D.IndependentOfClass T.residuals → ∀ (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (cont : (∀ i, K i) → (∀ i, K i) → C → E) (t : Option T.Label),
        D.rho (T.response hS hn cont) t = 0) ∧
    -- 2. repeated recognition and the response to the record through the cost of the residual
    ((∀ t, D.rho V t ≤ T.H.α * T.B) ∧ D.tnorm (D.Q T.Y - D.Q (D.valueTable V)) ≤ σ * T.B) ∧
    -- 3. both ways are paid
    (D.valueSize V ≤ T.b ∧ (0 < T.H.α →
      max (D.valueSize V) (T.a - D.rho V none) + D.rhoMax V / T.H.α ≤ T.cost)) ∧
    -- 4. the estimates through the gap of the price
    ((T.B ≤ Δ ∧ D.rhoMax V ≤ T.H.α * Δ ∧ T.a - σ * Δ ≤ D.valueSize V) ∧
      (T.cost = T.a → (∀ t, D.rho V t = 0) ∧ D.rhoBar V = 0 ∧ D.rhoHat V = 0 ∧ D.rhoMax V = 0)) := by
  intro D V σ Δ
  have hα := alpha_lt_one T.H
  have hB := price_B_nonneg T
  have hBD : T.B ≤ Δ := price_B_le T hT
  have hρ : ∀ t, D.rho V t ≤ T.H.α * T.B := ports_rho_le T hS hn hF hT
  have hmax : D.rhoMax V ≤ T.H.α * T.B := ciSup_le hρ
  have hnat : D.natural V = T.Y := ports_natural T hS hn hF
  have hσ : 0 ≤ σ := le_min zero_le_two (mul_nonneg hα.1 (Real.sqrt_nonneg _))
  have herr : D.tnorm (D.Q T.Y - D.Q (D.valueTable V)) ≤ σ * T.B := by
    rw [← hnat]
    rcases min_choice (2 : ℝ) (T.H.α * Real.sqrt (Fintype.card T.Label - 1)) with h | h
    · show _ ≤ min 2 (T.H.α * Real.sqrt (Fintype.card T.Label - 1)) * T.B
      rw [h]
      exact ports_value_error T hS hn hF hT
    · show _ ≤ min 2 (T.H.α * Real.sqrt (Fintype.card T.Label - 1)) * T.B
      rw [h]
      exact (D.natural_sub_value V).trans (ports_rhoHat_le T hS hn hF hT)
  have hval : D.valueSize V ≤ T.b := ports_value_size T hS hn hF hT
  have hneg : T.a - D.rho V none ≤ T.b := by
    have h1 := price_a_le T hT
    have h2 : T.H.Q T.ν T.Yneg = D.Q T.Yneg := D.HQ_full T.H hF _
    rw [h2] at h1
    have h3 : tableNorm T.μ T.ν (D.Q T.Yneg) = D.rho V none := rfl
    rw [h3] at h1
    linarith
  have hsize : T.a - σ * T.B ≤ D.valueSize V := by
    have h1 := D.tnorm_triangle (D.Q T.Y) (D.Q (D.valueTable V))
    have h2 : D.tnorm (D.Q T.Y) = T.a := by
      rw [← D.HQ_full T.H hF]
      rfl
    have h3 : D.tnorm (D.Q (D.valueTable V)) = D.valueSize V := rfl
    linarith
  refine ⟨fun hR E _ _ cont t => ?_, ⟨hρ, herr⟩, ⟨hval, fun hα0 => ?_⟩, ⟨hBD, ?_, ?_⟩, fun hc => ?_⟩
  · have h1 : D.Q (T.response hS hn cont t) = 0 := by
      funext x c
      rw [D.Q_row]
      have h2 : (fun c => D.classMean (fun y => T.response hS hn cont t y c) (D.S x) -
          D.mean fun y => T.response hS hn cont t y c) = fun _ => (0 : E) := funext fun c =>
        sub_eq_zero.2 (D.classMean_of_independent hR (fun r => cont (T.recordOf hS hn t) r c) _)
      rw [h2, D.PC_zero]
      rfl
    unfold Contrasts.rho
    rw [h1]
    exact D.tnorm_zero
  · have h1 : D.rhoMax V / T.H.α ≤ T.B := by
      rw [div_le_iff₀ hα0, mul_comm]
      exact hmax
    have h2 := max_le hval hneg
    unfold PortPrice.cost
    linarith
  · exact hmax.trans (mul_le_mul_of_nonneg_left hBD hα.1)
  · have h1 := mul_le_mul_of_nonneg_left hBD hσ
    linarith
  · have hB0 : T.B = 0 := by
      refine le_antisymm (hBD.trans (le_of_eq ?_)) hB
      show (T.cost - T.a) / (1 - T.H.α) = 0
      rw [hc, sub_self, zero_div]
    have h1 : ∀ t, D.rho V t = 0 := fun t => by
      refine le_antisymm ((hρ t).trans (le_of_eq ?_)) (D.rho_nonneg V t)
      rw [hB0, mul_zero]
    refine ⟨h1, ?_, ?_, ?_⟩
    · unfold Contrasts.rhoBar
      simp only [h1]
      simp
    · unfold Contrasts.rhoHat
      simp only [h1]
      simp
    · refine le_antisymm (ciSup_le fun t => (h1 t).le) ?_
      exact (D.rho_nonneg V none).trans (D.rho_le_max V none)

/-! ### Lemma 655. Comparison with a natural donor -/

/-- Lemma 655. Comparison with a natural donor. -/
theorem natural_donor_comparison (T : PortPrice X C I K W) :
    -- 1. a compatible pair
    (∀ x y, T.Compatible x y →
      T.swapError x y ≤ ∑ i, T.LR i * ‖T.R i x - T.R i y‖ ∧
      ∑ i, T.LR i * ‖T.R i x - T.R i y‖ ≤ Real.sqrt ((T.μ x)⁻¹ + (T.μ y)⁻¹) * T.B) ∧
    -- 2. independent rows, when all pairs of rows are admissible
    ((∀ x y, T.Compatible x y) →
      Real.sqrt (∑ x, ∑ y, T.μ x * T.μ y * T.swapError x y ^ 2) ≤ Real.sqrt 2 * T.B) ∧
    (T.Independent → (∀ x y, T.Compatible x y) ∧
      Real.sqrt 2 * T.B ≤ Real.sqrt 2 * (T.cost - T.a) / (1 - T.H.α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hc
    have h1 : T.swapError x y ≤ ∑ i, T.LR i * ‖T.R i x - T.R i y‖ :=
      price_residual_telescope T (T.records y) (T.residuals x) (T.residuals y) hc
    refine ⟨h1, ?_⟩
    calc ∑ i, T.LR i * ‖T.R i x - T.R i y‖
        ≤ ∑ i, T.LR i * (Real.sqrt ((T.μ x)⁻¹ + (T.μ y)⁻¹) * rowNorm T.μ (T.R i)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (donor_two_row_bound T.μ T.μ_pos (T.R i) x y) (T.LR_nonneg i)
      _ = Real.sqrt ((T.μ x)⁻¹ + (T.μ y)⁻¹) * T.B := by
          unfold PortPrice.B
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
  · intro hcomp
    have h1 := price_pair_sq T.μ (fun x => (T.μ_pos x).le) T.μ_sum T.LR T.LR_nonneg T.R
      (price_R_center T.toPortState) T.swapError (fun x y => Real.sqrt_nonneg _) fun x y =>
        price_residual_telescope T (T.records y) (T.residuals x) (T.residuals y) (hcomp x y)
    calc Real.sqrt (∑ x, ∑ y, T.μ x * T.μ y * T.swapError x y ^ 2) ≤ Real.sqrt (2 * T.B ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * T.B := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (price_B_nonneg T)]
  · intro hT
    refine ⟨fun x y s => price_mix_res T hT (T.records y) (fun i => Or.inr ⟨y, rfl⟩)
      (T.residuals x) (T.residuals y) (fun i => ⟨x, rfl⟩) (fun i => ⟨y, rfl⟩) s, ?_⟩
    have h4 := price_B_le T hT
    calc Real.sqrt 2 * T.B ≤ Real.sqrt 2 * ((T.cost - T.a) / (1 - T.H.α)) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
      _ = _ := (mul_div_assoc _ _ _).symm

end Statements

/-! ### Definition 656. Cost minimum -/

/- Definition 656: `AttainsMinimum` in `Section08/Definitions.lean`. -/

/-! ### Lemma 657. Comparison of complete ways of computing -/

/-- Lemma 657. Comparison of complete ways of computing. `covers e` are the requirements fulfilled by the paid
alternative `e`; `A` is a complete cover. -/
theorem comparison_of_complete_computations {ι ε : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (price : ε → ℝ) (covers : ε → Finset ι) (h : ∀ e, ∑ i ∈ covers e, w i ≤ price e) (A : Finset ε)
    (hA : ∀ i, ∃ e ∈ A, i ∈ covers e) : ∑ i, w i ≤ ∑ e ∈ A, price e := by
  classical
  calc ∑ i, w i ≤ ∑ i, ∑ e ∈ A, if i ∈ covers e then w i else 0 := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨e, he, hi⟩ := hA i
        have h1 := single_le_sum (f := fun e => if i ∈ covers e then w i else 0)
          (fun e _ => by
            show 0 ≤ if i ∈ covers e then w i else 0
            split_ifs
            · exact hw i
            · exact le_rfl) he
        refine le_trans (le_of_eq ?_) h1
        exact (if_pos hi).symm
    _ = ∑ e ∈ A, ∑ i ∈ covers e, w i := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter]
        exact sum_congr (by ext i; simp) fun _ _ => rfl
    _ ≤ _ := sum_le_sum fun e _ => h e

/-! ### Proposition 658. Linear accessibility of the record -/

/-- Proposition 658. Linear accessibility of the record. The port transmits `D h + u`, where `h` runs over all
values of `r` coordinates and `u` over the space `U_R` of the residual; `π` is the quotient map by `U_R`. -/
theorem linear_accessibility {r : ℕ} {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    (D : (Fin r → ℝ) →ₗ[ℝ] V) (UR : Submodule ℝ V) (A : (Fin r → ℝ) →ₗ[ℝ] Y) :
    ((∃ L : V →ₗ[ℝ] Y, ∀ h, ∀ u ∈ UR, L (D h + u) = A h) ↔
      LinearMap.ker (UR.mkQ.comp D) ≤ LinearMap.ker A) ∧
    ((∃ L : V →ₗ[ℝ] Y, ∀ h, ∀ u ∈ UR, L (D h + u) = A h) → Function.Injective A →
      Module.finrank ℝ (LinearMap.range (UR.mkQ.comp D)) = r) := by
  have h1 : (∃ L : V →ₗ[ℝ] Y, ∀ h, ∀ u ∈ UR, L (D h + u) = A h) ↔
      LinearMap.ker (UR.mkQ.comp D) ≤ LinearMap.ker A := by
    rw [← P05.actual_linear_reader_iff]
    constructor
    · rintro ⟨L, hL⟩
      have hU : UR ≤ LinearMap.ker L := fun u hu => by
        have h2 := hL 0 u hu
        rwa [map_zero, zero_add, map_zero] at h2
      refine ⟨UR.liftQ L hU, LinearMap.ext fun h => ?_⟩
      show UR.liftQ L hU (UR.mkQ (D h)) = A h
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      have h2 := hL h 0 UR.zero_mem
      rwa [add_zero] at h2
    · rintro ⟨L, hL⟩
      refine ⟨L.comp UR.mkQ, fun h u hu => ?_⟩
      have h2 : UR.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero UR).2 hu
      show L (UR.mkQ (D h + u)) = A h
      rw [map_add, h2, add_zero]
      exact congrArg (fun B : (Fin r → ℝ) →ₗ[ℝ] Y => B h) hL
  refine ⟨h1, fun hL hA => ?_⟩
  have h2 : LinearMap.ker (UR.mkQ.comp D) = ⊥ :=
    le_bot_iff.1 ((h1.1 hL).trans (le_of_eq (LinearMap.ker_eq_bot.2 hA)))
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 h2), Module.finrank_fin_fun]

/-! ### Proposition 660. Free coordinates of an actual channel -/

/-- Proposition 660. Free coordinates of an actual channel. `O` collects all old linear outputs and direct
readings of the values, `P` is the orthogonal projector onto its kernel, `k = K h` is the new record. The third
statement concerns the attention sums with arbitrary unchanged weights `ω`. -/
theorem free_coordinates {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup F] [Module ℝ F] (O : V →ₗ[ℝ] F) {r : ℕ} (hr : r ≤ Module.finrank ℝ (LinearMap.ker O)) :
    ∃ e : Fin r → V, Orthonormal ℝ e ∧ (∀ j, O (e j) = 0) ∧
      ∀ {Q : Type*} [Fintype Q] (v : Q → V) (k : Q → Fin r → ℝ),
        let v' := fun q => v q - projOn (LinearMap.ker O) (v q) + ∑ j, k q j • e j
        (∀ q, O (v' q) = O (v q)) ∧ (∀ q j, inner (𝕜 := ℝ) (e j) (v' q) = k q j) ∧
          ∀ ω : Q → ℝ, O (∑ q, ω q • v' q) = O (∑ q, ω q • v q) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ (LinearMap.ker O))) ℝ (LinearMap.ker O)) :=
    ⟨stdOrthonormalBasis ℝ (LinearMap.ker O)⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → V, e = fun j => (b (Fin.castLE hr j) : V) := ⟨_, rfl⟩
  have heo : Orthonormal ℝ e := by
    rw [he]
    exact (b.orthonormal.comp (Fin.castLE hr) (Fin.castLE_injective hr)).comp_linearIsometry
      (LinearMap.ker O).subtypeₗᵢ
  have hker : ∀ j, e j ∈ LinearMap.ker O := fun j => by
    rw [he]
    exact (b (Fin.castLE hr j)).2
  refine ⟨e, heo, fun j => hker j, fun {Q} _ v k => ?_⟩
  intro v'
  have h1 : ∀ q, O (v' q) = O (v q) := by
    intro q
    show O (v q - projOn (LinearMap.ker O) (v q) + ∑ j, k q j • e j) = O (v q)
    have h2 : O (projOn (LinearMap.ker O) (v q)) = 0 := ((LinearMap.ker O).orthogonalProjection (v q)).2
    have h3 : O (∑ j, k q j • e j) = 0 :=
      (LinearMap.ker O).sum_mem fun j _ => (LinearMap.ker O).smul_mem _ (hker j)
    rw [map_add, map_sub, h2, h3, sub_zero, add_zero]
  refine ⟨h1, fun q j => ?_, fun ω => ?_⟩
  · show inner (𝕜 := ℝ) (e j) (v q - projOn (LinearMap.ker O) (v q) + ∑ i, k q i • e i) = k q j
    have h2 : inner (𝕜 := ℝ) (e j) (v q - projOn (LinearMap.ker O) (v q)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hker j)
        ((LinearMap.ker O).sub_orthogonalProjection_mem_orthogonal (v q))
    rw [inner_add_right, h2, zero_add]
    exact heo.inner_right_fintype (k q) j
  · simp only [map_sum, map_smul, h1]

section Exchange
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]

/-! ### Theorem 661. Sufficient reserve for positive participation -/

/-- Theorem 661. Sufficient reserve for positive participation. `P` is the class of configurations
allowed by the profile; the continuation `T` is that of the configuration `θ`, and its natural
response is among the preserved functions. `record φ` and `reader φ` are the record installed in the
configuration `φ` and its reader. -/
theorem sufficient_reserve {O : Type w} [Fintype O] (T : PortPrice X C I K (EuclideanSpace ℝ O))
    (hT : T.Independent) (ha : 0 < T.a)
    (P : CostProblem.{z}) (θ : P.Config) (hθ : P.AttainsMinimum θ) (hcost : P.cost θ = T.cost)
    (table : P.Functions → X → C → EuclideanSpace ℝ O) (htable : table (P.preserved θ) = T.Y)
    -- the preserved table is `T₀(c) + A_c h(x)`
    (T₀ : C → O → ℝ) (A : C → Matrix O (Fin T.r) ℝ) (hA : ∑ c, T.ν c • A c = 0)
    (hY : ∀ x c o, table (P.preserved θ) x c o = T₀ c o + (A c).mulVec (fun j => T.H.h j x) o)
    (record : P.Config → X → Fin T.r → ℝ) (reader : P.Config → Matrix (C × O) (Fin T.r) ℝ) :
    -- the matrices of the statement: `K² = Aᵀ A + τ² I`, the record is injective, the reader is
    -- contracting, `D K = A` and `‖K h‖_μ² = a² + τ² r`
    (∀ τ : ℝ, 0 < τ →
      (recordMatrix (assembled T.ν A) τ).PosSemidef ∧
      recordMatrix (assembled T.ν A) τ * recordMatrix (assembled T.ν A) τ =
        (assembled T.ν A).transpose * assembled T.ν A + τ ^ 2 • (1 : Matrix _ _ ℝ) ∧
      Function.Injective (recordMatrix (assembled T.ν A) τ).mulVec ∧
      (∀ v : Fin T.r → ℝ, ∑ p, (recordReader (assembled T.ν A) τ).mulVec v p ^ 2 ≤ ∑ j, v j ^ 2) ∧
      recordReader (assembled T.ν A) τ * recordMatrix (assembled T.ν A) τ = assembled T.ν A ∧
      ∑ x, T.μ x * ∑ j, (recordMatrix (assembled T.ν A) τ).mulVec (fun j => T.H.h j x) j ^ 2 =
        T.a ^ 2 + τ ^ 2 * T.r) ∧
    -- 1. the installation at one `τ` forces a positive participation at the cost minimum
    (0 < T.H.α →
      (∃ τ : ℝ, 0 < τ ∧ τ ^ 2 * T.r < T.a ^ 2 * ((T.H.α)⁻¹ ^ 2 - 1) ∧
        ∃ φ, P.Competitor θ φ ∧
          (∀ x, record φ x = (recordMatrix (assembled T.ν A) τ).mulVec (fun j => T.H.h j x)) ∧
          reader φ = recordReader (assembled T.ν A) τ ∧
          P.cost φ ≤ Real.sqrt (∑ x, T.μ x * ∑ j, record φ x j ^ 2)) →
      0 < T.participation) ∧
    -- 2. for `α = 0` the assumption of installation is not needed
    (T.H.α = 0 → 0 < T.participation) := by
  have hQ : ∀ x c o, T.H.Q T.ν T.Y x c o = (A c).mulVec (fun j => T.H.h j x) o :=
    fun x c o => reserve_Q_apply T.toPortState T₀ A hA (fun x c o => by
      have h := hY x c o
      rwa [htable] at h) x c o
  have hrec := fun τ => reserve_record_energy T.toPortState A hQ τ
  refine ⟨fun τ hτ => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := reserve_gram_facts (assembled T.ν A) hτ
    exact ⟨h1, h2, h3, h4, h5, hrec τ⟩
  · rintro hαpos ⟨τ, hτ, hτr, φ, hφ, hrecφ, -, hcostφ⟩
    have hα := alpha_lt_one T.H
    have hmin := hθ.2 φ hφ
    have hcφ : T.cost ≤ P.cost φ := by
      rw [← hcost]
      exact not_lt.1 hmin
    have hrecsum : ∑ x, T.μ x * ∑ j, record φ x j ^ 2 = T.a ^ 2 + τ ^ 2 * T.r := by
      rw [← hrec τ]
      exact sum_congr rfl fun x _ => by rw [hrecφ x]
    rw [hrecsum] at hcostφ
    have hlt : Real.sqrt (T.a ^ 2 + τ ^ 2 * T.r) < T.a / T.H.α := by
      rw [Real.sqrt_lt' (div_pos ha hαpos)]
      have e : (T.a / T.H.α) ^ 2 = T.a ^ 2 * (T.H.α⁻¹ ^ 2) := by
        rw [div_eq_mul_inv, mul_pow]
      rw [e]
      nlinarith [hτr]
    have hcl : T.cost < T.a / T.H.α := lt_of_le_of_lt (hcφ.trans hcostφ) hlt
    by_contra hneg
    push_neg at hneg
    have hpart := (price_of_residual_path T hT ha).1.2.2.2.2
    have h1 : (T.a - T.H.α * T.cost) / (1 - T.H.α) ≤ 0 := hpart.trans hneg
    rw [div_le_iff₀ (by linarith [hα.2])] at h1
    rw [lt_div_iff₀ hαpos] at hcl
    nlinarith
  · intro hα0
    have hpart := (price_of_residual_path T hT ha).1.2.2.2.2
    rw [hα0] at hpart
    have h' : T.a ≤ T.participation := by simpa using hpart
    exact lt_of_lt_of_le ha h'

/-! ### Corollary 662. Exact substitution at the cost minimum -/

/-- Corollary 662. Exact substitution at the cost minimum. -/
theorem exact_substitution_at_minimum {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : PortPrice X C I K W) (hT : T.Independent)
    (P : CostProblem.{z}) (θ : P.Config) (hθ : P.AttainsMinimum θ) (hcost : P.cost θ = T.cost)
    (hcomp : ∀ η : ℝ, 0 < η → ∃ φ, P.Competitor θ φ ∧ P.cost φ ≤ T.a + η) :
    T.cost = T.a ∧ T.B = 0 ∧
      ∀ x y, T.Compatible x y → T.G (T.records y) (T.residuals x) = T.Y y := by
  have hB0 := price_B_nonneg T
  have hα := alpha_lt_one T.H
  have h3 := price_cost_ge T hT
  have hle : T.cost ≤ T.a := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨φ, hφ, hφc⟩ := hcomp ((T.cost - T.a) / 2) (by linarith)
    exact hθ.2 φ hφ (by rw [hcost]; linarith)
  have hca : T.cost = T.a :=
    le_antisymm hle (by nlinarith [mul_nonneg (sub_nonneg.2 hα.2.le) hB0])
  have hB : T.B = 0 := by
    refine le_antisymm ?_ hB0
    by_contra hpos
    push_neg at hpos
    have := mul_pos (sub_pos.2 hα.2) hpos
    linarith
  refine ⟨hca, hB, ?_⟩
  intro x y hxy
  have h1 := (natural_donor_comparison T).1 x y hxy
  have h2 : T.swapError x y ≤ 0 := by
    have := h1.1.trans h1.2
    rwa [hB, mul_zero] at this
  exact sub_eq_zero.1 (price_ctxNorm_eq_zero T.toPortState _ h2)

end Exchange
end
end LTIntRelease.LTInt.Ch6

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

/-! ### Definition 663. Price of the joint response -/

/- Definition 663: `JointPrice` in `Section08/Definitions.lean`. -/

/-! ### Theorem 664. Joint economic gap -/

/-- Theorem 664. Joint economic gap. -/
theorem joint_economic_gap {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointPrice X C V W) :
    (0 ≤ T.H.α ∧ T.H.α < 1) ∧
    tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ T.H.α * T.B ∧
    T.a + (1 - T.H.α) * T.B ≤ T.cost ∧
    T.B ≤ (T.cost - T.a) / (1 - T.H.α) := by
  have hα := alpha_lt_one T.H
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  have h1 : tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ T.H.α * T.B := by
    have := neutral_projection_bound T.toJointState T.Yneg T.LR T.LR_nonneg T.residual_bound
    rw [JointPrice.B, ← mul_assoc]
    exact this
  have hQ : T.H.Q T.ν T.Y = T.H.Q T.ν T.Yneg + T.H.Q T.ν (T.Y - T.Yneg) := by
    rw [← joint_gap_Q_add, add_sub_cancel]
  have hdiff : tableNorm T.μ T.ν (T.Y - T.Yneg) ≤ T.b :=
    joint_gap_tableNorm_le_row T.toJointState (T.Y - T.Yneg) T.LJ T.LJ_nonneg T.J
      (fun x => T.read_bound x)
  have h2 : T.a ≤ T.H.α * T.B + T.b := by
    have e : T.a = tableNorm T.μ T.ν (T.H.Q T.ν T.Y) := rfl
    rw [e, hQ]
    have h3 := joint_gap_tableNorm_add_le hμ T.ν hν (T.H.Q T.ν T.Yneg)
      (T.H.Q T.ν (T.Y - T.Yneg))
    have h4 := Q_norm_le T.toJointState (T.Y - T.Yneg)
    linarith
  have h5 : T.a + (1 - T.H.α) * T.B ≤ T.cost := by
    unfold JointPrice.cost
    linarith
  refine ⟨hα, h1, h5, ?_⟩
  rw [le_div_iff₀ (by linarith [hα.2])]
  linarith

/-! ### Proposition 665. Comparison budget without neutral deletion -/

/-- Proposition 665. Comparison budget without neutral deletion. The record `j(t)` of an
independent row `t` replaces the neutral value; `g` is the analytical mean over `t`. -/
theorem budget_without_neutral_deletion {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)
    (LJ LR : ℝ) (hJ : 0 ≤ LJ) (hR : 0 ≤ LR)
    (hread : ∀ x t, T.ctxNorm (T.G (T.J x) (T.R x) - T.G (T.J t) (T.R x)) ≤
      LJ * ‖T.J x - T.J t‖)
    (hres : ∀ t x x', T.ctxNorm (T.G (T.J t) (T.R x) - T.G (T.J t) (T.R x')) ≤
      LR * ‖T.R x - T.R x'‖) :
    let g : X → C → W := fun x => ∑ t, T.μ t • T.G (T.J t) (T.R x)
    let b := LJ * rowNorm T.μ T.J
    let B := LR * rowNorm T.μ T.R
    (tableNorm T.μ T.ν (T.H.Q T.ν g) ≤ T.H.α * B ∧
      tableNorm T.μ T.ν (T.Y - g) ≤ Real.sqrt 2 * b) ∧
    B ≤ (Real.sqrt 2 * b + B - T.a) / (1 - T.H.α) := by
  intro g b B
  have hα := alpha_lt_one T.H
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  -- the mean of the comparisons
  have hgx : ∀ x, g x = ∑ t, T.μ t • T.G (T.J t) (T.R x) := fun x => rfl
  have hdiff : ∀ x x', g x - g x' =
      ∑ t, T.μ t • (T.G (T.J t) (T.R x) - T.G (T.J t) (T.R x')) := by
    intro x x'
    simp only [hgx, smul_sub, sum_sub_distrib]
  have h1 : tableNorm T.μ T.ν (T.H.Q T.ν g) ≤ T.H.α * B := by
    have := neutral_projection_bound T g LR hR (fun x x' => by
      rw [hdiff]
      refine (budget_ctxNorm_sum_le T _ hμ _).trans ?_
      calc ∑ t, T.μ t * T.ctxNorm (T.G (T.J t) (T.R x) - T.G (T.J t) (T.R x'))
          ≤ ∑ t, T.μ t * (LR * ‖T.R x - T.R x'‖) :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hres t x x') (hμ t)
        _ = LR * ‖T.R x - T.R x'‖ := by rw [← sum_mul, T.μ_sum, one_mul])
    rw [mul_assoc] at this
    exact this
  -- the cost of the reading
  have hYg : ∀ x, (T.Y - g) x = ∑ t, T.μ t • (T.G (T.J x) (T.R x) - T.G (T.J t) (T.R x)) := by
    intro x
    have hs : ∑ t, T.μ t • T.G (T.J x) (T.R x) = T.G (T.J x) (T.R x) := by
      rw [← sum_smul, T.μ_sum, one_smul]
    show T.G (T.J x) (T.R x) - g x = _
    rw [hgx x]
    simp only [smul_sub, sum_sub_distrib, hs]
  have hJ0 : ∑ x, T.μ x • T.J x = 0 := joint_gap_center_proj T.H T.Z
  have hpair := joint_gap_pair_mu T.μ_sum T.J hJ0
  have h2 : tableNorm T.μ T.ν (T.Y - g) ≤ Real.sqrt 2 * b := by
    refine (joint_gap_tableNorm_le_sq T (T.Y - g)
      (fun x => LJ ^ 2 * ∑ t, T.μ t * ‖T.J x - T.J t‖ ^ 2) fun x => ?_).trans ?_
    · rw [hYg x]
      refine (budget_ctxNorm_sq_le T _ hμ T.μ_sum _).trans ?_
      show _ ≤ LJ ^ 2 * ∑ t, T.μ t * ‖T.J x - T.J t‖ ^ 2
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      calc T.μ t * T.ctxNorm (T.G (T.J x) (T.R x) - T.G (T.J t) (T.R x)) ^ 2
          ≤ T.μ t * (LJ * ‖T.J x - T.J t‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hread x t) 2) (hμ t)
        _ = LJ ^ 2 * (T.μ t * ‖T.J x - T.J t‖ ^ 2) := by ring
    · have e : ∑ x, T.μ x * (LJ ^ 2 * ∑ t, T.μ t * ‖T.J x - T.J t‖ ^ 2) =
          LJ ^ 2 * (2 * ∑ x, T.μ x * ‖T.J x‖ ^ 2) := by
        rw [← hpair]
        simp only [mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring
      rw [e, Real.sqrt_mul (sq_nonneg LJ), Real.sqrt_sq hJ,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      show LJ * (Real.sqrt 2 * Real.sqrt (∑ x, T.μ x * ‖T.J x‖ ^ 2)) ≤
        Real.sqrt 2 * (LJ * rowNorm T.μ T.J)
      unfold rowNorm
      exact le_of_eq (by ring)
  -- the comparison of the costs
  have hQ : T.H.Q T.ν T.Y = T.H.Q T.ν g + T.H.Q T.ν (T.Y - g) := by
    rw [← joint_gap_Q_add, add_sub_cancel]
  have h3 : T.a ≤ T.H.α * B + Real.sqrt 2 * b := by
    have e : T.a = tableNorm T.μ T.ν (T.H.Q T.ν T.Y) := rfl
    rw [e, hQ]
    have h4 := joint_gap_tableNorm_add_le hμ T.ν hν (T.H.Q T.ν g) (T.H.Q T.ν (T.Y - g))
    have h5 := Q_norm_le T (T.Y - g)
    linarith
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [le_div_iff₀ (by linarith [hα.2])]
  linarith

/-! ### Proposition 666. Spectral budget of dependent donors -/

section Spectral
variable {X : Type u} [Fintype X] [DecidableEq X]

/-- Proposition 666. Spectral budget of dependent donors. In the pair `(x,y)` the row `x` is the
recipient and `y` is the donor. -/
theorem spectral_budget {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointPrice X C V W)
    (lam : X → X → ℝ) (hlam : ∀ x y, 0 ≤ lam x y) :
    -- 1. the quadratic form of pairs
    ∑ x, ∑ y, lam x y * ‖T.R x - T.R y‖ ^ 2 ≤
      spectralConstant T.H lam * rowNorm T.μ T.R ^ 2 ∧
    -- 2. the actual comparisons
    ((∀ x y, 0 < lam x y → T.ctxNorm (T.G (T.J y) (T.R x) - T.G (T.J y) (T.R y)) ≤
        T.LR * ‖T.R x - T.R y‖) →
      ∑ x, ∑ y, lam x y * T.ctxNorm (T.G (T.J y) (T.R x) - T.G (T.J y) (T.R y)) ^ 2 ≤
          spectralConstant T.H lam * T.B ^ 2 ∧
        spectralConstant T.H lam * T.B ^ 2 ≤
          spectralConstant T.H lam * ((T.cost - T.a) / (1 - T.H.α)) ^ 2) := by
  have h1 : ∑ x, ∑ y, lam x y * ‖T.R x - T.R y‖ ^ 2 ≤
      spectralConstant T.H lam * rowNorm T.μ T.R ^ 2 :=
    spectral_form_le T.μ_pos T.H lam T.R (joint_gap_R_center T.toJointState)
      (proj_R_eq_zero T.toJointState)
  refine ⟨h1, fun hact => ⟨?_, ?_⟩⟩
  · have hB : T.B ^ 2 = T.LR ^ 2 * rowNorm T.μ T.R ^ 2 := by
      unfold JointPrice.B; ring
    calc ∑ x, ∑ y, lam x y * T.ctxNorm (T.G (T.J y) (T.R x) - T.G (T.J y) (T.R y)) ^ 2
        ≤ ∑ x, ∑ y, T.LR ^ 2 * (lam x y * ‖T.R x - T.R y‖ ^ 2) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rcases (hlam x y).eq_or_lt with h | h
          · rw [← h]; simp
          · have := pow_le_pow_left₀ (spectral_ctxNorm_nonneg T.toJointState _) (hact x y h) 2
            rw [mul_pow] at this
            nlinarith [mul_le_mul_of_nonneg_left this h.le]
      _ = T.LR ^ 2 * ∑ x, ∑ y, lam x y * ‖T.R x - T.R y‖ ^ 2 := by
          simp only [mul_sum]
      _ ≤ T.LR ^ 2 * (spectralConstant T.H lam * rowNorm T.μ T.R ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = spectralConstant T.H lam * T.B ^ 2 := by rw [hB]; ring
  · have hgap := (joint_economic_gap T).2.2.2
    have hB0 : 0 ≤ T.B := mul_nonneg T.LR_nonneg (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hgap 2) (norm_nonneg _)

/-! ### Proposition 667. Assembly from several donors -/

/-- Proposition 667. Assembly from several donors. The state is the direct sum of the blocks. -/
theorem assembly_from_donors {Block : Type u} [Fintype Block] {V : Block → Type v}
    [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)] {C : Type u} [Fintype C]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : JointPrice X C (PiLp 2 V) W) (A : Assembly X Block) :
    -- 1. the estimates of Proposition 666 with `κ = max_e κ_⊥(λ^e)`
    (∑ h, A.weight h * ‖A.residual T.toJointState h - T.R (A.donor h)‖ ^ 2 ≤
        A.spectralConstant T.H * rowNorm T.μ T.R ^ 2 ∧
      ((∀ h, T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
            T.Y (A.donor h)) ≤ T.LR * ‖A.residual T.toJointState h - T.R (A.donor h)‖) →
        ∑ h, A.weight h * T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
            T.Y (A.donor h)) ^ 2 ≤ A.spectralConstant T.H * T.B ^ 2 ∧
          A.spectralConstant T.H * T.B ^ 2 ≤
            A.spectralConstant T.H * ((T.cost - T.a) / (1 - T.H.α)) ^ 2)) ∧
    -- 2. an arbitrary admissible assembly `J^h` of the record
    ∀ Jh : A.Idx → PiLp 2 V,
      (∀ h, T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
          T.Y (A.donor h)) ≤ T.LR * ‖A.residual T.toJointState h - T.R (A.donor h)‖) →
      Real.sqrt (∑ h, A.weight h * T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) -
          T.Y (A.donor h)) ^ 2) ≤
        Real.sqrt (∑ h, A.weight h * T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) -
          T.G (T.J (A.donor h)) (A.residual T.toJointState h)) ^ 2) +
        Real.sqrt (A.spectralConstant T.H) * T.B := by
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hκ0 : 0 ≤ A.spectralConstant T.H := Real.iSup_nonneg fun e => norm_nonneg _
  have hκ : ∀ e, spectralConstant T.H (A.pairMeasure e) ≤ A.spectralConstant T.H := fun e =>
    le_ciSup (f := fun e => spectralConstant T.H (A.pairMeasure e))
      (Set.finite_range _).bddAbove e
  have hB0 : 0 ≤ T.B := mul_nonneg T.LR_nonneg (Real.sqrt_nonneg _)
  have hB2 : T.B ^ 2 = T.LR ^ 2 * rowNorm T.μ T.R ^ 2 := by
    unfold JointPrice.B; ring
  -- the quadratic form of the assemblies
  have h1a : ∑ h, A.weight h * ‖A.residual T.toJointState h - T.R (A.donor h)‖ ^ 2 ≤
      A.spectralConstant T.H * rowNorm T.μ T.R ^ 2 := by
    rw [assembly_quadratic_sum T.toJointState A, assembly_rowNorm_sq hμ, mul_sum]
    refine sum_le_sum fun e _ => ?_
    refine (spectral_form_le T.μ_pos T.H (A.pairMeasure e) (fun x => T.R x e)
      (assembly_R_center T.toJointState e) (assembly_R_proj T.toJointState e)).trans ?_
    exact mul_le_mul_of_nonneg_right (hκ e) (sq_nonneg _)
  -- the actual comparisons
  have h1b : (∀ h, T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
            T.Y (A.donor h)) ≤ T.LR * ‖A.residual T.toJointState h - T.R (A.donor h)‖) →
        ∑ h, A.weight h * T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
            T.Y (A.donor h)) ^ 2 ≤ A.spectralConstant T.H * T.B ^ 2 := by
    intro hact
    calc ∑ h, A.weight h * T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
            T.Y (A.donor h)) ^ 2
        ≤ ∑ h, T.LR ^ 2 *
            (A.weight h * ‖A.residual T.toJointState h - T.R (A.donor h)‖ ^ 2) := by
          refine sum_le_sum fun h _ => ?_
          have := pow_le_pow_left₀ (spectral_ctxNorm_nonneg T.toJointState _) (hact h) 2
          rw [mul_pow] at this
          nlinarith [mul_le_mul_of_nonneg_left this (A.weight_nonneg h)]
      _ = T.LR ^ 2 * ∑ h, A.weight h * ‖A.residual T.toJointState h - T.R (A.donor h)‖ ^ 2 := by
          rw [mul_sum]
      _ ≤ T.LR ^ 2 * (A.spectralConstant T.H * rowNorm T.μ T.R ^ 2) :=
          mul_le_mul_of_nonneg_left h1a (sq_nonneg _)
      _ = A.spectralConstant T.H * T.B ^ 2 := by rw [hB2]; ring
  have h1c : A.spectralConstant T.H * T.B ^ 2 ≤
      A.spectralConstant T.H * ((T.cost - T.a) / (1 - T.H.α)) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB0 (joint_economic_gap T).2.2.2 2) hκ0
  refine ⟨⟨h1a, fun hact => ⟨h1b hact, h1c⟩⟩, ?_⟩
  -- an arbitrary assembly of the record
  intro Jh hact
  have hmin := assembly_minkowski A.weight A.weight_nonneg
    (fun h => T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) -
      T.G (T.J (A.donor h)) (A.residual T.toJointState h)))
    (fun h => T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
      T.Y (A.donor h)))
    (fun h => T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) - T.Y (A.donor h)))
    (fun h => spectral_ctxNorm_nonneg T.toJointState _)
    (fun h => by
      have := joint_gap_ctxNorm_add_le T.toJointState
        (T.G (Jh h) (A.residual T.toJointState h) -
          T.G (T.J (A.donor h)) (A.residual T.toJointState h))
        (T.G (T.J (A.donor h)) (A.residual T.toJointState h) - T.Y (A.donor h))
      rwa [sub_add_sub_cancel] at this)
  have hsq : Real.sqrt (∑ h, A.weight h *
      T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
        T.Y (A.donor h)) ^ 2) ≤ Real.sqrt (A.spectralConstant T.H) * T.B := by
    refine (Real.sqrt_le_sqrt (h1b hact)).trans ?_
    rw [Real.sqrt_mul hκ0, Real.sqrt_sq hB0]
  beta_reduce at hmin
  linarith

end Spectral
end
end LTIntRelease.LTInt.Ch6
