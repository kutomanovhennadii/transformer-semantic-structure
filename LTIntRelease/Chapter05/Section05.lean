/- Chapter 5, Section 5.5 of the paper: "When a preserved difference affects the response".
Theorem 488 (`forced_use`), Theorem 489 (`directional_estimate`), Lemma 490 (`content_error`),
Corollary 491 (`two_operations`), Theorem 495 (`sign_after_removal`), Theorem 498
(`insensitivity_price`), Theorem 499 (`natural_joint_contrast`), Proposition 501 (`logit_contrast`).
Lemma 493 (Parseval identities for Hilbert--Schmidt operators) is a standard fact and is not stated here;
its finite sum is used inside the proofs (`Qop_norm_sq`, `Qop_inner` in `Section05/Lemmas.lean`).
Definitions: 482, 484--487, 492, 494, 497 in `Section05/Definitions.lean`. -/
import LTIntRelease.Chapter05.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section
universe u

/-! ### Definition 482. Interaction projector -/

/- Definition 482: `projU` (`P_U`), `centerC` (`P_C^0`), `Qop` (`Q_U`) in `Section05/Definitions.lean`. -/

/-! ### Definition 484. Observation table of the reader -/

/- Definition 484: `JointReader` (the data), `JointReader.Gc`, `JointReader.Y`, `JointReader.Fs` in
`Section05/Definitions.lean`. -/

/-! ### Definition 485. Directional effect -/

/- Definition 485: `JointReader.Zminus`, `Yminus`, `Cu`, `a`, `astar`, `e`, `jU` in
`Section05/Definitions.lean`. -/

/-! ### Definition 486. Message domain and derivative bounds -/

/- Definition 486: `JointReader.zi0`, `z0`, `S`, `Rport`, `Rvec` and the structure `MessageDomains` in
`Section05/Definitions.lean`. -/

/-! ### Definition 487. Remainder estimates -/

/- Definition 487: `JointReader.Tik`, `BU`, `B0` in `Section05/Definitions.lean`. -/

section Reader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Theorem 488. Forced use of a difference -/

/-- Theorem 488. Forced use of a difference. The remainder after the removal is bounded by `B_U ≤ B_0`;
a margin `e + B_U < a_{*U}` forces `j_U > 0` and `P_U Z ≠ 0`; a Lipschitz reader gives a lower bound
for `‖P_U Z‖`. The Lipschitz condition is required on the product of the message domains only. -/
theorem forced_use (R : JointReader X C ι Zi Bs E) (Dm : MessageDomains R)
    (U : Submodule ℝ (WL2 R.μ ℝ)) (hUH : U ≤ R.H) (hU0 : U ≠ ⊥) :
    -- 1. the remainder after the removal and the joint part of the response
    (‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ R.BU Dm U ∧ R.BU Dm U ≤ R.B0 Dm ∧
      R.astar U - R.e ≤ R.a U) ∧
    -- 2. the margin forces the use of the difference
    (R.e + R.BU Dm U < R.astar U →
      (R.astar U - R.e - R.BU Dm U ≤ R.jU U ∧ 0 < R.astar U - R.e - R.BU Dm U ∧ 0 < R.a U) ∧
        projU R.μ U R.Zt ≠ 0) ∧
    -- 3. a lower bound for the removed component
    (∀ L : ℝ, 0 < L →
      (∀ (c : C) (z z' : PiLp 2 Zi), (∀ i, z i ∈ Dm.D i) → (∀ i, z' i ∈ Dm.D i) →
        ‖R.Gc c z - R.Gc c z'‖ ≤ L * ‖z - z'‖) →
      (R.astar U - R.e - R.BU Dm U) / L ≤ ‖projU R.μ U R.Zt‖) := by
  have hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0 := fun f hf => R.H_centered f (hUH hf)
  have hβ := R.remainder_le Dm U hU
  exact ⟨⟨hβ, R.BU_le_B0 Dm U, R.target_lower U⟩, R.forced_of_bound U _ hβ,
    fun L hL hLip => R.component_of_bound Dm U hU _ hβ L hL hLip⟩

/-! ### Theorem 489. Directional estimate -/

/-- Theorem 489. Directional estimate. `G_c` is twice continuously differentiable on an open set `Ω`
that contains the segments from `z_0` to `z_0 + R_U(x)` (`hC2`, `hseg`), and `M_{ik}(c)` bound the blocks
of the Hessian along these segments (`hHess`: `‖D²G_c(z)[ι_i u, ι_k v]‖ ≤ M_{ik}(c) ‖u‖ ‖v‖`, with
`ι_i` the embedding of the port `i`). Then `‖Q_U Y_U^-‖ ≤ B_dir(U) ≤ B_U ≤ B_0`, and the conclusions of
Theorem 488 hold with `B_dir(U)` in place of `B_U`. -/
theorem directional_estimate [DecidableEq ι] (R : JointReader X C ι Zi Bs E) (Dm : MessageDomains R)
    (U : Submodule ℝ (WL2 R.μ ℝ)) (hUH : U ≤ R.H) (hU0 : U ≠ ⊥)
    (Ω : Set (PiLp 2 Zi)) (hΩ : IsOpen Ω) (hC2 : ∀ c, ContDiffOn ℝ 2 (R.Gc c) Ω)
    (hseg : ∀ (x : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → R.z0 + t • R.Rvec U x ∈ Ω)
    (hHess : ∀ (c : C) (x : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (i k : ι) (u : Zi i) (v : Zi k),
      ‖fderiv ℝ (fderiv ℝ (R.Gc c)) (R.z0 + t • R.Rvec U x) (portEmb i u) (portEmb k v)‖ ≤
        Dm.M i k c * (‖u‖ * ‖v‖)) :
    -- 1. the directional estimate is no worse than the earlier ones
    (‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ R.Bdir U ∧ R.Bdir U ≤ R.BU Dm U ∧ R.BU Dm U ≤ R.B0 Dm) ∧
    -- 2. in Theorem 488 one can use `B_dir(U)` in place of `B_U`
    ((‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ R.Bdir U ∧ R.Bdir U ≤ R.B0 Dm ∧
        R.astar U - R.e ≤ R.a U) ∧
      (R.e + R.Bdir U < R.astar U →
        (R.astar U - R.e - R.Bdir U ≤ R.jU U ∧ 0 < R.astar U - R.e - R.Bdir U ∧ 0 < R.a U) ∧
          projU R.μ U R.Zt ≠ 0) ∧
      (∀ L : ℝ, 0 < L →
        (∀ (c : C) (z z' : PiLp 2 Zi), (∀ i, z i ∈ Dm.D i) → (∀ i, z' i ∈ Dm.D i) →
          ‖R.Gc c z - R.Gc c z'‖ ≤ L * ‖z - z'‖) →
        (R.astar U - R.e - R.Bdir U) / L ≤ ‖projU R.μ U R.Zt‖)) := by
  have hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0 := fun f hf => R.H_centered f (hUH hf)
  have hβ := R.remainder_le_dir U Ω hΩ hC2 hseg hU
  have h1 := R.Bdir_le_BU U Ω hΩ hC2 hseg Dm hHess
  have h2 := R.BU_le_B0 Dm U
  exact ⟨⟨hβ, h1, h2⟩, ⟨hβ, h1.trans h2, R.target_lower U⟩, R.forced_of_bound U _ hβ,
    fun L hL hLip => R.component_of_bound Dm U hU _ hβ L hL hLip⟩

end Reader

/-! ### Lemma 490. From prediction error to content error -/

section Content
variable {X C : Type*} [Fintype X] [Fintype C] {O : Type*} [Fintype O]

/-- Lemma 490. From prediction error to content error. The observation table is the probability vector
`q`, the target is the true vector `p`, `Δ` is the mean excess of the logarithmic risk over `μ ⊗ ν`.
The tables `Y`, `F` are those of Definition 484 (`JointReader.Y`, `JointReader.Fs`), here for arbitrary
tables with these values. -/
theorem content_error (μ : FinWeight X) (ν : FinWeight C) (p q : X × C → O → ℝ)
    (hp0 : ∀ z y, 0 ≤ p z y) (hp1 : ∀ z, ∑ y, p z y = 1)
    (hq0 : ∀ z y, 0 < q z y) (hq1 : ∀ z, ∑ y, q z y = 1)
    (Y F : WL2 (μ.prod ν) (EuclideanSpace ℝ O))
    (hY : ∀ z, Y z = (WithLp.equiv 2 (O → ℝ)).symm (q z))
    (hF : ∀ z, F z = (WithLp.equiv 2 (O → ℝ)).symm (p z))
    (Δ : ℝ) (hΔ : Δ = ∑ x, ∑ c, μ.mass x * ν.mass c * relEntropy (p (x, c)) (q (x, c))) :
    -- 1. `e² = E ‖p - q‖² ≤ Δ`
    (‖Y - F‖ ^ 2 = ∑ x, ∑ c, μ.mass x * ν.mass c * sqDist (p (x, c)) (q (x, c)) ∧ ‖Y - F‖ ^ 2 ≤ Δ) ∧
    -- 2. an estimate by a broader law with the risk `R ≥ ω Δ`
    (∀ Rr ω : ℝ, 0 < ω → ω * Δ ≤ Rr → ‖Y - F‖ ≤ Real.sqrt (Rr / ω)) ∧
    -- 3. the coordinatewise bound
    (∀ ρ0 : ℝ, 0 < ρ0 → (∀ x c, ρ0 ≤ μ.mass x * ν.mass c) → ∀ (x : X) (c : C) (i : O),
      |q (x, c) i - p (x, c) i| ≤ Real.sqrt (relEntropy (p (x, c)) (q (x, c)) / 2) ∧
        Real.sqrt (relEntropy (p (x, c)) (q (x, c)) / 2) ≤ Real.sqrt (Δ / (2 * ρ0))) ∧
    -- 4. logarithms of the chosen probabilities
    (∀ (I : Finset O) (p0 ρ0 : ℝ), 0 < ρ0 → (∀ x c, ρ0 ≤ μ.mass x * ν.mass c) →
      (∀ (x : X) (c : C) (i : O), i ∈ I → p0 ≤ p (x, c) i) →
      0 < p0 - Real.sqrt (Δ / (2 * ρ0)) →
      (∀ (x : X) (c : C) (i : O), i ∈ I →
        p0 - Real.sqrt (Δ / (2 * ρ0)) ≤ p (x, c) i ∧ p (x, c) i ≤ 1 ∧
          p0 - Real.sqrt (Δ / (2 * ρ0)) ≤ q (x, c) i ∧ q (x, c) i ≤ 1) ∧
      ∀ (E' : Type u) [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
        (N : EuclideanSpace ℝ I →L[ℝ] E') (Y' F' : WL2 (μ.prod ν) E'),
        (∀ z, Y' z = N ((WithLp.equiv 2 (I → ℝ)).symm fun i => Real.log (q z i.1))) →
        (∀ z, F' z = N ((WithLp.equiv 2 (I → ℝ)).symm fun i => Real.log (p z i.1))) →
          ‖Y' - F'‖ ≤ ‖N‖ * Real.sqrt Δ / (p0 - Real.sqrt (Δ / (2 * ρ0)))) ∧
    -- 5. the nearest profile belongs to the class
    (∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] (K : Type u)
        (φ : K → WL2 ν E₀) (s : X → K) (dS : ℝ) (Y₀ F₀ : WL2 (μ.prod ν) E₀),
      0 < dS → (∀ k k', k ≠ k' → dS ≤ ‖φ k - φ k'‖) →
      (∀ x c, F₀ (x, c) = φ (s x) c) → ‖Y₀ - F₀‖ < Real.sqrt μ.minMass * dS / 2 →
      ∀ (x : X) (k : K), k ≠ s x →
        ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x)‖ < ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ k‖) := by
  have hrow : ∀ x c, ‖(Y - F) (x, c)‖ ^ 2 = sqDist (p (x, c)) (q (x, c)) := by
    intro x c
    have h : (Y - F) (x, c) = (WithLp.equiv 2 (O → ℝ)).symm (q (x, c)) -
        (WithLp.equiv 2 (O → ℝ)).symm (p (x, c)) := by
      show Y (x, c) - F (x, c) = _
      rw [hY, hF]
    rw [h, norm_sq_euclid_sub]
    unfold sqDist
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have hKL0 : ∀ x c, 0 ≤ relEntropy (p (x, c)) (q (x, c)) := fun x c =>
    finiteKL_nonneg' _ _ (hp0 _) (fun y => (hq0 _ y).le)
  have hsq : ∀ x c, sqDist (p (x, c)) (q (x, c)) ≤ relEntropy (p (x, c)) (q (x, c)) := fun x c =>
    sq_norm_sub_le_KL _ _ (hp0 _) (fun y => (hq0 _ y).le) (fun y _ => hq0 _ y) (hp1 _) (hq1 _)
  have hE : ‖Y - F‖ ^ 2 = ∑ x, ∑ c, μ.mass x * ν.mass c * sqDist (p (x, c)) (q (x, c)) := by
    rw [norm_sq_tab μ ν (Y - F)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hrow x c]
    ring
  have hLE : ‖Y - F‖ ^ 2 ≤ Δ := by
    rw [hE, hΔ]
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun c _ => ?_))
    exact mul_le_mul_of_nonneg_left (hsq x c) (mul_nonneg (μ.pos x).le (ν.pos c).le)
  have hΔ0 : 0 ≤ Δ := (sq_nonneg _).trans hLE
  have hterm : ∀ x c, μ.mass x * ν.mass c * relEntropy (p (x, c)) (q (x, c)) ≤ Δ := by
    intro x c
    rw [hΔ]
    refine (Finset.single_le_sum (f := fun c => μ.mass x * ν.mass c * relEntropy (p (x, c)) (q (x, c)))
      (fun c _ => mul_nonneg (mul_nonneg (μ.pos x).le (ν.pos c).le) (hKL0 x c))
      (Finset.mem_univ c)).trans ?_
    exact Finset.single_le_sum
      (f := fun x => ∑ c, μ.mass x * ν.mass c * relEntropy (p (x, c)) (q (x, c)))
      (fun x _ => Finset.sum_nonneg (fun c _ =>
        mul_nonneg (mul_nonneg (μ.pos x).le (ν.pos c).le) (hKL0 x c))) (Finset.mem_univ x)
  have h3 : ∀ ρ0 : ℝ, 0 < ρ0 → (∀ x c, ρ0 ≤ μ.mass x * ν.mass c) → ∀ (x : X) (c : C) (i : O),
      |q (x, c) i - p (x, c) i| ≤ Real.sqrt (relEntropy (p (x, c)) (q (x, c)) / 2) ∧
        Real.sqrt (relEntropy (p (x, c)) (q (x, c)) / 2) ≤ Real.sqrt (Δ / (2 * ρ0)) := by
    intro ρ0 hρ0 hρ x c i
    constructor
    · have hpin := P04.finite_pinsker (p (x, c)) (q (x, c)) (hp0 _) (hq0 _) (hp1 _) (hq1 _)
      have hev := P04.event_diff_le_tv (p (x, c)) (q (x, c)) {i} ((hp1 _).trans (hq1 _).symm)
      rw [Finset.sum_singleton] at hev
      rw [abs_sub_comm]
      have hTV := P04.totalVariation_nonneg (p (x, c)) (q (x, c))
      refine hev.trans (Real.le_sqrt_of_sq_le ?_)
      linarith
    · refine Real.sqrt_le_sqrt ?_
      have h1 := hterm x c
      have h2 : ρ0 * relEntropy (p (x, c)) (q (x, c)) ≤ Δ :=
        (mul_le_mul_of_nonneg_right (hρ x c) (hKL0 x c)).trans h1
      rw [div_le_div_iff (by norm_num) (by positivity)]
      nlinarith
  refine ⟨⟨hE, hLE⟩, ?_, h3, ?_, ?_⟩
  · intro Rr ω hω hR
    have h : Δ ≤ Rr / ω := by rw [le_div_iff₀ hω]; linarith
    calc ‖Y - F‖ = Real.sqrt (‖Y - F‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (Rr / ω) := Real.sqrt_le_sqrt (hLE.trans h)
  · intro I p0 ρ0 hρ0 hρ hp0I ha
    set ε := Real.sqrt (Δ / (2 * ρ0)) with hε
    have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
    have hcoord : ∀ x c i, |q (x, c) i - p (x, c) i| ≤ ε := fun x c i =>
      ((h3 ρ0 hρ0 hρ x c i).1).trans (h3 ρ0 hρ0 hρ x c i).2
    have hbound : ∀ (x : X) (c : C) (i : O), i ∈ I →
        p0 - ε ≤ p (x, c) i ∧ p (x, c) i ≤ 1 ∧ p0 - ε ≤ q (x, c) i ∧ q (x, c) i ≤ 1 := by
      intro x c i hi
      have h1 := hp0I x c i hi
      have h2 := abs_le.1 (hcoord x c i)
      refine ⟨by linarith, ?_, by linarith, ?_⟩
      · calc p (x, c) i ≤ ∑ y, p (x, c) y :=
            Finset.single_le_sum (fun y _ => hp0 _ y) (Finset.mem_univ i)
          _ = 1 := hp1 _
      · calc q (x, c) i ≤ ∑ y, q (x, c) y :=
            Finset.single_le_sum (fun y _ => (hq0 _ y).le) (Finset.mem_univ i)
          _ = 1 := hq1 _
    refine ⟨hbound, ?_⟩
    intro E' _ _ N Y' F' hY' hF'
    have hrow' : ∀ x c, ‖(Y' - F') (x, c)‖ ^ 2 ≤ ‖N‖ ^ 2 * (relEntropy (p (x, c)) (q (x, c)) /
        (p0 - ε) ^ 2) := by
      intro x c
      have h : (Y' - F') (x, c) = N ((WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
          Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1))) := by
        show Y' (x, c) - F' (x, c) = _
        rw [hY', hF', ← map_sub]
        rfl
      have hu : ‖(WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
          Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1))‖ ^ 2 ≤
          relEntropy (p (x, c)) (q (x, c)) / (p0 - ε) ^ 2 := by
        have hnorm : ‖(WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
            Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1))‖ ^ 2 =
            ∑ i : I, (Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1)) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm]
        have hpt : ∀ i : I, (Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1)) ^ 2 ≤
            (q (x, c) i.1 - p (x, c) i.1) ^ 2 / (p0 - ε) ^ 2 := by
          intro i
          have hb := hbound x c i.1 i.2
          have h1 := abs_log_sub_log_le ha hb.2.2.1 hb.1
          have h2 : |Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1)| ^ 2 ≤
              (|q (x, c) i.1 - p (x, c) i.1| / (p0 - ε)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, div_pow, sq_abs] at h2
          exact h2
        calc ∑ i : I, (Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1)) ^ 2
            ≤ ∑ i : I, (q (x, c) i.1 - p (x, c) i.1) ^ 2 / (p0 - ε) ^ 2 :=
              Finset.sum_le_sum (fun i _ => hpt i)
          _ = (∑ i : I, (q (x, c) i.1 - p (x, c) i.1) ^ 2) / (p0 - ε) ^ 2 := by
              rw [Finset.sum_div]
          _ ≤ (∑ i, (q (x, c) i - p (x, c) i) ^ 2) / (p0 - ε) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              rw [Finset.sum_coe_sort I (fun i => (q (x, c) i - p (x, c) i) ^ 2)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
                (fun i _ _ => sq_nonneg _)
          _ = sqDist (p (x, c)) (q (x, c)) / (p0 - ε) ^ 2 := by
              unfold sqDist
              congr 1
              exact Finset.sum_congr rfl (fun y _ => by ring)
          _ ≤ relEntropy (p (x, c)) (q (x, c)) / (p0 - ε) ^ 2 :=
              div_le_div_of_nonneg_right (hsq x c) (sq_nonneg _)
      rw [h]
      have hN := N.le_opNorm ((WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
          Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1)))
      calc ‖N ((WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
            Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1)))‖ ^ 2
          ≤ (‖N‖ * ‖(WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
            Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hN 2
        _ = ‖N‖ ^ 2 * ‖(WithLp.equiv 2 (I → ℝ)).symm (fun i : I =>
            Real.log (q (x, c) i.1) - Real.log (p (x, c) i.1))‖ ^ 2 := by ring
        _ ≤ ‖N‖ ^ 2 * (relEntropy (p (x, c)) (q (x, c)) / (p0 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    have hsum : ‖Y' - F'‖ ^ 2 ≤ ‖N‖ ^ 2 * (Δ / (p0 - ε) ^ 2) := by
      rw [norm_sq_tab μ ν (Y' - F')]
      have hD : Δ / (p0 - ε) ^ 2 = ∑ x, ∑ c, μ.mass x * ν.mass c *
          (relEntropy (p (x, c)) (q (x, c)) / (p0 - ε) ^ 2) := by
        rw [hΔ, Finset.sum_div]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        ring
      rw [hD, Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun c _ => ?_)
      calc μ.mass x * (ν.mass c * ‖(Y' - F') (x, c)‖ ^ 2)
          ≤ μ.mass x * (ν.mass c * (‖N‖ ^ 2 * (relEntropy (p (x, c)) (q (x, c)) /
              (p0 - ε) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow' x c) (ν.pos c).le)
              (μ.pos x).le
        _ = ‖N‖ ^ 2 * (μ.mass x * ν.mass c * (relEntropy (p (x, c)) (q (x, c)) /
              (p0 - ε) ^ 2)) := by ring
    refine le_of_sq_le_sq_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      ha.le) ?_
    calc ‖Y' - F'‖ ^ 2 ≤ ‖N‖ ^ 2 * (Δ / (p0 - ε) ^ 2) := hsum
      _ = (‖N‖ * Real.sqrt Δ / (p0 - ε)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hΔ0]
          ring
  · intro E₀ _ _ K φ s dS Y₀ F₀ hdS hsep hF₀ hY₀ x k hk
    have hrowsq : ∀ x, μ.mass x * ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x)‖ ^ 2 ≤
        ‖Y₀ - F₀‖ ^ 2 := by
      intro x
      have h1 : ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x)‖ ^ 2 =
          ∑ c, ν.mass c * ‖(Y₀ - F₀) (x, c)‖ ^ 2 := by
        rw [WL2.norm_sq_eq]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        show ν.mass c * ‖Y₀ (x, c) - φ (s x) c‖ ^ 2 = ν.mass c * ‖Y₀ (x, c) - F₀ (x, c)‖ ^ 2
        rw [hF₀]
      rw [h1, norm_sq_tab μ ν (Y₀ - F₀)]
      exact Finset.single_le_sum
        (f := fun x => μ.mass x * ∑ c, ν.mass c * ‖(Y₀ - F₀) (x, c)‖ ^ 2)
        (fun x _ => mul_nonneg (μ.pos x).le (Finset.sum_nonneg fun c _ =>
          mul_nonneg (ν.pos c).le (sq_nonneg _))) (Finset.mem_univ x)
    have h0 := μ.minMass_pos
    have hlt : ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x)‖ < dS / 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
      have h1 : μ.minMass * ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x)‖ ^ 2 ≤ ‖Y₀ - F₀‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (μ.minMass_le x) (sq_nonneg _)).trans (hrowsq x)
      have h2 : ‖Y₀ - F₀‖ ^ 2 < (Real.sqrt μ.minMass * dS / 2) ^ 2 :=
        pow_lt_pow_left₀ hY₀ (norm_nonneg _) (by norm_num)
      rw [div_pow, mul_pow, Real.sq_sqrt h0.le] at h2
      rw [div_pow]
      nlinarith
    have htri : ‖φ (s x) - φ k‖ ≤ ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ k‖ +
        ‖WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x)‖ := by
      calc ‖φ (s x) - φ k‖ = ‖(WL2.mk ν (fun c => Y₀ (x, c)) - φ k) -
            (WL2.mk ν (fun c => Y₀ (x, c)) - φ (s x))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have := hsep (s x) k (Ne.symm hk)
    linarith

end Content

/-! ### Corollary 491. Two successive operations -/

section TwoOps
variable {X₁ X₂ C ι : Type*} [Fintype X₁] [Fintype X₂] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Corollary 491. Two successive operations. The input is a pair of roles `x = (x.1, x.2)`; the original
messages `Z0` each depend on one role and are orthogonal to `H`; the condition of Theorem 488 holds for
`U = H`. -/
theorem two_operations (R : JointReader (X₁ × X₂) C ι Zi Bs E) (Dm : MessageDomains R)
    (Z0 : X₁ × X₂ → PiLp 2 Zi)
    (hrole : ∀ i, (∃ g : X₁ → Zi i, ∀ x, Z0 x i = g x.1) ∨ (∃ g : X₂ → Zi i, ∀ x, Z0 x i = g x.2))
    (horth : ∀ f ∈ R.H, ∑ x, (R.μ.mass x * f x) • Z0 x = 0)
    (hH0 : R.H ≠ ⊥) (hgap : R.e + R.BU Dm R.H < R.astar R.H) :
    -- 1. a nonzero projection onto `H` has arisen
    (projU R.μ R.H (WL2.mk R.μ Z0) = 0 ∧ projU R.μ R.H R.Zt ≠ 0) ∧
    -- 2. neither `Z(x)` nor `B(c)` separately has the joint component `Q_H`, while `Y` has it
    (Qop R.μ R.ν R.H (WL2.mk (R.μ.prod R.ν) fun p => R.Z p.1) = 0 ∧
      Qop R.μ R.ν R.H (WL2.mk (R.μ.prod R.ν) fun p => R.B p.2) = 0 ∧ 0 < R.a R.H) ∧
    -- 3. the removal of the previously arisen difference has a positive effect
    0 < R.jU R.H := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ :=
    R.forced_of_bound R.H _ (R.remainder_le Dm R.H R.H_centered) hgap
  refine ⟨⟨WL2.ext fun x => ?_, h4⟩, ⟨?_, ?_, h3⟩, h2.trans_le h1⟩
  · rw [projU_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show coefU R.μ R.H k (WL2.mk R.μ Z0) = 0 from horth _ (bU_mem R.μ R.H k), smul_zero]
  · exact Qop_const_c R.μ R.ν R.H _ (fun x => R.Z x) fun _ _ => rfl
  · exact Qop_const_x R.μ R.ν R.H R.H_centered _ (fun c => R.B c) fun _ _ => rfl

end TwoOps

/-! ### Theorem 495. Sign after a joint removal -/

section Sign
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Theorem 495. Sign after a joint removal. `λ_max`, `λ_min` are the extreme eigenvalues; `M > 0` is
`⟨f, M f⟩ > 0` for `f ≠ 0`; item 6 holds for every choice of the message domains of Definition 486. -/
theorem sign_after_removal (R : JointReader X C ι Zi Bs E) :
    -- 1. the effect in a direction and the effect of the whole removal
    ((∀ f : R.H, ‖f‖ = 1 → R.opA f ≠ 0 → R.jHf f = ⟪f, R.opM f⟫_ℝ / ‖R.opA f‖) ∧
      (R.opA ≠ 0 → R.jU R.H = LinearMap.trace ℝ R.H R.opM / hsNorm R.opA)) ∧
    -- 2. a positive effect in at least one direction
    ((∃ f : R.H, ‖f‖ = 1 ∧ R.opA f ≠ 0 ∧ 0 < R.jHf f) ↔ 0 < lamMax R.opM) ∧
    -- 3. the effect is defined and positive in all nonzero directions
    ((∀ f : R.H, ‖f‖ = 1 → R.opA f ≠ 0 ∧ 0 < R.jHf f) ↔ ∀ f : R.H, f ≠ 0 → 0 < ⟪f, R.opM f⟫_ℝ) ∧
    -- 4. positivity only where the effect is defined
    ((∀ f : R.H, ‖f‖ = 1 → R.opA f ≠ 0 → 0 < R.jHf f) ↔
      ((∀ f : R.H, 0 ≤ ⟪f, R.opM f⟫_ℝ) ∧ LinearMap.ker R.opM = LinearMap.ker R.opA)) ∧
    -- 5. perturbation of the extreme eigenvalues
    (|lamMax R.opM - lamMax R.opMstar| ≤ linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD ∧
      |lamMin R.opM - lamMin R.opMstar| ≤ linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD) ∧
    -- 6. under the conditions of Theorem 488 and `e + B_0 < s_*`
    (∀ Dm : MessageDomains R, R.e + R.B0 Dm < R.sstar →
      Function.Injective R.Jop ∧ (∀ f : R.H, f ≠ 0 → 0 < ⟪f, R.opM f⟫_ℝ) ∧
        ∀ U : Submodule ℝ (WL2 R.μ ℝ), U ≤ R.H → U ≠ ⊥ →
          Real.sqrt (Module.finrank ℝ U) * R.sstar - R.e - R.B0 Dm ≤ R.jU U ∧
            0 < Real.sqrt (Module.finrank ℝ U) * R.sstar - R.e - R.B0 Dm) := by
  refine ⟨⟨fun f _ _ => R.jHf_eq f, fun _ => R.jU_H_eq⟩, R.exists_pos_dir_iff, R.all_pos_dir_iff,
    R.pos_where_defined_iff, R.weyl, fun Dm hgap => ⟨R.Jop_injective Dm hgap, R.opM_pos Dm hgap,
      fun U hUH hU0 => ?_⟩⟩
  obtain ⟨h1, h2⟩ := R.gap_of_sstar Dm hgap U hUH hU0
  have h3 := (R.forced_of_bound U _ (R.remainder_le Dm U fun f hf => R.H_centered f (hUH hf))
    (by linarith)).1.1
  exact ⟨h2.trans h3, h1⟩

end Sign

/-! ### Definition 497. Joint group and the remaining arguments of the reader -/

/- Definition 497: `NaturalCatalog` with `q`, `law`, `K`, `KA`, `L` in `Section05/Definitions.lean`. -/

section Group
variable {Row Sv Uv TA TB Out : Type*} [Fintype Row] [Fintype Out]

/-! ### Theorem 498. Price of insensitivity to a joint group -/

/-- Theorem 498. Price of insensitivity to a joint group. For a deterministic reader and the natural
catalog the independence `Y ⊥ B | S, U` holds because `p_x` depends on the row only through `(S, U)`
(Definition 497), so it is not an assumption here. The case of random actions is covered by the same
statement: a row of the catalog is then extended by the value of the action, and the field `suff` of
`NaturalCatalog` for the extended rows is exactly the independence `Y ⊥ B | S, U` that the paper
requires for random actions. -/
theorem insensitivity_price (c : NaturalCatalog Row Sv Uv TA TB Out) :
    -- 1. the remaining relevance is bounded from below
    (c.KA = c.K - c.law.condMutualInfo c.Br c.Yr c.Ur ∧
      max (c.K - c.law.condMutualInfo c.Sr c.Br c.Ur) 0 ≤ c.KA) ∧
    -- 2. insensitivity to `A`: `L = K_A + E D_KL(P(Y | B, U) ‖ q_0(B, U)) ≥ K_A`
    (∀ q0 : TB → Uv → Out → ℝ, (∀ x, 0 < c.w.mass x → ∀ y, c.q x y = q0 (c.B x) (c.U x) y) →
      c.L = c.KA + readingLoss c.law c.Ur c.Yr c.Br q0 ∧ c.KA ≤ c.L) ∧
    -- 3. `L < K_A` excludes insensitivity to `A`
    (c.L < c.KA → ¬ ∃ q0 : TB → Uv → Out → ℝ,
      ∀ x, 0 < c.w.mass x → ∀ y, c.q x y = q0 (c.B x) (c.U x) y) := by
  exact ⟨⟨c.KA_eq_sub, c.KA_lower⟩, c.L_insensitive, fun h => fun ⟨q0, h0⟩ =>
    absurd (c.L_insensitive q0 h0).2 (not_le.2 h)⟩

/-! ### Theorem 499. Natural joint contrast -/

open Classical in
/-- Theorem 499. Natural joint contrast. `d_p = p_x - p_{x'}`, `d_q = q_x - q_{x'}` for two
conditionally independent natural rows at one `Z = (B, U)`. -/
theorem natural_joint_contrast (c : NaturalCatalog Row Sv Uv TA TB Out) :
    -- 1. the differences of the responses and the spread of the true laws
    (c.pairExpect (fun x x' => sqDist (c.p x) (c.p x')) = 2 * c.Vp ∧
      c.pairExpect (fun x x' => ∑ y, ((c.q x y - c.q x' y) - (c.p x y - c.p x' y)) ^ 2) ≤ 4 * c.L ∧
      max (Real.sqrt (2 * c.Vp) - 2 * Real.sqrt c.L) 0 ≤
        Real.sqrt (c.pairExpect (fun x x' => sqDist (c.q x) (c.q x')))) ∧
    -- 2. the bound through `K_A`; `α = w_min p_min` is such a lower bound for a finite catalog
    (∀ α : ℝ, 0 < α → (∀ x y, 0 < c.mZ x y → α ≤ c.mZ x y) →
      α * c.KA ≤ c.Vp ∧
        max (Real.sqrt (2 * α * max (c.K - c.law.condMutualInfo c.Sr c.Br c.Ur) 0) -
            2 * Real.sqrt c.L) 0 ≤
          Real.sqrt (c.pairExpect (fun x x' => sqDist (c.q x) (c.q x')))) ∧
    (∀ wmin pmin : ℝ, 0 < wmin → 0 < pmin → (∀ x, 0 < c.w.mass x → wmin ≤ c.w.mass x) →
      (∀ x y, 0 < c.w.mass x → 0 < c.p x y → pmin ≤ c.p x y) →
        ∀ x y, 0 < c.mZ x y → wmin * pmin ≤ c.mZ x y) ∧
    -- 3. the probability of an opposite-signed contrast
    (∀ τ : ℝ, 0 < τ →
      c.pairExpect (fun x x' =>
        if τ ≤ Real.sqrt (sqDist (c.p x) (c.p x')) ∧
            ∑ y, (c.q x y - c.q x' y) * (c.p x y - c.p x' y) ≤ 0 then 1 else 0) ≤
        4 * c.L / τ ^ 2) := by
  refine ⟨⟨c.pair_dp, c.pair_error, max_le c.pair_dq_lower (Real.sqrt_nonneg _)⟩,
    fun α hα h => ⟨c.Vp_lower α hα h, max_le ?_ (Real.sqrt_nonneg _)⟩,
    fun wmin pmin hw0 hp0 hw hp => c.mZ_lower wmin pmin hw0 hp0 hw hp, c.opposite_contrast⟩
  refine le_trans (sub_le_sub_right (Real.sqrt_le_sqrt ?_) _) c.pair_dq_lower
  have h1 := mul_le_mul_of_nonneg_left c.KA_lower hα.le
  have h2 := c.Vp_lower α hα h
  linarith

/-! ### Proposition 501. Directionality of the natural logit contrast -/

/-- Proposition 501. Directionality of the natural logit contrast. Item 3: the response is the softmax of
finite logits `ℓ`, and the contrast of the logarithms of the responses is replaced by the contrast of
the centered logits. -/
theorem logit_contrast (c : NaturalCatalog Row Sv Uv TA TB Out) :
    -- 1. decomposition of the natural risk
    (c.L = c.KA + ∑ x, c.w.mass x * relEntropy (c.mZ x) (c.q x) -
        ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * Real.log (c.q x y)) ∧
    -- 2. the contrast of the logarithms of the responses is directed along the contrast of the true laws
    (2 * (c.KA - c.L) ≤ c.pairExpect (fun x x' =>
      ∑ y, (c.p x y - c.p x' y) * (Real.log (c.q x y) - Real.log (c.q x' y)))) ∧
    -- 3. the same for the centered logits
    (∀ ℓ : Row → Out → ℝ, (∀ x y, c.q x y = Real.exp (ℓ x y) / ∑ y', Real.exp (ℓ x y')) →
      2 * (c.KA - c.L) ≤ c.pairExpect (fun x x' =>
        ∑ y, (c.p x y - c.p x' y) *
          ((ℓ x y - (∑ y', ℓ x y') / Fintype.card Out) -
            (ℓ x' y - (∑ y', ℓ x' y') / Fintype.card Out)))) := by
  refine ⟨c.L_eq, c.log_contrast, fun ℓ hℓ => ?_⟩
  rw [show (fun x x' => ∑ y, (c.p x y - c.p x' y) *
      ((ℓ x y - (∑ y', ℓ x y') / Fintype.card Out) -
        (ℓ x' y - (∑ y', ℓ x' y') / Fintype.card Out))) = _ from
    funext fun x => funext fun x' => c.centered_logits ℓ hℓ x x']
  exact c.log_contrast

end Group

end
end LTIntRelease.LTInt.Ch5
