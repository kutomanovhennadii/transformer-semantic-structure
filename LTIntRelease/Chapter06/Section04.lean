/- Chapter 6, Section 6.4 of the paper: "Where a New Distinction Arises". The statements in the order of
the paper; the definitions are in `Section04/Definitions.lean`, the auxiliary lemmas in
`Section04/Lemmas`. -/
import LTIntRelease.Chapter06.Section03
import LTIntRelease.Chapter06.Section04.Lemmas.Contrasts
import LTIntRelease.Chapter06.Section04.Lemmas.Rotation
import LTIntRelease.Chapter06.Section04.Lemmas.Upstream
import LTIntRelease.Chapter06.Section04.Lemmas.FirstEvent

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Asymptotics Support
noncomputable section
universe u v

/-- Proposition 605 (First formation).

Items 1 and 2: for each of the spaces of differences `p`, if the initial ports have zero projections and
the projection of some port `o` is nonzero, then in the given topological order there is a first event with
a nonzero projection, and on the natural rows its output is not an affine function of its inputs.
Item 3: for `Q`, if each initial port depends only on the prefix or only on the context, the final reading
`Y` is affine in the ports `O` and `ε = ‖Y - F_*‖ < a_* = ‖Q F_*‖`, then the same conclusion holds. -/
theorem first_formation {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
    {n : ℕ} {V : Fin n → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] (G : EventGraph n V)
    (u : X → C → ∀ k, V k) {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ p : Difference, (∀ k ∈ G.initial, D.project p (G.table u k) = 0) →
      ∀ o, D.project p (G.table u o) ≠ 0 →
        ∃ k, k ∉ G.initial ∧ D.project p (G.table u k) ≠ 0 ∧
          (∀ j < k, D.project p (G.table u j) = 0) ∧
          ¬ G.AffineEvent (fun j (t : X × C) => G.table u j t.1 t.2) k) ∧
    ((∀ k ∈ G.initial, (∀ x c c', u x c k = u x c' k) ∨ ∀ x x' c, u x c k = u x' c k) →
      ∀ (O : Finset (Fin n)) (b : E) (L : ∀ j, V j →ₗ[ℝ] E) (Y : X → C → E) (f : S₀ → C → E),
        (∀ x c, Y x c = b + ∑ j ∈ O, L j (G.table u j x c)) →
        D.tnorm (Y - D.target f) < D.tnorm (D.Q (D.target f)) →
        ∃ k, k ∉ G.initial ∧ D.Q (G.table u k) ≠ 0 ∧ (∀ j < k, D.Q (G.table u j) = 0) ∧
          ¬ G.AffineEvent (fun j (t : X × C) => G.table u j t.1 t.2) k) := by
  refine ⟨fun p h0 o ho => first_event D p G u h0 ho, fun hsep O b L Y f hY hε => ?_⟩
  have h0 : ∀ k ∈ G.initial, D.project .Q (G.table u k) = 0 := by
    intro k hk
    show D.Q (G.table u k) = 0
    have h1 : G.table u k = fun x c => u x c k := by
      funext x c
      exact G.eval_initial (u x c) hk
    obtain ⟨x₀⟩ : Nonempty X := by
      by_contra h
      have h2 := D.μ_sum
      rw [not_nonempty_iff] at h
      rw [univ_eq_empty, sum_empty] at h2
      exact zero_ne_one h2
    obtain ⟨c₀⟩ : Nonempty C := by
      by_contra h
      have h2 := D.ν_sum
      rw [not_nonempty_iff] at h
      rw [univ_eq_empty, sum_empty] at h2
      exact zero_ne_one h2
    rw [h1]
    rcases hsep k hk with h | h
    · have h2 : (fun x c => u x c k) = fun x _ => u x c₀ k := by
        funext x c
        exact h x c c₀
      rw [h2]
      exact D.Q_prefix _
    · have h2 : (fun x c => u x c k) = fun _ c => u x₀ c k := by
        funext x c
        exact h x x₀ c
      rw [h2]
      exact D.Q_context _
  have hQ : D.project .Q Y ≠ 0 := by
    intro h
    have h1 := D.size_ge Y (D.target f)
    have h2 : D.Q Y = 0 := h
    rw [h2, D.tnorm_zero] at h1
    linarith
  obtain ⟨o, -, ho⟩ : ∃ o ∈ O, D.project .Q (G.table u o) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ (D.project_affine .Q O b L (fun j => G.table u j) h hY)
  exact first_event D .Q G u h0 ho

/-- Proposition 612 (Emergence of a new direction).

The tables are operators from the functions of the prefix `F` to the coordinates `G`; `k = rank H` is the
dimension of the column space, and `N = Q_L B Q_E` is the normal block of the change.
Item 1: for `H_δ = H + δ B + o(δ)` and `s_j = σ_j(N) > 0` we have `σ_{k+j}(H_δ) = δ s_j + o(δ)` as `δ ↓ 0`.
Item 2: for the step `θ - δ g` of descent with the gradient `g = A* z`, `z = z_S + z_R`, the normal block
is `N = N_S + N_R`; if `σ_r(N_S) > ‖N_R‖`, then the directions with the numbers `k + 1, …, k + r` are new:
their singular values are `δ s_j + o(δ)` with `s_j > 0`.
Item 3: if `Q_E K₀ ⊆ row N_S`, the smallest positive singular value of `N_S` is at least `s > 0` and
`‖N_R‖ ≤ b`, then the distance from the unit vectors of `K₀` to `row H_δ` is at most `b/s + o(1)`,
uniformly. -/
theorem new_direction {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (H : F →L[ℝ] G) {n : ℕ} {Θ Z : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {table : Θ → F →L[ℝ] G} {θ : Θ} (hθ : table θ = H) {DH : Θ →L[ℝ] F →L[ℝ] G}
    (hDH : HasFDerivAt table DH θ) (A : Θ →L[ℝ] Z) (zS zR : Z) :
    (∀ (B : F →L[ℝ] G) (T : ℝ → F →L[ℝ] G),
      ((fun δ => T δ - H - δ • B) =o[𝓝[>] 0] fun δ : ℝ => δ) →
      ∀ (S : ∀ δ, Ch5.SingularSystem (T δ : F →ₗ[ℝ] G) n)
        (SN : Ch5.SingularSystem (normalBlock H B : F →ₗ[ℝ] G) n) (j : ℕ), 0 < SN.sv j →
        (fun δ => (S δ).sv (Module.finrank ℝ (colSpace H) + j) - δ * SN.sv j) =o[𝓝[>] 0]
          fun δ : ℝ => δ) ∧
    (normalBlock H (-DH (ContinuousLinearMap.adjoint A (zS + zR))) =
        normalBlock H (-DH (ContinuousLinearMap.adjoint A zS)) +
          normalBlock H (-DH (ContinuousLinearMap.adjoint A zR)) ∧
      ∀ (S : ∀ δ : ℝ, Ch5.SingularSystem
          (table (θ - δ • ContinuousLinearMap.adjoint A (zS + zR)) : F →ₗ[ℝ] G) n)
        (SN : Ch5.SingularSystem
          (normalBlock H (-DH (ContinuousLinearMap.adjoint A (zS + zR))) : F →ₗ[ℝ] G) n)
        (SS : Ch5.SingularSystem
          (normalBlock H (-DH (ContinuousLinearMap.adjoint A zS)) : F →ₗ[ℝ] G) n) (r : ℕ),
        ‖normalBlock H (-DH (ContinuousLinearMap.adjoint A zR))‖ < SS.sv r →
        ∀ j, 1 ≤ j → j ≤ r → 0 < SN.sv j ∧
          (fun δ => (S δ).sv (Module.finrank ℝ (colSpace H) + j) - δ * SN.sv j) =o[𝓝[>] 0]
            fun δ : ℝ => δ) ∧
    (∀ (BS BR : F →L[ℝ] G) (T : ℝ → F →L[ℝ] G),
      ((fun δ => T δ - H - δ • (BS + BR)) =o[𝓝[>] 0] fun δ : ℝ => δ) →
      ∀ (K₀ : Submodule ℝ F), (∀ v ∈ K₀, v - projOn (rowSpace H) v ∈ rowSpace (normalBlock H BS)) →
      ∀ s b : ℝ, 0 < s → (∀ x ∈ rowSpace (normalBlock H BS), s * ‖x‖ ≤ ‖normalBlock H BS x‖) →
        ‖normalBlock H BR‖ ≤ b →
        ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ K₀, ‖v‖ = 1 →
          Metric.infDist v (rowSpace (T δ) : Set F) ≤ b / s + ε) := by
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsum : normalBlock H (-DH (ContinuousLinearMap.adjoint A (zS + zR))) =
      normalBlock H (-DH (ContinuousLinearMap.adjoint A zS)) +
        normalBlock H (-DH (ContinuousLinearMap.adjoint A zR)) := by
    rw [map_add, map_add, neg_add, normalBlock_add]
  refine ⟨fun B T hT S SN j hs => birth hδ hpos H B hT S SN hs, ⟨hsum, ?_⟩, ?_⟩
  · intro S SN SS r hr j hj hjr
    have h1 : SS.sv r ≤ SN.sv r + ‖normalBlock H (-DH (ContinuousLinearMap.adjoint A zR))‖ := by
      refine sv_le_add SS SN r (norm_nonneg _) fun f => ?_
      show ‖normalBlock H (-DH (ContinuousLinearMap.adjoint A zS)) f -
        normalBlock H (-DH (ContinuousLinearMap.adjoint A (zS + zR))) f‖ ≤ _
      rw [hsum, ContinuousLinearMap.add_apply, sub_add_cancel_left, norm_neg]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 : 0 < SN.sv r := by linarith
    have h3 : 0 < SN.sv j := h2.trans_le (sv_anti SN hj hjr h2)
    refine ⟨h3, birth (T := fun δ : ℝ => table (θ - δ • ContinuousLinearMap.adjoint A (zS + zR)))
      hδ hpos H _ ?_ S SN h3⟩
    obtain ⟨g, hg⟩ : ∃ g, g = ContinuousLinearMap.adjoint A (zS + zR) := ⟨_, rfl⟩
    rw [← hg]
    have h4 : HasDerivAt (fun δ : ℝ => θ - δ • g) (-g) 0 := by
      have h5 := ((hasDerivAt_id (0 : ℝ)).smul_const g).const_sub θ
      rw [one_smul] at h5
      exact h5
    have h6 : HasFDerivAt table DH (θ - (0 : ℝ) • g) := by
      rw [zero_smul, sub_zero]
      exact hDH
    have h7 := hasDerivAt_iff_isLittleO.1 (h6.comp_hasDerivAt (0 : ℝ) h4)
    have h8 := h7.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine (h8.congr_left fun δ => ?_).congr_right fun δ => sub_zero δ
    show table (θ - δ • g) - table (θ - (0 : ℝ) • g) - (δ - 0) • DH (-g) = _
    rw [zero_smul, sub_zero, sub_zero, hθ, map_neg]
  · intro BS BR T hT K₀ hK s b hs hN hb ε hε
    haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
    haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
    exact row_space_approximation hδ hpos H BS BR hT hK hs hN hb hε

/-- Proposition 613 (Rotation of the row space).

Let `H` have full row rank and let `H_δ = H + δ B + o(δ)` as `δ ↓ 0`. Item 1: the rank does not change,
and the derivative of the projector `P_{E(δ)}` onto the row space at zero is
`H⁺ B Q_E + Q_E B* (H⁺)*`. Item 2: the derivative of the accessibility `a_S` is `2 tr(P_S H⁺ B Q_E)`.
Item 3: it is positive if the contribution of the class part `B_S` exceeds in absolute value that of the
remainder part `B_R`, `B = B_S + B_R`. Item 4: the accessibility of the orthogonal complement of `S`
decreases by exactly the same amount. -/
theorem row_space_rotation {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {H B : Matrix m n ℝ} (hrank : H.rank = Fintype.card m) {T : ℝ → Matrix m n ℝ} (h0 : T 0 = H)
    (hT : ∀ i j, HasDerivWithinAt (fun δ => T δ i j) (B i j) (Set.Ici 0) 0) {PS : Matrix n n ℝ}
    (hs : PS.transpose = PS) :
    ((∀ᶠ δ in 𝓝[≥] 0, (T δ).rank = H.rank) ∧
      ∀ i j, HasDerivWithinAt (fun δ => rowProjector (T δ) i j)
        ((pinv H * B * (1 - rowProjector H) +
          (1 - rowProjector H) * B.transpose * (pinv H).transpose : Matrix n n ℝ) i j) (Set.Ici 0) 0) ∧
    HasDerivWithinAt (fun δ => accessibility (rowProjector (T δ)) PS)
      (2 * (PS * (pinv H * B * (1 - rowProjector H))).trace) (Set.Ici 0) 0 ∧
    (∀ BS BR : Matrix m n ℝ, B = BS + BR →
      |(PS * (pinv H * BR * (1 - rowProjector H))).trace| <
        (PS * (pinv H * BS * (1 - rowProjector H))).trace →
      0 < 2 * (PS * (pinv H * B * (1 - rowProjector H))).trace) ∧
    ∀ᶠ δ in 𝓝[≥] 0, accessibility (rowProjector (T δ)) (1 - PS) - accessibility (rowProjector H) (1 - PS) =
      -(accessibility (rowProjector (T δ)) PS - accessibility (rowProjector H) PS) := by
  have hd := gram_det_of_rank hrank
  obtain ⟨hev, hP⟩ := rowProjector_deriv hd h0 hT
  refine ⟨⟨hev.mono fun δ h => (rank_of_gram_det h).trans hrank.symm, hP⟩, ?_, ?_, ?_⟩
  · refine accessibility_deriv hs fun i j => (hP i j).congr_deriv (congrFun (congrFun ?_ i) j)
    have h1 : (1 - rowProjector H).transpose = 1 - rowProjector H := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
      congr 1
      exact (pinv_spec H).domain_symm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h1, Matrix.mul_assoc (1 - rowProjector H)]
  · intro BS BR hB h
    have h1 : (PS * (pinv H * B * (1 - rowProjector H))).trace =
        (PS * (pinv H * BS * (1 - rowProjector H))).trace +
          (PS * (pinv H * BR * (1 - rowProjector H))).trace := by
      rw [hB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    have h2 := (abs_lt.1 h).1
    rw [h1]
    linarith
  · have h1 : ∀ P : Matrix n n ℝ, accessibility P (1 - PS) = P.trace - accessibility P PS := fun P => by
      unfold accessibility
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    filter_upwards [hev] with δ hδ
    rw [h1, h1, trace_rowProjector hδ, trace_rowProjector hd]
    ring

/-- Proposition 615 (Second-order upstream signal).

Item 1: for a risk `R` whose Hessian is Lipschitz near `θ₀`, `n` steps of descent with the step `η` give
`θ₀ - τ g₀ + C(n,2) η² Dg₀[g₀] + O(τ³)`, `τ = n η`, uniformly in `n` and `η`.
Items 2 to 4: the risk is `Φ(W H(ψ))` with an independent reader `W`, `W₀ = 0`, `J = D_ψ H` and the initial
residual `z₀ = ∇Φ(0)`. Item 2: the inputs change by `C(n,2) η² J J*(H₀ z₀* z₀) + O(τ³)`. Item 3: the
nonzero singular values `s_j` of the normal block of this correction give new directions with the singular
values `C(n,2) η² s_j + o(C(n,2) η²)` for `n ≥ 2` and `τ → 0`. Item 4: if `J J*` preserves the tables of
class type and `z₀` is of class type, then the leading term is of class type. -/
theorem upstream_signal {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {R : Θ → ℝ} {hess : Θ → Θ →L[ℝ] Θ} {θ₀ : Θ} {ρ : ℝ} (hρ : 0 < ρ) {L : NNReal}
    (hR : ∀ θ ∈ Metric.ball θ₀ ρ, HasFDerivAt (gradient R) (hess θ) θ)
    (hL : LipschitzOnWith L hess (Metric.ball θ₀ ρ))
    {P M N Ψ : Type*} [Fintype P] [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [NormedAddCommGroup Ψ] [InnerProductSpace ℝ Ψ] [CompleteSpace Ψ]
    {Φ : EuclideanSpace ℝ (P × N) → ℝ} (hΦ : ContDiff ℝ 1 Φ) {H : Ψ → EuclideanSpace ℝ (M × N)} {ψ₀ : Ψ}
    (hH : ContDiffAt ℝ 2 H ψ₀) {J : Ψ →L[ℝ] EuclideanSpace ℝ (M × N)} (hJ : J = fderiv ℝ H ψ₀)
    {ϑ₀ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)}
    (hϑ₀ : ϑ₀ = (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (0, ψ₀))
    {hess' : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →
      WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)}
    {ρ' : ℝ} (hρ' : 0 < ρ') {L' : NNReal}
    (hR' : ∀ θ ∈ Metric.ball ϑ₀ ρ', HasFDerivAt (gradient (readerRisk Φ H)) (hess' θ) θ)
    (hL' : LipschitzOnWith L' hess' (Metric.ball ϑ₀ ρ'))
    {z₀ : EuclideanSpace ℝ (P × N)} (hz₀ : z₀ = gradient Φ 0) {B : EuclideanSpace ℝ (M × N)}
    (hB : B = J (ContinuousLinearMap.adjoint J (tableMul (tableMul (H ψ₀) (tableTranspose z₀)) z₀))) :
    (∃ K > 0, ∃ τ₀ > 0, ∀ (n : ℕ) (η : ℝ), 0 ≤ η → n * η ≤ τ₀ →
      ‖descent (gradient R) η θ₀ n - (θ₀ - (n * η) • gradient R θ₀ +
        ((n.choose 2 : ℝ) * η ^ 2) • hess θ₀ (gradient R θ₀))‖ ≤ K * (n * η) ^ 3) ∧
    (∃ K > 0, ∃ τ₀ > 0, ∀ (n : ℕ) (η : ℝ), 0 ≤ η → n * η ≤ τ₀ →
      ‖H (descent (gradient (readerRisk Φ H)) η ϑ₀ n).2 - H ψ₀ - ((n.choose 2 : ℝ) * η ^ 2) • B‖ ≤
        K * (n * η) ^ 3) ∧
    (∀ {ι : Type} (l : Filter ι) (n : ι → ℕ) (η : ι → ℝ), (∀ i, 2 ≤ n i) → (∀ i, 0 < η i) →
      Tendsto (fun i => n i * η i) l (𝓝 0) → ∀ (d : ℕ)
      (S : ∀ i, Ch5.SingularSystem (actR (H (descent (gradient (readerRisk Φ H)) (η i) ϑ₀ (n i)).2) :
        EuclideanSpace ℝ N →ₗ[ℝ] EuclideanSpace ℝ M) d)
      (SN : Ch5.SingularSystem (normalBlock (actR (H ψ₀)) (actR B) :
        EuclideanSpace ℝ N →ₗ[ℝ] EuclideanSpace ℝ M) d) (j : ℕ), 0 < SN.sv j →
      (fun i => (S i).sv (Module.finrank ℝ (colSpace (actR (H ψ₀))) + j) -
        ((n i).choose 2 : ℝ) * η i ^ 2 * SN.sv j) =o[l] fun i => ((n i).choose 2 : ℝ) * η i ^ 2) ∧
    ∀ {S : Type} (w : N → ℝ) (σ : N → S),
      (∀ T : EuclideanSpace ℝ (M × N), ClassTable w σ T →
        ClassTable w σ (J (ContinuousLinearMap.adjoint J T))) →
      ClassTable w σ z₀ → ClassTable w σ B := by
  have h1 := descent_expansion hρ L.coe_nonneg hR fun θ hθ => by
    have h := hL.dist_le_mul θ hθ θ₀ (Metric.mem_ball_self hρ)
    have e : dist θ θ₀ = ‖θ - θ₀‖ := dist_eq_norm _ _
    rw [e] at h
    exact (dist_eq_norm (hess θ) (hess θ₀)).symm.le.trans h
  have h2 := upstream_correction hΦ hH hϑ₀ hρ' L'.coe_nonneg hR' (fun θ hθ => by
    have h := hL'.dist_le_mul θ hθ ϑ₀ (Metric.mem_ball_self hρ')
    have e : dist θ ϑ₀ = ‖θ - ϑ₀‖ := dist_eq_norm _ _
    rw [e] at h
    exact (dist_eq_norm (hess' θ) (hess' ϑ₀)).symm.le.trans h) hz₀
  rw [← hJ, ← hB] at h2
  refine ⟨h1, h2, ?_, ?_⟩
  · intro ι l n η hn hη hlim d S SN j hs
    obtain ⟨K, hK, τ₀, hτ₀, h3⟩ := h2
    exact upstream_birth (T := fun n η => H (descent (gradient (readerRisk Φ H)) η ϑ₀ n).2) hK hτ₀ h3
      hn hη hlim S SN hs
  · intro S w σ hpres hz
    rw [hB]
    exact hpres _ (classTable_mul _ hz)

end
end LTIntRelease.LTInt.Ch6
