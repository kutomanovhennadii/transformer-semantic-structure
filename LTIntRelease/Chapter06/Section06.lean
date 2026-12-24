/- Chapter 6, Section 6.6 of the paper: "How to Find the Act in Which the Value Is Read". The statements in
the order of the paper; the definitions are in `Section06/Definitions.lean`, the auxiliary lemmas in
`Section06/Lemmas`. -/
import LTIntRelease.Chapter06.Section05
import LTIntRelease.Chapter06.Section06.Lemmas.Reading
import LTIntRelease.Chapter06.Section06.Lemmas.Tangent
import LTIntRelease.Chapter06.Section06.Lemmas.SecondOrder
import LTIntRelease.Chapter06.Section06.Lemmas.Invariance

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v

/-- Theorem 623 (Reading in a natural act).

`e` is an event after the early boundary `B` whose inputs have zero `Q`-projection on natural data. If
`a_e > 0`, `ρ_e(∅) < a_e` and `ρ̂_e < a_e`, then all four conclusions of the theorem hold; they are the fields
of `EarlyBoundary.Reads`. -/
theorem reading_in_natural_act {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    {D : Contrasts X C S₀} {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)]
    [∀ k, InnerProductSpace ℝ (V k)] {G : EventGraph n V} (B : EarlyBoundary D G) (e : Fin n)
    (he : e ∉ G.initial)
    (hin : ∀ j ∈ G.parents e, D.Q (fun x c => B.continuation j c (B.state x)) = 0)
    (ha : 0 < D.size (B.portResponse e))
    (h0 : D.rho (B.portResponse e) none < D.size (B.portResponse e))
    (h1 : D.rhoHat (B.portResponse e) < D.size (B.portResponse e)) : B.Reads e :=
  B.reads e he hin ha h0 h1

/-- Proposition 624 (Test by two boundaries).

`cont` is the composition of the computation from the early boundary with the state `Z` to the output `O_B`
of the event; the boundary after the event is `(O_B, W)` with `Q W = 0`, `K` is the continuation, `b + L₁ o +
L₂ w` is its affine approximation, so that `L₁ = L|_{E_B}` and `ℓ_B = ‖L₁‖`; `F_*(x, c) = f(S(x), c)` and
`ε = ‖Y - F_*‖`. The assumption of the paper that the inputs of the event have zero projection is not needed
for these estimates. -/
theorem test_by_two_boundaries {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    (D : Contrasts X C S₀) {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵] (Z : X → 𝒵) {EB F E : Type v}
    [NormedAddCommGroup EB] [InnerProductSpace ℝ EB] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (cont : C → 𝒵 → EB) (W : X → C → F) (hW : D.Q W = 0)
    (K : EB × F → E) (b : E) (L₁ : EB →L[ℝ] E) (L₂ : F →ₗ[ℝ] E) (f : S₀ → C → E) {β Dn : ℝ}
    (hβ : D.rho (D.response cont Z) none ≤ β) {OB : X → C → EB}
    (hO : OB = D.natural (D.response cont Z)) {Y : X → C → E} (hY : Y = fun x c => K (OB x c, W x c))
    (hD : D.tnorm (D.Q fun x c => K (OB x c, W x c) - b - (L₁ (OB x c) + L₂ (W x c))) ≤ Dn) :
    (Dn + ‖L₁‖ * β < D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) →
      (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - Dn) / ‖L₁‖ ≤ D.size (D.response cont Z) ∧
      β < (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - Dn) / ‖L₁‖ ∧
      (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - Dn) / ‖L₁‖ - β ≤
        D.participation (D.response cont Z) ∧
      0 < (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - Dn) / ‖L₁‖ - β ∧
      D.tnorm ((fun x c => L₁ (D.Q OB x c)) - D.Q (D.target f)) ≤ D.tnorm (Y - D.target f) + Dn) ∧
    (Dn + 2 * (‖L₁‖ * β) < D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) →
      D.size (D.response cont Z) / 2 < D.participation (D.response cont Z)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = D.response cont Z := ⟨_, rfl⟩
  rw [← hT] at hO hβ ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = D.Q fun x c => K (OB x c, W x c) - b - (L₁ (OB x c) + L₂ (W x c)) := ⟨_, rfl⟩
  rw [← hR] at hD
  have h1 : D.Q Y = R + fun x c => L₁ (D.Q OB x c) := by
    have e1 : Y = (fun x c => K (OB x c, W x c) - b - (L₁ (OB x c) + L₂ (W x c))) +
        ((fun _ _ => b) + ((fun x c => L₁ (OB x c)) + fun x c => L₂ (W x c))) := by
      rw [hY]
      funext x c
      show K (OB x c, W x c) = K (OB x c, W x c) - b - (L₁ (OB x c) + L₂ (W x c)) +
        (b + (L₁ (OB x c) + L₂ (W x c)))
      abel
    have e2 : D.Q (fun x c => L₂ (W x c)) = 0 := by
      funext x c
      refine (D.project_map .Q L₂ W x c).trans ?_
      show L₂ (D.Q W x c) = 0
      rw [hW]
      exact map_zero L₂
    have e3 : D.Q (fun x c => L₁ (OB x c)) = fun x c => L₁ (D.Q OB x c) :=
      funext fun x => funext fun c => D.project_map .Q (L₁ : EB →ₗ[ℝ] E) OB x c
    have e4 : D.Q (fun (_ : X) (_ : C) => b) = 0 := D.Q_context fun _ => b
    rw [e1, D.Q_add_tables, D.Q_add_tables, D.Q_add_tables, e4, e2, e3, zero_add, add_zero, ← hR]
  have hs : D.size T = D.tnorm (D.Q OB) := by
    rw [hO]
    rfl
  have h2 : D.tnorm (D.Q Y) ≤ Dn + ‖L₁‖ * D.size T := by
    rw [h1, hs]
    exact (D.tnorm_add_le _ _).trans (add_le_add hD (D.tnorm_map_le L₁ _))
  have h3 := D.size_ge Y (D.target f)
  have h4 := (D.rho_nonneg T none).trans hβ
  have key : ∀ β', 0 ≤ β' → Dn + ‖L₁‖ * β' < D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) →
      β' < (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - Dn) / ‖L₁‖ ∧
      (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - Dn) / ‖L₁‖ ≤ D.size T := by
    intro β' hβ' h
    have hℓ : 0 < ‖L₁‖ := by
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0, zero_mul] at h h2
      linarith
    refine ⟨(lt_div_iff₀ hℓ).2 ?_, (div_le_iff₀ hℓ).2 ?_⟩
    · rw [mul_comm]
      linarith
    · rw [mul_comm]
      linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k1, k2⟩ := key β h4 h
    have h5 := D.participation_ge T (by linarith)
    refine ⟨k2, k1, by linarith, by linarith, ?_⟩
    have h6 : (fun x c => L₁ (D.Q OB x c)) - D.Q (D.target f) = D.Q (Y - D.target f) - R := by
      rw [D.Q_sub, h1]
      abel
    rw [h6]
    exact (D.tnorm_sub_le _ _).trans (add_le_add (D.tnorm_Q_le _) hD)
  · obtain ⟨k1, k2⟩ := key (2 * β) (by linarith) (by linarith)
    have h5 := D.participation_ge T (by linarith)
    linarith

/-- Theorem 625 (Use on the complete live boundary).

`O` is the group of ports of a later complete live boundary, `V_k` its natural table, `K` the continuation to
the output `Y`; `Δ`, `γ` and `lam` are `Δ_k`, `γ_k` and `λ_k` of the theorem (for `Q V_k = 0` the quotient is
`0`, as in the paper); `F_*(x, c) = f(S(x), c)`. In item 2 the sum is over the bypass ports. -/
theorem use_on_live_boundary {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    {D : Contrasts X C S₀} {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)]
    [∀ k, InnerProductSpace ℝ (V k)] {G : EventGraph n V} (B : EarlyBoundary D G) (O : Finset (Fin n))
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : C → PiLp 2 (fun k : O => V k) → E) (f : S₀ → C → E) {Vk : X → C → PiLp 2 (fun k : O => V k)}
    (hV : Vk = D.natural (B.groupResponse O)) {Y Δ : X → C → E} (hY : Y = fun x c => K c (Vk x c))
    (hΔ : Δ = D.Q fun x c => K c (Vk x c) - K c (Vk x c - D.Q Vk x c)) {γ lam : ℝ}
    (hγ : γ = D.tnorm (D.Q fun x c => K c (Vk x c - D.Q Vk x c)))
    (hl : lam = D.tnorm Δ / D.tnorm (D.Q Vk)) :
    (0 < lam → lam * D.rhoHat (B.groupResponse O) + γ <
        D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) →
      (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - γ) / lam ≤ D.tnorm (D.Q Vk) ∧
      (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - γ) / lam - D.rhoHat (B.groupResponse O) ≤
        D.valueSize (B.groupResponse O) ∧
      0 < (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - γ) / lam -
        D.rhoHat (B.groupResponse O) ∧
      D.tnorm (D.Q Vk - D.Q (D.valueTable (B.groupResponse O))) ≤ D.rhoHat (B.groupResponse O) ∧
      D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - γ ≤
        tableInner D.μ D.ν ((D.tnorm (D.Q Y))⁻¹ • D.Q Y) Δ ∧
      D.tnorm (Δ - D.Q (D.target f)) ≤ D.tnorm (Y - D.target f) + γ) ∧
    (open Classical in Real.sqrt (∑ k ∈ O.filter (fun k => ¬ G.Path B.A k),
        D.tnorm (D.Q fun x c => B.continuation k c (B.state x)) ^ 2) ≤
      ⨅ t, D.rho (B.groupResponse O) t) ∧
    (lam * D.rho (B.groupResponse O) none + γ < D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) →
      0 < D.participation (B.groupResponse O)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = D.Q fun x c => K c (Vk x c - D.Q Vk x c) := ⟨_, rfl⟩
  rw [← hP] at hγ
  have h0 : D.tnorm Δ = lam * D.tnorm (D.Q Vk) := by
    by_cases h : D.tnorm (D.Q Vk) = 0
    · have hq : D.Q Vk = 0 := D.tnorm_eq_zero h
      have h1 : (fun x c => K c (Vk x c) - K c (Vk x c - D.Q Vk x c)) = fun _ _ => (0 : E) := by
        funext x c
        rw [hq]
        show K c (Vk x c) - K c (Vk x c - 0) = 0
        rw [sub_zero, sub_self]
      have h2 : D.Q (fun (_ : X) (_ : C) => (0 : E)) = 0 := D.Q_context fun _ => 0
      rw [h, mul_zero, hΔ, h1, h2, D.tnorm_zero]
    · rw [hl, div_mul_cancel₀ _ h]
  have h1 : Δ = D.Q Y - P := by
    rw [hΔ, hY, hP]
    exact D.project_sub .Q (fun x c => K c (Vk x c)) fun x c => K c (Vk x c - D.Q Vk x c)
  have h2 := D.size_ge Y (D.target f)
  have h3 : D.tnorm (D.Q Y) ≤ lam * D.tnorm (D.Q Vk) + γ := by
    have h4 := D.tnorm_triangle (D.Q Y) Δ
    have h5 : D.Q Y - Δ = P := by
      rw [h1]
      abel
    rwa [h5, h0, ← hγ] at h4
  have hsize : D.size (B.groupResponse O) = D.tnorm (D.Q Vk) := by
    rw [hV]
    rfl
  have hγ0 : 0 ≤ γ := hγ ▸ D.tnorm_nonneg P
  refine ⟨fun hlam h => ?_, ?_, fun h => ?_⟩
  · have hr : 0 ≤ D.rhoHat (B.groupResponse O) := Real.sqrt_nonneg _
    have k1 : (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - γ) / lam ≤ D.tnorm (D.Q Vk) := by
      rw [div_le_iff₀ hlam, mul_comm]
      linarith
    have k2 : D.rhoHat (B.groupResponse O) <
        (D.tnorm (D.Q (D.target f)) - D.tnorm (Y - D.target f) - γ) / lam := by
      rw [lt_div_iff₀ hlam, mul_comm]
      linarith
    have k3 : D.tnorm (D.Q Vk - D.Q (D.valueTable (B.groupResponse O))) ≤ D.rhoHat (B.groupResponse O) := by
      rw [hV]
      exact D.natural_sub_value _
    have k4 := D.tnorm_triangle (D.Q Vk) (D.Q (D.valueTable (B.groupResponse O)))
    have k5 : D.valueSize (B.groupResponse O) = D.tnorm (D.Q (D.valueTable (B.groupResponse O))) := rfl
    have k6 : 0 ≤ lam * D.rhoHat (B.groupResponse O) := mul_nonneg hlam.le hr
    refine ⟨k1, by linarith, by linarith, k3, ?_, ?_⟩
    · have k7 := D.direction_ge (A := D.Q Y) (by linarith) P
      rw [← h1, ← hγ] at k7
      linarith
    · have k7 : Δ - D.Q (D.target f) = D.Q (Y - D.target f) - P := by
        rw [D.Q_sub, h1]
        abel
      rw [k7]
      refine (D.tnorm_sub_le _ _).trans ?_
      rw [← hγ]
      exact add_le_add_right (D.tnorm_Q_le _) _
  · classical
    exact le_ciInf fun t => Real.sqrt_le_iff.2 ⟨D.rho_nonneg _ t, (bypass B).2 O t⟩
  · have hlam : 0 ≤ lam := hl ▸ div_nonneg (D.tnorm_nonneg _) (D.tnorm_nonneg _)
    have k1 : D.rho (B.groupResponse O) none < D.tnorm (D.Q Vk) :=
      lt_of_mul_lt_mul_left (by linarith) hlam
    have k2 := D.rho_nonneg (B.groupResponse O) none
    have k3 := D.participation_ge (B.groupResponse O) (by rw [hsize]; linarith)
    rw [hsize] at k3
    linarith

/-- Corollary 626 (First connection of the record with the context).

If the response of the group `O` to the record has a nonzero projection, then there is a first event with a
nonzero projection of the response; it is not later than `O`, it is a descendant of `A`, and it is nonaffine on
the region of the mixed states (the fields of `EarlyBoundary.FirstConnection`). -/
theorem first_connection {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    {D : Contrasts X C S₀} {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)]
    [∀ k, InnerProductSpace ℝ (V k)] {G : EventGraph n V} (B : EarlyBoundary D G) (O : Finset (Fin n))
    (h : 0 < D.valueSize (B.groupResponse O)) : ∃ e, B.FirstConnection O e :=
  B.exists_first_connection O h

/-- Corollary 627 (Formation from the value).

The output `Y` is the group `O` of ports, `W` is its table of responses, `ρ_Y^max ≤ κ` and `c_n = √(n - 1)`,
where `n` is the number of values; `F_*(x, c) = f(S(x), c)`, `ε = ‖Y - F_*‖`. The items are those of the paper;
the estimate for `j_Y` is given for `a_Y > 0`, where the direction is defined. -/
theorem formation_from_value {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    {D : Contrasts X C S₀} {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)]
    [∀ k, InnerProductSpace ℝ (V k)] {G : EventGraph n V} (B : EarlyBoundary D G) (O : Finset (Fin n))
    (f : S₀ → C → PiLp 2 (fun k : O => V k)) {W : Option S₀ → X → C → PiLp 2 (fun k : O => V k)}
    (hW : W = B.groupResponse O) {κ cn ε : ℝ} (hκ : D.FormedFromValue W κ)
    (hc : cn = Real.sqrt ((Fintype.card S₀ : ℝ) - 1)) (hε : ε = D.tnorm (D.natural W - D.target f)) :
    (D.tnorm (D.Q (D.natural W) - D.Q (D.valueTable W)) ≤ cn * κ ∧
      D.tnorm (D.Q (D.target f)) - ε - cn * κ ≤ D.valueSize W ∧
      (0 < D.size W → D.tnorm (D.Q (D.target f)) - ε - κ ≤ D.participation W) ∧
      D.swapError W f ≤ Real.sqrt (κ ^ 2 + (cn * κ + ε) ^ 2)) ∧
    Real.sqrt (∑ s, D.mass s * D.cnorm (D.PC fun c => D.valueResponse W (some s) c - f s c) ^ 2) ≤
      cn * κ + ε ∧
    (∀ s s', D.meanError W f s + D.meanError W f s' < D.cnorm (D.PC fun c => f s c - f s' c) →
      D.record B.state (some s) ≠ D.record B.state (some s')) ∧
    (ε + cn * κ < D.tnorm (D.Q (D.target f)) → ∃ e, B.FirstConnection O e) ∧
    ∀ e, e ∉ G.initial → (∀ j ∈ G.parents e, D.Q (fun x c => B.continuation j c (B.state x)) = 0) →
      0 < D.size (B.portResponse e) → D.rho (B.portResponse e) none < D.size (B.portResponse e) →
      D.rhoHat (B.portResponse e) < D.size (B.portResponse e) → B.Reads e := by
  obtain ⟨t1, t2, t3, ⟨_, t4⟩, t5⟩ := decomposition_and_test D B.state (B.groupContinuation O) f hW
  rw [← hε] at t3 t4
  have r1 : D.rhoHat W ≤ cn * κ := hc ▸ D.rhoHat_le W hκ
  have r2 : D.rhoBar W ≤ κ := D.rhoBar_le W hκ
  have r3 : D.rho W none ≤ κ := (D.rho_le_max W none).trans hκ
  have r4 : 0 ≤ D.rhoBar W := Real.sqrt_nonneg _
  have r5 : 0 ≤ D.rhoHat W := Real.sqrt_nonneg _
  have hε0 : 0 ≤ ε := hε ▸ D.tnorm_nonneg _
  have s1 := D.size_ge_target W f
  rw [← hε] at s1
  have hval : D.tnorm (D.Q (D.target f)) - ε - cn * κ ≤ D.valueSize W := by
    have s2 := D.tnorm_triangle (D.Q (D.natural W)) (D.Q (D.valueTable W))
    have s3 : D.size W = D.tnorm (D.Q (D.natural W)) := rfl
    have s4 : D.valueSize W = D.tnorm (D.Q (D.valueTable W)) := rfl
    linarith
  refine ⟨⟨t1.trans r1, hval, fun ha => ?_, t4.trans (Real.sqrt_le_sqrt ?_)⟩, by linarith,
    fun s s' h => (t5 s s' h).2, fun h => ?_, fun e he hin ha h0 h1 => B.reads e he hin ha h0 h1⟩
  · have s2 := (t2 ha).1
    linarith
  · exact add_le_add (pow_le_pow_left₀ r4 r2 2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · refine B.exists_first_connection O ?_
    rw [← hW]
    linarith

/-- Proposition 630 (Saturation of the width).

`S` is a singular system of `T_*`, `r = rank T_*`; the numbers `wm` and `pm` are positive lower bounds of the
weights and of the target probabilities, in particular `w_min` and `p_min`; the sum over `m ≤ i` with numbers from
zero is the sum over `j > m`. Item 1 uses the Eckart--Young theorem `EckartYoungTail` (hypothesis). In item 4 the
bound on `σ_min(O|im H)` is written on the vectors `H z`. In item 5 `Q` is a projector onto `L_i = H(S_i)` along
the others and `P` a projector onto `S_i` along the others; on `S_*` one has `Q H = H P`. -/
theorem saturation_of_the_width {X C Word : Type u} [Fintype X] [Fintype C] [Fintype Word] [Nonempty Word]
    {m : ℕ} (I : AffineInterface X C Word m) {n : ℕ}
    (S : Ch5.SingularSystem (matOp I.Tstar : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (C × Word)) n) {r : ℕ}
    (hr : r = Module.finrank ℝ (colSpace (matOp I.Tstar))) {ι : Type*}
    (Si : ι → Submodule ℝ (EuclideanSpace ℝ X)) :
    (Ch5.EckartYoungTail (EuclideanSpace ℝ X) (EuclideanSpace ℝ (C × Word)) → m < r → ∀ wm pm : ℝ, 0 < wm →
      0 < pm → (∀ x c, wm ≤ I.w x c) → (∀ x c k, pm ≤ I.p x c k) →
      wm * pm ^ 2 / 8 * min 1 (∑ i ∈ univ.filter (fun i : Fin n => m ≤ i.val), S.σ i ^ 2) ≤ I.excessRisk ∧
      0 < wm * pm ^ 2 / 8 * min 1 (∑ i ∈ univ.filter (fun i : Fin n => m ≤ i.val), S.σ i ^ 2)) ∧
    (I.T = I.Tstar → rowSpace (matOp I.Tstar) ≤ rowSpace (matOp I.H) ∧
      Module.finrank ℝ (colSpace ((matOp I.H).comp
        (ContinuousLinearMap.id ℝ _ - projOn (rowSpace (matOp I.Tstar))))) + r =
          Module.finrank ℝ (colSpace (matOp I.H))) ∧
    (I.T = I.Tstar → Module.finrank ℝ (colSpace (matOp I.H)) = r → ∀ x y,
      (∀ q, I.targetLogits q x = I.targetLogits q y) ↔ I.a x = I.a y) ∧
    (∀ ε, ε = Ch5.hsNorm (matOp (I.T - I.Tstar) : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (C × Word)) →
      ε < S.sv r → Module.finrank ℝ (colSpace (matOp I.H)) ≤ r →
      (∀ z, (S.sv r - ε) / ‖matOp I.H‖ * ‖matOp I.H z‖ ≤ ‖matOp I.reader (matOp I.H z)‖) ∧
      Ch5.hsNorm ((matOp I.H).comp (ContinuousLinearMap.id ℝ _ - projOn (rowSpace (matOp I.Tstar))) :
        EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≤ ‖matOp I.H‖ * ε / (S.sv r - ε)) ∧
    (I.T = I.Tstar → iSupIndep Si → ⨆ i, Si i = rowSpace (matOp I.Tstar) →
      iSupIndep (fun i => (Si i).map (matOp I.H : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) ∧
      ∀ (i : ι) (P : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X)
        (Q : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), (∀ s ∈ Si i, P s = s) →
        (∀ j, j ≠ i → ∀ s ∈ Si j, P s = 0) →
        (∀ y ∈ (Si i).map (matOp I.H : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), Q y = y) →
        (∀ j, j ≠ i → ∀ y ∈ (Si j).map (matOp I.H : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
          Q y = 0) → ∀ s ∈ rowSpace (matOp I.Tstar), Q (matOp I.H s) = matOp I.H (P s)) := by
  classical
  have hread : I.T = I.Tstar → ∀ z, matOp I.reader (matOp I.H z) = matOp I.Tstar z := fun h z => by
    rw [← I.matOp_T, h]
  refine ⟨fun hEY hm wm pm hw hpm hwm hp => ?_, fun h => ?_, fun h hk x y => ?_, fun ε hε hlt hk => ?_,
    fun h hS hsum => roles_transferred (hread h) hS hsum⟩
  · obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑ i ∈ univ.filter (fun i : Fin n => m ≤ i.val), S.σ i ^ 2 := ⟨_, rfl⟩
    have hτ0 : 0 < τ := hτ ▸ tail_pos S (hr ▸ hm)
    have hB : 0 < wm * pm ^ 2 / 8 := by positivity
    rw [← hτ]
    refine ⟨?_, mul_pos hB (lt_min one_pos hτ0)⟩
    by_cases hL : I.excessRisk < wm * pm ^ 2 / 8
    · have h1 := I.table_error hw hpm hwm hp hL
      have h2 := rank_through (matOp I.H) (matOp I.reader) I.matOp_T
      rw [finrank_euclideanSpace_fin] at h2
      have h3 := hEY (matOp I.Tstar) (matOp I.T) n S m h2
      have h4 : (matOp I.Tstar : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (C × Word)) - matOp I.T =
          matOp (I.Tstar - I.T) := LinearMap.ext fun z => (matOp_sub _ _ z).symm
      rw [h4, hsNorm_matOp_sq, ← hτ] at h3
      exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h3) hB.le).trans h1
    · exact (mul_le_of_le_one_right hB.le (min_le_left _ _)).trans (not_lt.1 hL)
  · refine ⟨row_le_of_read (hread h), ?_⟩
    rw [hr]
    exact rank_remainder (hread h)
  · have h1 := ker_eq_of_read (hread h) (hk.trans hr)
    rw [← I.Tstar_col, ← I.H_col, ← matOp_columns, ← matOp_columns, h1]
  · have hD : ∀ x, matOp (I.T - I.Tstar) x = matOp I.reader (matOp I.H x) - matOp I.Tstar x := fun x => by
      rw [matOp_sub, I.matOp_T]
    have hdiff : ∀ x, ‖matOp I.reader (matOp I.H x) - matOp I.Tstar x‖ ≤ ε * ‖x‖ := fun x => by
      rw [← hD, hε]
      exact Ch5.strong_norm_le_hs _ x
    have hε0 : 0 ≤ ε := hε ▸ Ch5.strong_hs_nonneg _
    subst hr
    refine ⟨fun z => ?_, remainder_small S hdiff hlt hk hD hε⟩
    have h1 := reader_lower S hdiff hlt hk hε0 z
    rcases (norm_nonneg (matOp I.H)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, zero_mul]
      exact norm_nonneg _
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm ‖matOp I.reader (matOp I.H z)‖]
      exact h1

/-- Proposition 631 (Tangent acquisition at width equal to the rank).

`d = F_* - F`, `N = Q_L (T_* - T) Q_E`, `σ_* = σ_m(T_*)` with `m = rank T_*`; `l θ' (x, c)` are the centered logits
at the parameters `θ'`, at `θ` they are the logits of `I`. The curvatures `μ` and `M` are those of the weighted
rows `w_xc KL` on the segments from the target logits to the logits. `u` is a preimage of `d - N` under the
Jacobian `A` of the weighted logits. Item 3 is the step of Proposition 599 with the gradient `gB` of the other
part of the risk. -/
theorem tangent_acquisition {X C Word : Type u} [Fintype X] [Fintype C] [Fintype Word] [Nonempty Word]
    [DecidableEq X] {m : ℕ} (I : AffineInterface X C Word m) {n : ℕ}
    (S : Ch5.SingularSystem (matOp I.Tstar : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (C × Word)) n)
    (hm : m = Module.finrank ℝ (colSpace (matOp I.Tstar))) (hm0 : 0 < m) {d N : Matrix (C × Word) X ℝ}
    (hd : d = I.targetLogits - I.centeredLogits)
    (hN : N = entries (normalBlock (matOp I.T) (matOp (I.Tstar - I.T)))) :
    ‖asVector N‖ ≤ ‖asVector d‖ ^ 2 / S.sv m ∧
    ∀ {Θ : Type v} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
      {l : Θ → X × C → Word → ℝ} {θ : Θ}, (∀ x c k, l θ (x, c) k = I.centeredLogits (c, k) x) →
      ∀ {A : Θ →L[ℝ] EuclideanSpace ℝ ((X × C) × Word)}, HasFDerivAt (fun θ => I.rows.weighted (l θ)) A θ →
      ∀ {μ M s : ℝ}, 0 < μ → 0 < M → 0 < s →
      (∀ x c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Word → ℝ, ∑ a, v a = 0 →
        μ * ∑ a, v a ^ 2 ≤ I.w x c * Ch5.logsumexpHessian (fun a => Ch5.centeredLog (I.p x c) a +
            t * (l θ (x, c) a - Ch5.centeredLog (I.p x c) a)) v ∧
          I.w x c * Ch5.logsumexpHessian (fun a => Ch5.centeredLog (I.p x c) a +
            t * (l θ (x, c) a - Ch5.centeredLog (I.p x c) a)) v ≤ M * ∑ a, v a ^ 2) →
      ∀ {u : Θ}, (∀ x c k, A u ((x, c), k) = Real.sqrt (I.w x c) * (d - N) (c, k) x) →
      ‖u‖ ≤ ‖asVector (d - N)‖ / s → ‖asVector d‖ ≤ μ * S.sv m / (4 * M) →
      ∀ {gZ : Θ}, gZ = gradient (fun θ => I.rows.nll univ (l θ)) θ →
      μ * s ^ 2 / 8 * I.excessRisk ≤ ‖gZ‖ ^ 2 ∧
      ∀ (gB : Θ) (ρ b η K : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ b → 0 < η →
        -ρ * ‖gZ‖ ^ 2 - b * ‖gZ‖ ≤ inner (𝕜 := ℝ) gZ gB →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          DifferentiableAt ℝ (fun θ => I.rows.nll univ (l θ)) (θ + t • (-η • (gZ + gB))) ∧
          ‖gradient (fun θ => I.rows.nll univ (l θ)) (θ + t • (-η • (gZ + gB))) - gZ‖ ≤
            K * ‖t • (-η • (gZ + gB))‖) →
        I.rows.excess univ (l (θ - η • (gZ + gB))) ≤ (1 - η * (1 - ρ) * μ * s ^ 2 / 16) * I.excessRisk +
          η * b ^ 2 / (2 * (1 - ρ)) + K * η ^ 2 / 2 * ‖gZ + gB‖ ^ 2 := by
  classical
  have hNop : matOp N = normalBlock (matOp I.T) (matOp (I.Tstar - I.T)) := by rw [hN, matOp_entries]
  have hσ : 0 < S.sv m := (sv_pos S (k := m) hm0 hm.le).2
  have h1 : ‖asVector N‖ ≤ ‖asVector d‖ ^ 2 / S.sv m := by
    have h2 := normal_quadratic (matOp I.T) (matOp I.Tstar) S (hm ▸ hσ)
    have h3 : matOp I.Tstar - matOp I.T = matOp (I.Tstar - I.T) :=
      ContinuousLinearMap.ext fun z => (matOp_sub _ _ z).symm
    rw [← ContinuousLinearMap.coe_sub, h3, ← hNop, hsNorm_matOp, hsNorm_matOp, ← hm] at h2
    exact h2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (I.center_error_le hd) 2) hσ.le)
  refine ⟨h1, ?_⟩
  intro Θ _ _ _ l θ hl A hA μ M s hμ hM hs hH u hAu hu hsmall gZ hgZ
  obtain ⟨c1, c2, c3⟩ := I.curvature_bounds hl hd hμ hM hH
  have hL : 0 ≤ I.excessRisk := I.excess_rows hl ▸ I.rows.excess_nonneg univ (l θ)
  have hgA : gZ = ContinuousLinearMap.adjoint A (I.rows.residual univ (l θ)) :=
    hgZ.trans (I.rows.nll_hasGradientAt hA univ).gradient
  obtain ⟨z, hz⟩ : ∃ z, z = asVector (I.residualTable (l θ)) := ⟨_, rfl⟩
  rw [← hz] at c2 c3
  have hin : inner (𝕜 := ℝ) gZ u = inner (𝕜 := ℝ) z (asVector d) - inner (𝕜 := ℝ) z (asVector N) := by
    rw [hgA, ContinuousLinearMap.adjoint_inner_left, I.residual_inner (l θ) (d - N) hAu, asVector_sub,
      inner_sub_right, hz]
  have hstep : μ * s ^ 2 / 8 * I.excessRisk ≤ ‖gZ‖ ^ 2 := by
    refine gradient_from_tangent (a := ‖asVector d‖) (g := ‖gZ‖) (d' := ‖asVector (d - N)‖) hL hμ hM hs hσ
      (norm_nonneg _) (norm_nonneg _) c3 (zN := inner (𝕜 := ℝ) z (asVector N)) ?_ hsmall c1
      (I.tangent_part_le hd hNop) ?_
    · have k1 := (abs_le.1 (abs_real_inner_le_norm z (asVector N))).1
      have k2 : ‖z‖ * ‖asVector N‖ ≤ M * ‖asVector d‖ * (‖asVector d‖ ^ 2 / S.sv m) :=
        mul_le_mul c2 h1 (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))
      linarith
    · have k1 := (abs_le.1 (abs_real_inner_le_norm gZ u)).1
      have k2 := mul_le_mul_of_nonneg_left hu (norm_nonneg gZ)
      linarith
  refine ⟨hstep, fun gB ρ b η K _ hρ1 _ hη hint hseg => ?_⟩
  have k1 := descent_step hgZ hstep hρ1 hη hint hseg
  have k2 := I.rows.excess_eq univ (l θ)
  rw [I.excess_rows hl] at k2
  rw [I.rows.excess_eq univ (l (θ - η • (gZ + gB)))]
  linarith

/-- Proposition 632 (Saturation under an accessible signal).

The interface `T = O A` has width `m`; `R` is the risk as a function of the table `T` near the current one, `Risk`
the risk as a function of the parameters, `θ₀` its local minimum. For a unit zero direction `e` and every
`c > 0` a continuous path `ϑ` of the actual parameters realizes the joint change of the factors, the other
functions being preserved. -/
theorem saturation_under_accessible_signal {I J : Type*} [Fintype I] [Fintype J] {m : ℕ}
    (O : Matrix I (Fin m) ℝ) (A : Matrix (Fin m) J ℝ) {R : EuclideanSpace ℝ (I × J) → ℝ}
    (hR : ContDiffAt ℝ 2 R (asVector (O * A))) {a : EuclideanSpace ℝ I} {b : EuclideanSpace ℝ J} {γ : ℝ}
    (hγ : 0 < γ) (hG : inner (𝕜 := ℝ) (gradient R (asVector (O * A))) (outer a b) = -γ) {Θ : Type*}
    [TopologicalSpace Θ] {Risk : Θ → ℝ} {θ₀ : Θ} (hmin : IsLocalMin Risk θ₀)
    (hpath : ∀ e : EuclideanSpace ℝ (Fin m), ‖e‖ = 1 → ∀ c > 0,
      ((∀ i, ∑ k, O i k * e k = 0) → ∃ ϑ : ℝ → Θ, ContinuousAt ϑ 0 ∧ ϑ 0 = θ₀ ∧ ∀ᶠ t in nhds 0,
        Risk (ϑ t) = R (asVector ((O + t • Matrix.vecMulVec a e) * (A + (c * t) • Matrix.vecMulVec e b)))) ∧
      ((∀ j, ∑ k, e k * A k j = 0) → ∃ ϑ : ℝ → Θ, ContinuousAt ϑ 0 ∧ ϑ 0 = θ₀ ∧ ∀ᶠ t in nhds 0,
        Risk (ϑ t) = R (asVector ((O + (c * t) • Matrix.vecMulVec a e) * (A + t • Matrix.vecMulVec e b))))) :
    O.rank = m ∧ A.rank = m := by
  have hY : fderiv ℝ R (asVector (O * A)) (outer a b) < 0 := by
    rw [grad_inner (hR.differentiableAt (by norm_num)), hG]
    linarith
  have key : ∀ X : EuclideanSpace ℝ (I × J), (∀ c > 0, ∃ ϑ : ℝ → Θ, ContinuousAt ϑ 0 ∧ ϑ 0 = θ₀ ∧
      ∀ᶠ t in nhds 0, Risk (ϑ t) = R (asVector (O * A) + t • X + (c * t ^ 2) • outer a b)) → False := by
    intro X h
    refine no_second_order_descent hR X hY fun c hc => ?_
    obtain ⟨ϑ, hc1, h0, h1⟩ := h c hc
    have h2 := h1.self_of_nhds
    have h3 : asVector (O * A) + (0 : ℝ) • X + (c * (0 : ℝ) ^ 2) • outer a b = asVector (O * A) := by simp
    rw [h3, h0] at h2
    have h4 : ∀ᶠ t in nhds (0 : ℝ), Risk θ₀ ≤ Risk (ϑ t) := by
      have h5 : Filter.Tendsto ϑ (nhds 0) (nhds θ₀) := h0 ▸ hc1
      exact h5.eventually hmin
    filter_upwards [h1, h4] with t h5 h6
    rwa [← h2, ← h5]
  have hz : ∀ c t : ℝ, t * (c * t) = c * t ^ 2 := fun c t => by ring
  have hz' : ∀ c t : ℝ, c * t * t = c * t ^ 2 := fun c t => by ring
  constructor
  · refine Classical.byContradiction fun h => ?_
    obtain ⟨e, he, hOe⟩ := exists_unit_kernel O h
    obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ J, ∀ j, y j = ∑ k, e k * A k j :=
      ⟨(WithLp.equiv 2 (J → ℝ)).symm fun j => ∑ k, e k * A k j, fun _ => rfl⟩
    refine key (outer a y) fun c hc => ?_
    obtain ⟨ϑ, h1, h2, h3⟩ := (hpath e he c hc).1 hOe
    refine ⟨ϑ, h1, h2, h3.mono fun t ht => ?_⟩
    have h4 : outer (0 : EuclideanSpace ℝ I) b = 0 := by
      ext p
      exact zero_mul _
    rw [ht, product_path O A a b he (x := 0) (y := y) (fun i => (hOe i).symm) hy, h4, smul_zero, add_zero, hz]
  · refine Classical.byContradiction fun h => ?_
    obtain ⟨e, he, heA⟩ := exists_unit_kernel A.transpose (by rwa [Matrix.rank_transpose])
    have heA' : ∀ j, ∑ k, e k * A k j = 0 := fun j =>
      (sum_congr rfl fun k _ => mul_comm _ _).trans (heA j)
    obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ I, ∀ i, x i = ∑ k, O i k * e k :=
      ⟨(WithLp.equiv 2 (I → ℝ)).symm fun i => ∑ k, O i k * e k, fun _ => rfl⟩
    refine key (outer x b) fun c hc => ?_
    obtain ⟨ϑ, h1, h2, h3⟩ := (hpath e he c hc).2 heA'
    refine ⟨ϑ, h1, h2, h3.mono fun t ht => ?_⟩
    have h4 : outer a (0 : EuclideanSpace ℝ J) = 0 := by
      ext p
      exact mul_zero _
    rw [ht, product_path O A a b he (x := x) (y := 0) hx (fun j => (heA' j).symm), h4, smul_zero, zero_add, hz']

/-- Proposition 633 (Invariance under a nonzero deficit).

The weights of the uses are balanced, `w_xc = w_x v_{s,c}`; `V = I.variability θ I.w O`; `μ`, `O` and `u` satisfy
the conditions `AccessibleAffine`. The reader matrices `O_c` are centered over the vocabulary, as in Definition
629. In item 4 the constants `μ`, `K` and `α` are common for the trajectory, and the risk is bounded below by
`L`. -/
theorem invariance_under_nonzero_deficit {Θ E X C S Word : Type*} [Fintype X] [Fintype C] [Fintype Word]
    [Nonempty Word] [DecidableEq S] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ClassInterface Θ E X C S Word)
    (hw : ∀ x c, I.w x c = I.ω x * I.ν (I.s x) c) {μ : ℝ} (hμ : 0 < μ) :
    (∀ θ u O, I.AccessibleAffine θ u O μ →
      fderiv ℝ I.risk θ u ≤ -μ * I.variability θ I.w O ∧
      (IsLocalMin I.risk θ → I.variability θ I.w O = 0) ∧
      (IsLocalMin I.risk θ → (∀ e ∈ Submodule.span ℝ (Set.range (I.dev θ)), (∀ c, O c e = 0) → e = 0) →
        ∀ x, I.dev θ x = 0)) ∧
    ∀ (θ u : ℕ → Θ) (O : ℕ → C → E →L[ℝ] EuclideanSpace ℝ Word) (K α L : ℝ),
      (∀ t, I.AccessibleAffine (θ t) (u t) (O t) μ) → 0 < α →
      (∀ t, ‖u t‖ ≤ K * Real.sqrt (I.variability (θ t) I.w (O t))) →
      (∀ t, I.risk (θ (t + 1)) ≤ I.risk (θ t) - α * ‖gradient I.risk (θ t)‖ ^ 2) → (∀ t, L ≤ I.risk (θ t)) →
      Summable fun t => I.variability (θ t) I.w (O t) := by
  have hV : ∀ θ O, 0 ≤ I.variability θ I.w O := fun θ O => I.variability_nonneg θ I.w_pos O
  have hzero : ∀ θ u O, I.AccessibleAffine θ u O μ → IsLocalMin I.risk θ → I.variability θ I.w O = 0 := by
    intro θ u O h hmin
    have h1 := I.balanced_direction hw h
    rw [hmin.fderiv_eq_zero, ContinuousLinearMap.zero_apply] at h1
    have h2 : I.variability θ I.w O ≤ 0 := not_lt.1 fun h3 => by
      have := mul_pos hμ h3
      linarith
    exact le_antisymm h2 (hV θ O)
  refine ⟨fun θ u O h => ⟨?_, hzero θ u O h, fun hmin hinj x => ?_⟩, fun θ u O K α L h hα hu hs hL => ?_⟩
  · rw [neg_mul]
    exact I.balanced_direction hw h
  · refine hinj _ (Submodule.subset_span ⟨x, rfl⟩) fun c => ?_
    have h1 := hzero θ u O h hmin
    have h2 : ∀ x c, 0 ≤ I.w x c * ‖O c (I.dev θ x)‖ ^ 2 := fun x c =>
      mul_nonneg (I.w_pos x c).le (sq_nonneg _)
    have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun c _ => h2 x c).1 h1 x (mem_univ x)
    have h4 := (sum_eq_zero_iff_of_nonneg fun c _ => h2 x c).1 h3 c (mem_univ c)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_left (I.w_pos x c).ne'))
  · have hone : ∀ t, μ ^ 2 * α * I.variability (θ t) I.w (O t) ≤
        K ^ 2 * (I.risk (θ t) - I.risk (θ (t + 1))) := by
      intro t
      obtain ⟨V, hVt⟩ : ∃ V, V = I.variability (θ t) I.w (O t) := ⟨_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g, g = ‖gradient I.risk (θ t)‖ := ⟨_, rfl⟩
      have h1 := I.balanced_direction hw (h t)
      have h2 := hu t
      have h3 := hs t
      rw [grad_inner (I.risk_direction (h t).realizes).1] at h1
      have h4 := (abs_le.1 (abs_real_inner_le_norm (gradient I.risk (θ t)) (u t))).1
      have h5 := hV (θ t) (O t)
      rw [← hVt] at h1 h2 h5 ⊢
      rw [← hg] at h3 h4
      have hg0 : 0 ≤ g := hg ▸ norm_nonneg _
      have h6 := mul_le_mul_of_nonneg_left h2 hg0
      have h7 : μ * V ≤ g * (K * Real.sqrt V) := by linarith
      have h8 : μ ^ 2 * V ≤ K ^ 2 * g ^ 2 := by
        rcases h5.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero]
          positivity
        · have h9 := pow_le_pow_left₀ (mul_nonneg hμ.le h5) h7 2
          have h10 : (g * (K * Real.sqrt V)) ^ 2 = K ^ 2 * g ^ 2 * V := by
            rw [mul_pow, mul_pow, Real.sq_sqrt h5]
            ring
          rw [h10] at h9
          refine le_of_mul_le_mul_right ?_ h0
          linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hα.le
      have h10 := mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
      linarith
    have hc : 0 < μ ^ 2 * α := by positivity
    refine summable_of_sum_range_le (c := K ^ 2 * (I.risk (θ 0) - L) / (μ ^ 2 * α)) (fun t => hV _ _) fun n => ?_
    rw [le_div_iff₀ hc]
    have h1 : ∀ n, (∑ t ∈ range n, I.variability (θ t) I.w (O t)) * (μ ^ 2 * α) ≤
        K ^ 2 * (I.risk (θ 0) - I.risk (θ n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, add_mul]
        have := hone n
        linarith
    have h2 := mul_le_mul_of_nonneg_left (hL n) (sq_nonneg K)
    have h3 := h1 n
    linarith

/-- Proposition 634 (Unbalanced weights). `ŵ_xc = w_x v_{s,c}`, `V̂` is the variability with these weights. -/
theorem unbalanced_weights {Θ E X C S Word : Type*} [Fintype X] [Fintype C] [Fintype Word]
    [Nonempty Word] [DecidableEq S] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ClassInterface Θ E X C S Word) {θ u : Θ}
    {O : C → E →L[ℝ] EuclideanSpace ℝ Word} {μ : ℝ} (h : I.AccessibleAffine θ u O μ) {W : X → C → ℝ}
    (hW : W = fun x c => I.ω x * I.ν (I.s x) c) {β K V : ℝ} (hV : V = I.variability θ W O)
    (hβ : β = Real.sqrt (∑ x, ∑ c, (I.w x c - W x c) ^ 2 * ‖I.gap θ x c (I.a θ x)‖ ^ 2 / W x c))
    (hK : 0 < K) (hu : ‖u‖ ≤ K * Real.sqrt V) :
    max (μ * Real.sqrt V - β) 0 / K ≤ ‖gradient I.risk θ‖ := by
  have hWp : ∀ x c, 0 < W x c := fun x c => by
    rw [hW]
    exact mul_pos (I.ω_pos x) (I.ν_pos _ c)
  have hV0 : 0 ≤ V := hV ▸ I.variability_nonneg θ hWp O
  have hβ0 : 0 ≤ β := hβ ▸ Real.sqrt_nonneg _
  obtain ⟨h1, h2⟩ := I.affine_descent h
  rw [← hW, ← hV] at h2
  obtain ⟨hdiff, h3⟩ := I.risk_direction h.realizes
  rw [grad_inner hdiff] at h3
  simp only [h1] at h3
  have hWx : ∀ x c, I.ω x * I.ν (I.s x) c = W x c := fun x c => by rw [hW]
  simp only [hWx] at h2
  obtain ⟨e, he⟩ : ∃ e : X → C → ℝ, ∀ x c, e x c = ∑ k, I.gap θ x c (I.a θ x) k * (O c (I.dev θ x)) k :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← he] at h2 h3
  have h4 : -(β * Real.sqrt V) ≤ ∑ x, ∑ c, (I.w x c - W x c) * e x c := by
    have k1 := weighted_cauchy (κ := X × C) (ν := fun q => W q.1 q.2)
      (x := fun q => |I.w q.1 q.2 - W q.1 q.2| * ‖I.gap θ q.1 q.2 (I.a θ q.1)‖ / W q.1 q.2)
      (y := fun q => ‖O q.2 (I.dev θ q.1)‖) (fun q => (hWp _ _).le) hβ0 (Real.sqrt_nonneg V)
      (by
        rw [hβ, Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun c _ =>
          div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hWp x c).le), Fintype.sum_prod_type]
        refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_)
        show W x c * (|I.w x c - W x c| * ‖I.gap θ x c (I.a θ x)‖ / W x c) ^ 2 = _
        rw [div_pow, mul_pow, sq_abs]
        have := (hWp x c).ne'
        field_simp
        try ring)
      (by
        rw [Real.sq_sqrt hV0, hV, Fintype.sum_prod_type]
        exact le_rfl)
    rw [Fintype.sum_prod_type] at k1
    refine (neg_le_neg k1).trans ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun c _ => ?_
    have k2 : |(I.w x c - W x c) * e x c| ≤
        |I.w x c - W x c| * (‖I.gap θ x c (I.a θ x)‖ * ‖O c (I.dev θ x)‖) := by
      rw [abs_mul, he]
      exact mul_le_mul_of_nonneg_left (pair_abs _ _) (abs_nonneg _)
    have k3 : W x c * (|I.w x c - W x c| * ‖I.gap θ x c (I.a θ x)‖ / W x c * ‖O c (I.dev θ x)‖) =
        |I.w x c - W x c| * (‖I.gap θ x c (I.a θ x)‖ * ‖O c (I.dev θ x)‖) := by
      have := (hWp x c).ne'
      field_simp
      try ring
    show -(W x c * (|I.w x c - W x c| * ‖I.gap θ x c (I.a θ x)‖ / W x c * ‖O c (I.dev θ x)‖)) ≤ _
    rw [k3]
    exact (neg_le_neg k2).trans (neg_abs_le _)
  have h5 : ∑ x, ∑ c, I.w x c * e x c =
      ∑ x, ∑ c, W x c * e x c + ∑ x, ∑ c, (I.w x c - W x c) * e x c := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun c _ => by ring
  have h6 := (abs_le.1 (abs_real_inner_le_norm (gradient I.risk θ) u)).1
  have h7 := mul_le_mul_of_nonneg_left hu (norm_nonneg (gradient I.risk θ))
  have hs := Real.mul_self_sqrt hV0
  have hs0 := Real.sqrt_nonneg V
  rw [div_le_iff₀ hK]
  refine max_le ?_ (mul_nonneg (norm_nonneg _) hK.le)
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_sub]
    exact (neg_nonpos.2 hβ0).trans (mul_nonneg (norm_nonneg _) hK.le)
  · refine le_of_mul_le_mul_right ?_ h0
    have h8 : (μ * Real.sqrt V - β) * Real.sqrt V = μ * V - β * Real.sqrt V := by
      rw [sub_mul, mul_assoc, hs]
    rw [h8]
    linarith

/-- Proposition 635 (Nonlinear reader).

`I.reader θ c` is the reader `ℓ_c`, twice continuously differentiable, with a differential centered over the
vocabulary. The bounds are required on the admissible segments from the average of a class to its
representations: `σ` for the weighted differential, `μ` for the softmax, `B s` and `M s` for the errors of the
prediction and for the second derivatives. -/
theorem nonlinear_reader {Θ E X C S Word : Type*} [Fintype X] [Fintype C] [Fintype Word]
    [Nonempty Word] [DecidableEq S] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ClassInterface Θ E X C S Word)
    (hw : ∀ x c, I.w x c = I.ω x * I.ν (I.s x) c) {θ u : Θ} (hr : I.Realizes θ u)
    (hC : ∀ c, ContDiff ℝ 2 (I.reader θ c)) (h0 : ∀ c y e, ∑ k, (fderiv ℝ (I.reader θ c) y e) k = 0)
    {σ μ γ : ℝ} {B M : S → ℝ} (hμ : 0 < μ) (hB : ∀ s, 0 ≤ B s) (hM : ∀ s, 0 ≤ M s)
    (hσ : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e, σ ^ 2 * ‖e‖ ^ 2 ≤
      ∑ c, I.ν (I.s x) c * ‖fderiv ℝ (I.reader θ c) (I.segment θ x t) e‖ ^ 2)
    (hcurv : ∀ x c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Word → ℝ, ∑ k, v k = 0 →
      μ * ∑ k, v k ^ 2 ≤ Ch5.logsumexpHessian (I.reader θ c (I.segment θ x t)) v)
    (hBs : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ c, I.ν (I.s x) c * ‖I.gap θ x c (I.segment θ x t)‖ ^ 2 ≤ B (I.s x) ^ 2)
    (hMs : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ c, I.ν (I.s x) c * ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t)‖ ^ 2 ≤ M (I.s x) ^ 2)
    (hγ : ∀ x, γ ≤ μ * σ ^ 2 - B (I.s x) * M (I.s x)) :
    fderiv ℝ I.risk θ u ≤ -γ * ∑ x, I.ω x * ‖I.dev θ x‖ ^ 2 := by
  have h1 := I.class_descent (θ := θ) hC (fun x => γ * ‖I.dev θ x‖ ^ 2) fun x t ht => by
    obtain ⟨y, hy⟩ : ∃ y, y = I.segment θ x t := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = I.dev θ x := ⟨_, rfl⟩
    have k1 := hσ x t ht v
    have k2 := weighted_cauchy (ν := fun c => I.ν (I.s x) c) (fun c => (I.ν_pos _ c).le) (hB (I.s x))
      (hM (I.s x)) (hBs x t ht) (hMs x t ht)
    rw [← hy] at k1 k2 ⊢
    rw [← hv]
    have k3 : ∀ c, μ * ‖fderiv ℝ (I.reader θ c) y v‖ ^ 2 - ‖I.gap θ x c y‖ *
        ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖ * ‖v‖ ^ 2 ≤
        Ch5.logsumexpHessian (I.reader θ c y) (fderiv ℝ (I.reader θ c) y v) +
          ∑ k, I.gap θ x c y k * (fderiv ℝ (fderiv ℝ (I.reader θ c)) y v v) k := by
      intro c
      have k4 := hcurv x c t ht (fderiv ℝ (I.reader θ c) y v) (h0 c y v)
      rw [← hy, ← Ch5.euc_norm_sq] at k4
      have k5 := (abs_le.1 (pair_abs (I.gap θ x c y) (fderiv ℝ (fderiv ℝ (I.reader θ c)) y v v))).1
      have k6 : ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y v v‖ ≤
          ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖ * ‖v‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm₂ _ v v
      have k7 := mul_le_mul_of_nonneg_left k6 (norm_nonneg (I.gap θ x c y))
      have k8 : ‖I.gap θ x c y‖ * (‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖ * ‖v‖ * ‖v‖) =
          ‖I.gap θ x c y‖ * ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖ * ‖v‖ ^ 2 := by ring
      linarith
    refine le_trans ?_ (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (k3 c) (I.ν_pos (I.s x) c).le)
    have k4 : ∑ c, I.ν (I.s x) c * (μ * ‖fderiv ℝ (I.reader θ c) y v‖ ^ 2 - ‖I.gap θ x c y‖ *
        ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖ * ‖v‖ ^ 2) =
        μ * ∑ c, I.ν (I.s x) c * ‖fderiv ℝ (I.reader θ c) y v‖ ^ 2 -
          (∑ c, I.ν (I.s x) c * (‖I.gap θ x c y‖ * ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖)) * ‖v‖ ^ 2 := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [k4]
    have k5 := mul_le_mul_of_nonneg_left k1 hμ.le
    have k6 : (∑ c, I.ν (I.s x) c * (‖I.gap θ x c y‖ * ‖fderiv ℝ (fderiv ℝ (I.reader θ c)) y‖)) * ‖v‖ ^ 2 ≤
        B (I.s x) * M (I.s x) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg ‖v‖)
    have k7 := mul_le_mul_of_nonneg_right (hγ x) (sq_nonneg ‖v‖)
    show γ * ‖I.dev θ x‖ ^ 2 ≤ _
    rw [← hv]
    linarith
  rw [(I.risk_direction hr).2]
  have h2 : ∑ x, I.ω x * (γ * ‖I.dev θ x‖ ^ 2) = γ * ∑ x, I.ω x * ‖I.dev θ x‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h2] at h1
  simp only [hw]
  rw [neg_mul]
  exact neg_le_neg h1

end
end LTIntRelease.LTInt.Ch6
