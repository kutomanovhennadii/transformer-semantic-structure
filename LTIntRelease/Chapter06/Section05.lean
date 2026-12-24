/- Chapter 6, Section 6.5 of the paper: "What Is Read from the Record and What Is Recognized Anew". The
statements in the order of the paper; the definitions are in `Section05/Definitions.lean`, the auxiliary
lemmas in `Section05/Lemmas.lean`. -/
import LTIntRelease.Chapter06.Section04
import LTIntRelease.Chapter06.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v

/-- Lemma 619 (Sign of participation).

`cont` is the composition of the computation from the early boundary with the state `Z` to the observed
group; `a_O`, `ρ_O(∅)` and `j_O` are the size of the natural difference, the repeated recognition after the
deletion of the record and the participation of the record. Item 1: `j_O ≥ a_O - ρ_O(∅)` for `a_O > 0`.
Items 2 and 3: for the output `Y` and the target `F_*(x, c) = f(S(x), c)`, if `ε + ρ_Y(∅) < a_*`, then the
participation is positive; if `ε + 2 ρ_Y(∅) < a_*`, then `j_Y > a/2`. -/
theorem sign_of_participation {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    (D : Contrasts X C S₀) {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵] (Z : X → 𝒵) {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (cont : C → 𝒵 → E) (f : S₀ → C → E) :
    (0 < D.size (D.response cont Z) →
      D.size (D.response cont Z) - D.rho (D.response cont Z) none ≤
        D.participation (D.response cont Z)) ∧
    (D.tnorm (D.natural (D.response cont Z) - D.target f) + D.rho (D.response cont Z) none <
        D.tnorm (D.Q (D.target f)) → 0 < D.participation (D.response cont Z)) ∧
    (D.tnorm (D.natural (D.response cont Z) - D.target f) + 2 * D.rho (D.response cont Z) none <
        D.tnorm (D.Q (D.target f)) →
      D.size (D.response cont Z) / 2 < D.participation (D.response cont Z)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = D.response cont Z := ⟨_, rfl⟩
  rw [← hW]
  have h1 := D.size_ge_target W f
  have h2 := D.rho_nonneg W none
  refine ⟨D.participation_ge W, fun h => ?_, fun h => ?_⟩
  · have h3 := D.participation_ge W (by linarith)
    linarith
  · have h3 := D.participation_ge W (by linarith)
    linarith

/-- Lemma 620 (Bypass).

Let no path lead from the group `A` of the early boundary `B` to the port `k`. Item 1: the repeated
recognition in this port is `‖Q P‖` for every record, where `P` is the natural table of the port. Item 2:
the response of the port to the record has zero projection. Item 3: for a complete live boundary `O` the sum
of `‖Q P‖²` over its ports without a path from `A` is at most `ρ_O(t)²` for every `t`. -/
theorem bypass {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] {D : Contrasts X C S₀}
    {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {G : EventGraph n V} (B : EarlyBoundary D G) :
    (∀ k, ¬ G.Path B.A k →
      (∀ t, D.rho (D.response (B.continuation k) B.state) t =
        D.tnorm (D.Q fun x c => B.continuation k c (B.state x))) ∧
      D.Q (D.valueTable (D.response (B.continuation k) B.state)) = 0) ∧
    open Classical in ∀ (O : Finset (Fin n)) (t : Option S₀),
      ∑ k ∈ O.filter (fun k => ¬ G.Path B.A k),
        D.tnorm (D.Q fun x c => B.continuation k c (B.state x)) ^ 2 ≤
      D.rho (D.response (B.groupContinuation O) B.state) t ^ 2 := by
  classical
  have h1 : ∀ k, ¬ G.Path B.A k → ∀ t, D.response (B.continuation k) B.state t =
      fun x c => B.continuation k c (B.state x) := by
    intro k hk t
    funext x c
    exact B.bypass_value t x c k hk
  refine ⟨fun k hk => ⟨fun t => ?_, ?_⟩, fun O t => ?_⟩
  · unfold Contrasts.rho
    rw [h1 k hk t]
  · have h2 : D.valueTable (D.response (B.continuation k) B.state) =
        fun _ c => D.mean fun x => B.continuation k c (B.state x) := by
      funext x c
      show D.mean (fun y => D.response (B.continuation k) B.state (some (D.S x)) y c) = _
      rw [h1 k hk]
    rw [h2]
    exact D.Q_context _
  · have h2 : D.rho (D.response (B.groupContinuation O) B.state) t ^ 2 =
        ∑ k : O, D.tnorm (D.Q fun x c => D.response (B.continuation k) B.state t x c) ^ 2 :=
      D.group_size (V := fun k : O => V k) (D.response (B.groupContinuation O) B.state t)
    rw [h2, sum_coe_sort O fun k =>
      D.tnorm (D.Q fun x c => D.response (B.continuation k) B.state t x c) ^ 2]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => ¬ G.Path B.A k) O)
      fun k _ _ => sq_nonneg _)
    refine sum_congr rfl fun k hk => ?_
    rw [h1 k (mem_filter.1 hk).2 t]

/-- Theorem 621 (Decomposition and test by substitution).

`cont` is the composition of the computation from the early boundary with the state `Z` to the group; in
items 3 to 5 the group is the output `Y`, `F_*(x, c) = f(S(x), c)` is the target and `ε = ‖Y - F_*‖`.
Item 1: `‖Q O - Q 𝒱̃_O‖ ≤ ρ̂_O`. Item 2: for `a_O > 0` the participation is at least `a_O - ρ_O(∅)`, and
`a_O^val ≥ j_O^val ≥ a_O - ρ̂_O`. Item 3: the response to the record reproduces the change of the table of
the language with the error at most `ρ̂_Y + ε`. Item 4: `ρ̄_Y ≤ ε^swap ≤ √(ρ̄_Y² + (ρ̂_Y + ε)²)`. Item 5: if
the changes of the target for two classes differ by more than `δ_s + δ_{s'}`, then the responses to their
records are distinct, and so are the records. -/
theorem decomposition_and_test {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    (D : Contrasts X C S₀) {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵] (Z : X → 𝒵) {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (cont : C → 𝒵 → E) (f : S₀ → C → E)
    {W : Option S₀ → X → C → E} (hW : W = D.response cont Z) :
    D.tnorm (D.Q (D.natural W) - D.Q (D.valueTable W)) ≤ D.rhoHat W ∧
    (0 < D.size W → D.size W - D.rho W none ≤ D.participation W ∧
      D.valueParticipation W ≤ D.valueSize W ∧ D.size W - D.rhoHat W ≤ D.valueParticipation W) ∧
    Real.sqrt (∑ s, D.mass s * D.cnorm (D.PC fun c => D.valueResponse W (some s) c - f s c) ^ 2) ≤
      D.rhoHat W + D.tnorm (D.natural W - D.target f) ∧
    (D.rhoBar W ≤ D.swapError W f ∧ D.swapError W f ≤
      Real.sqrt (D.rhoBar W ^ 2 + (D.rhoHat W + D.tnorm (D.natural W - D.target f)) ^ 2)) ∧
    ∀ s s', D.meanError W f s + D.meanError W f s' < D.cnorm (D.PC fun c => f s c - f s' c) →
      D.valueResponse W (some s) ≠ D.valueResponse W (some s') ∧
        D.record Z (some s) ≠ D.record Z (some s') := by
  have hbar : D.rhoBar W ^ 2 = ∑ s, D.mass s * D.rho W (some s) ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun s _ => mul_nonneg (D.mass_pos s).le (sq_nonneg _))
  have hb : 0 ≤ ∑ s, D.mass s * D.cnorm (D.valueDev W f s) ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (D.mass_pos s).le (sq_nonneg _)
  have h3 := D.value_error_le W f
  have hswap0 : 0 ≤ D.swapError W f := Real.sqrt_nonneg _
  refine ⟨D.natural_sub_value W, fun ha => ⟨D.participation_ge W ha, D.value_participation W ha⟩, h3,
    ⟨?_, ?_⟩, fun s s' h => ?_⟩
  · refine price_le_of_sq_le hswap0 ?_
    rw [hbar, D.swap_sq W f]
    linarith
  · refine Real.le_sqrt_of_sq_le ?_
    rw [hbar, D.swap_sq W f]
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt hb] at h4
    linarith
  · have hne : D.valueResponse W (some s) ≠ D.valueResponse W (some s') := by
      intro heq
      have h4 : (D.PC fun c => f s c - f s' c) =
          fun c => D.valueDev W f s' c + -D.valueDev W f s c := by
        funext c
        unfold Contrasts.valueDev
        rw [D.PC_sub, D.PC_sub, D.PC_sub]
        have h5 : D.PC (fun c => D.valueResponse W (some s) c) c =
            D.PC (fun c => D.valueResponse W (some s') c) c := by rw [heq]
        rw [h5]
        abel
      have h6 := D.cnorm_add_le (D.valueDev W f s') fun c => -D.valueDev W f s c
      rw [D.cnorm_neg, ← h4] at h6
      have h7 := D.valueDev_le W f s
      have h8 := D.valueDev_le W f s'
      linarith
    refine ⟨hne, fun hj => hne ?_⟩
    funext c
    show D.mean (fun x => W (some s) x c) = D.mean fun x => W (some s') x c
    congr 1
    funext x
    rw [hW]
    show cont c (D.substituted Z (some s) x) = cont c (D.substituted Z (some s') x)
    unfold Contrasts.substituted
    rw [hj]

end
end LTIntRelease.LTInt.Ch6
