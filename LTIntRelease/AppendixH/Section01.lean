/- Section H.1 (Selection in the twelve families of operator invariants): Lemma 846. -/
import LTIntRelease.AppendixH.Section01.Lemmas

namespace LTIntRelease.LTInt.AppH
open Finset Matrix

/-! ### Helper lemmas -/

/-! ### Lemma 846. Algebraic selection formulas -/

/-- Lemma 846 (Algebraic selection formulas). `R` is the read and `P` the signature on the domain `D`. Items: a
classifier is accessible exactly when it is constant on the pairs with equal reads (`K_R`), and invariant exactly when
it is constant on the pairs with equal signatures (`K_P`); the criterion for a linear form; the criterion for a
quadratic function; the classes of the relative space `W/U` with a suitable representative and their dimension
(`W/U` is the image of `W` in `V/U`). -/
theorem algebraic_selection_formulas :
    (∀ {D ρ π 𝒴 : Type} [Nonempty 𝒴] (R : D → ρ) (P : D → π) (f : D → 𝒴),
      ((∃ φ : ρ → 𝒴, ∀ x, f x = φ (R x)) ↔ ∀ x y, R x = R y → f x = f y) ∧
      ((∃ φ : π → 𝒴, ∀ x, f x = φ (P x)) ↔ ∀ x y, P x = P y → f x = f y)) ∧
    (∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) (l : n → ℝ),
      (∃ φ : (m → ℝ) → ℝ, ∀ v, l ⬝ᵥ v = φ (B *ᵥ v)) ↔ l ∈ Submodule.span ℝ (Set.range fun i => B i)) ∧
    (∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) (M : Matrix n n ℝ)
      (b : n → ℝ) (c : ℝ), M.IsSymm →
      ((∀ v w, B *ᵥ v = B *ᵥ w → v ⬝ᵥ M *ᵥ v + b ⬝ᵥ v + c = w ⬝ᵥ M *ᵥ w + b ⬝ᵥ w + c) ↔
        (∀ h, B *ᵥ h = 0 → M *ᵥ h = 0) ∧ b ∈ Submodule.span ℝ (Set.range fun i => B i))) ∧
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U W D₀ : Submodule ℝ V), U ≤ W →
      (∀ q, (∃ w ∈ W, w ∈ D₀ ∧ U.mkQ w = q) ↔ q ∈ (W ⊓ D₀ ⊔ U).map U.mkQ) ∧
      Module.finrank ℝ ((W ⊓ D₀ ⊔ U).map U.mkQ) + Module.finrank ℝ (U ⊓ D₀ : Submodule ℝ V) =
        Module.finrank ℝ (W ⊓ D₀ : Submodule ℝ V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D ρ π 𝒴 _ R P f
    have h1 : ∀ {σ : Type} (T : D → σ), (∃ φ : σ → 𝒴, ∀ x, f x = φ (T x)) ↔ ∀ x y, T x = T y → f x = f y := by
      intro σ T
      constructor
      · rintro ⟨φ, hφ⟩ x y h
        rw [hφ, hφ, h]
      · intro h
        classical
        refine ⟨fun r => if hr : ∃ x, T x = r then f hr.choose else Classical.arbitrary 𝒴, fun x => ?_⟩
        have hr : ∃ y, T y = T x := ⟨x, rfl⟩
        show f x = if hr : ∃ y, T y = T x then f hr.choose else _
        rw [dif_pos hr]
        exact h _ _ hr.choose_spec.symm
    exact ⟨h1 R, h1 P⟩
  · intro m n _ _ _ _ B l
    rw [mem_row_iff]
    constructor
    · rintro ⟨φ, hφ⟩ h hh
      have h1 := hφ h
      rw [hh, ← mulVec_zero B, ← hφ, dotProduct_zero] at h1
      exact h1
    · intro h
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((mem_row_iff B l).2 h)
      refine ⟨fun y => ∑ i, c i * y i, fun v => ?_⟩
      rw [← hc, sum_dot]
      exact sum_congr rfl fun i _ => smul_dotProduct _ _ _
  · intro m n _ _ _ _ B M b c hM
    rw [mem_row_iff]
    constructor
    · intro h
      have h1 : ∀ k, B *ᵥ k = 0 → ∀ v, 2 * (v ⬝ᵥ M *ᵥ k) + k ⬝ᵥ M *ᵥ k + b ⬝ᵥ k = 0 := by
        intro k hk v
        have h2 := h (v + k) v (by rw [mulVec_add, hk, add_zero])
        rw [quadratic_shift hM] at h2
        linarith
      have h2 : ∀ k, B *ᵥ k = 0 → M *ᵥ k = 0 := by
        intro k hk
        refine dotProduct_self_eq_zero.1 ?_
        have h3 := h1 k hk 0
        have h4 := h1 k hk (M *ᵥ k)
        rw [zero_dotProduct] at h3
        linarith
      refine ⟨h2, fun k hk => ?_⟩
      have h3 := h1 k hk 0
      rw [h2 k hk, dotProduct_zero, dotProduct_zero] at h3
      linarith
    · rintro ⟨h1, h2⟩ v w hvw
      have hk : B *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
      have h3 := quadratic_shift hM b w (v - w)
      rw [h1 _ hk, h2 _ hk, dotProduct_zero, dotProduct_zero, add_sub_cancel] at h3
      linarith
  · intro V _ _ _ U W D₀ hUW
    have h1 : (W ⊓ D₀ ⊔ U).map U.mkQ = (W ⊓ D₀).map U.mkQ := by
      have h2 : U.map U.mkQ = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨u, hu, rfl⟩
        exact (Submodule.mem_bot ℝ).2 ((Submodule.Quotient.mk_eq_zero U).2 hu)
      rw [Submodule.map_sup, h2, sup_bot_eq]
    rw [h1]
    constructor
    · intro q
      constructor
      · rintro ⟨w, hw, hw', rfl⟩
        exact ⟨w, ⟨hw, hw'⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw.1, hw.2, rfl⟩
    · let g : (W ⊓ D₀ : Submodule ℝ V) →ₗ[ℝ] V ⧸ U := U.mkQ.comp (W ⊓ D₀).subtype
      have h2 : LinearMap.range g = (W ⊓ D₀).map U.mkQ := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have h3 : LinearMap.ker g = (U ⊓ D₀).comap (W ⊓ D₀).subtype := by
        ext x
        have h4 : x ∈ LinearMap.ker g ↔ (x : V) ∈ U := by
          rw [LinearMap.mem_ker]
          exact Submodule.Quotient.mk_eq_zero U
        rw [h4]
        exact ⟨fun h => ⟨h, x.2.2⟩, fun h => h.1⟩
      have h5 := g.finrank_range_add_finrank_ker
      rw [h2, h3, (Submodule.comapSubtypeEquivOfLe (inf_le_inf_right D₀ hUW)).finrank_eq] at h5
      exact h5

end LTIntRelease.LTInt.AppH
