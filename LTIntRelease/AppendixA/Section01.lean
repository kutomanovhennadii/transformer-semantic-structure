/- Section A.1 (Finite interpolation): Lemmas 805-808, the steps of the proof of the theorem on finite
interpolation. -/
import LTIntRelease.AppendixA.Section01.Lemmas

namespace LTIntRelease.LTInt.AppA
open Finset Ch1
noncomputable section

/-! ### Lemma 805. Uniform composition -/

/-- Lemma 805 (Uniform composition). `P ℓ` are the reference operations, `G ℓ` the decoded realized operations, `x` the
reference and `y` the actual trajectory; the norm is `‖·‖_max` (Definition 94), and the cube of radius `R` is the ball
of this norm. The constants are chosen before the length `n`, so the estimate is uniform in it. -/
theorem uniform_composition {D L : ℕ} (P G : ℕ → ReferenceOperation D) (K : ℕ → ℝ) (R R₀ δ e₀ : ℝ)
    (hK : ∀ l, 0 ≤ K l)
    (hP : ∀ l < L, ∀ n, ∀ u v : WorkingSequence n D, workingNorm u ≤ R → workingNorm v ≤ R →
      workingNorm (P l n u - P l n v) ≤ K l * workingNorm (u - v))
    (hG : ∀ l < L, ∀ n, ∀ v : WorkingSequence n D, workingNorm v ≤ R → workingNorm (G l n v - P l n v) ≤ δ)
    (hsmall : ∀ l ≤ L, δ * localMultiplier K l + e₀ * initialMultiplier K l < R - R₀) :
    ∀ n, ∀ x y : ℕ → WorkingSequence n D, (∀ l ≤ L, workingNorm (x l) ≤ R₀) → (∀ l < L, x (l + 1) = P l n (x l)) →
      (∀ l < L, y (l + 1) = G l n (y l)) → workingNorm (y 0 - x 0) ≤ e₀ →
      ∀ l ≤ L, workingNorm (y l - x l) ≤ δ * localMultiplier K l + e₀ * initialMultiplier K l := by
  intro n x y hx hxs hys h0 l
  have hcube : ∀ l ≤ L, workingNorm (y l - x l) ≤ δ * localMultiplier K l + e₀ * initialMultiplier K l →
      workingNorm (y l) ≤ R := by
    intro l hl h
    have h1 : workingNorm (y l) ≤ workingNorm (y l - x l) + workingNorm (x l) := by
      show ‖y l‖ ≤ ‖y l - x l‖ + ‖x l‖
      simpa using norm_add_le (y l - x l) (x l)
    linarith [hx l hl, hsmall l hl]
  induction l with
  | zero =>
    intro _
    show workingNorm (y 0 - x 0) ≤ δ * 0 + e₀ * 1
    linarith
  | succ l ih =>
    intro hl
    have h1 := ih (by omega)
    have hy := hcube l (by omega) h1
    have hR : workingNorm (x l) ≤ R := by
      have h2 := hsmall l (by omega)
      have h3 : 0 ≤ workingNorm (y l - x l) := norm_nonneg _
      linarith [hx l (by omega)]
    rw [hys l hl, hxs l hl]
    have h2 : workingNorm (G l n (y l) - P l n (x l)) ≤
        workingNorm (G l n (y l) - P l n (y l)) + workingNorm (P l n (y l) - P l n (x l)) := by
      show ‖_‖ ≤ ‖_‖ + ‖_‖
      simpa using norm_add_le (G l n (y l) - P l n (y l)) (P l n (y l) - P l n (x l))
    have h3 := hG l hl n (y l) hy
    have h4 := (hP l hl n (y l) (x l) hy hR).trans (mul_le_mul_of_nonneg_left h1 (hK l))
    show workingNorm (G l n (y l) - P l n (x l)) ≤
      δ * (1 + K l * localMultiplier K l) + e₀ * (K l * initialMultiplier K l)
    linarith

/-! ### Lemma 806. Finite position-token selectors -/

open Classical in
/-- Lemma 806 (Finite position-token selectors). `s` is the sequence of tokens, BOS is `none`; the selectors are read
at the positions `1 ≤ j ≤ k`, so the index `j : Fin k` stands for the position `j + 1`. In the second part `p` is the
coordinate of the mean of the BOS indicator, `t a` the coordinate of the indicator of the token `a`, `out` the
coordinates for the results; the operation is the local update C2 of Definition 95 with `3kq` scalar elements. -/
theorem finite_position_token_selectors {A : Type*} [Fintype A] :
    (∀ (s : ℕ → Option A) (j : ℕ) (a : A) (i : ℕ),
      selectorValue s j a i = if i = j ∧ s i = some a then 1 else 0) ∧
    ∀ {D k : ℕ} (p : Fin D) (t : A → Fin D) (out : Fin k × A → Fin D), Function.Injective out →
      ∃ (h : Fin (3 * k * Fintype.card A) → (WorkingState D →ᵃ[ℝ] ℝ))
        (cvec : Fin (3 * k * Fintype.card A) → WorkingState D),
        ∀ (n : ℕ) (u : WorkingSequence n D) (i : Fin n) (j : Fin k) (a : A),
          localUpdate (univ.image out) h cvec n u i (out (j, a)) =
            u i (out (j, a)) + selector (j + 1) (u i p + 2 * u i (t a)) := by
  refine ⟨selectorValue_eq, fun {D k} p t out hout => ?_⟩
  have hcard : Fintype.card ((Fin k × A) × Fin 3) = 3 * k * Fintype.card A := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  let e : (Fin k × A) × Fin 3 ≃ Fin (3 * k * Fintype.card A) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun m => argumentForm p (t (e.symm m).1.2) (hingeShift ((e.symm m).1.1 + 1) (e.symm m).2),
    fun m c => if c = out (e.symm m).1 then hingeWeight ((e.symm m).1.1 + 1) (e.symm m).2 else 0,
    fun n u i j a => ?_⟩
  show (if out (j, a) ∈ univ.image out then _ else _) = _
  rw [if_pos (mem_image_of_mem _ (mem_univ _))]
  refine congrArg (u i (out (j, a)) + ·) ?_
  rw [← sum_hinges]
  have h1 : (∑ m : Fin (3 * k * Fintype.card A),
      (if out (j, a) = out (e.symm m).1 then hingeWeight ((e.symm m).1.1 + 1) (e.symm m).2 else 0) *
        max (u i p + 2 * u i (t (e.symm m).1.2) + hingeShift ((e.symm m).1.1 + 1) (e.symm m).2) 0) =
      ∑ z : (Fin k × A) × Fin 3, (if out (j, a) = out z.1 then hingeWeight (z.1.1 + 1) z.2 else 0) *
        max (u i p + 2 * u i (t z.1.2) + hingeShift (z.1.1 + 1) z.2) 0 :=
    Equiv.sum_comp e.symm fun z : (Fin k × A) × Fin 3 =>
      (if out (j, a) = out z.1 then hingeWeight (z.1.1 + 1) z.2 else 0) *
        max (u i p + 2 * u i (t z.1.2) + hingeShift (z.1.1 + 1) z.2) 0
  refine h1.trans ?_
  rw [Fintype.sum_prod_type, sum_eq_single (j, a)]
  · refine sum_congr rfl fun m _ => ?_
    show (if out (j, a) = out (j, a) then _ else _) * _ = _
    rw [if_pos rfl]
  · intro z _ hz
    refine sum_eq_zero fun m _ => ?_
    show (if out (j, a) = out z then _ else _) * _ = _
    rw [if_neg fun h => hz (hout h).symm, zero_mul]
  · exact fun h => (h (mem_univ _)).elim

/-! ### Lemma 807. Separation of a finite domain -/

/-- Lemma 807 (Separation of a finite domain). The code is the mean of the selectors of Lemma 806 at the last position
of the word; the first item is formula for the code. -/
theorem separation_of_a_finite_domain {A : Type} [DecidableEq A] (k : ℕ) :
    (∀ (w : List A) (j : Fin k) (a : A),
      prefixCode k w j a = if w[(j : ℕ)]? = some a then 1 / ((w.length : ℝ) + 1) else 0) ∧
    ∀ w w' : List A, w.length ≤ k → w'.length ≤ k → w ≠ w' →
      -- the gap of the codes in the maximum norm
      (∃ (j : Fin k) (a : A), 1 / ((k : ℝ) + 1) ≤ |prefixCode k w j a - prefixCode k w' j a|) ∧
      -- the codes are different
      prefixCode k w ≠ prefixCode k w' ∧
      -- the codes computed with an error are different
      ∀ ξ : ℝ, ξ < 1 / (2 * ((k : ℝ) + 1)) → ∀ b b' : Fin k → A → ℝ, (∀ j a, |b j a - prefixCode k w j a| ≤ ξ) →
        (∀ j a, |b' j a - prefixCode k w' j a| ≤ ξ) → b ≠ b' := by
  have h0 : ∀ (w : List A) (j : Fin k) (a : A), prefixCode k w j a = LTabs.A11.wordCode k w j a := by
    intro w j a
    rw [prefixCode_eq]
    unfold LTabs.A11.wordCode
    by_cases h : w[(j : ℕ)]? = some a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  refine ⟨fun w j a => ?_, fun w w' hw hw' hne => ⟨?_, fun he => ?_, fun ξ hξ b b' hb hb' => ?_⟩⟩
  · rw [prefixCode_eq]
    by_cases h : w[(j : ℕ)]? = some a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · obtain ⟨j, a, h⟩ := LTabs.A11.code_separated k w w' hw hw' hne
    exact ⟨j, a, by rw [h0, h0]; exact h⟩
  · exact hne (LTabs.A11.code_injective k w w' hw hw' fun j a => by rw [← h0, ← h0, he])
  · refine LTabs.A11.approximate_code_separated k w w' hw hw' hne b b' ξ ?_ (fun j a => ?_) fun j a => ?_
    · have h1 : 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by
        field_simp
      linarith
    · rw [← h0]
      exact hb j a
    · rw [← h0]
      exact hb' j a

/-! ### Lemma 808. Scalar separation of a finite set -/

/-- Lemma 808 (Scalar separation of a finite set). `e` numbers the `p = kq` coordinates of the code. -/
theorem scalar_separation_of_a_finite_set {A : Type} [Fintype A] [DecidableEq A] (k : ℕ) (P : Finset (List A))
    (hP : ∀ w ∈ P, w.length ≤ k) (e : Fin (k * Fintype.card A) ≃ Fin k × A) :
    ∃ t : ℕ, t ≤ (k * Fintype.card A - 1) * (#P * (#P - 1) / 2) ∧
      Set.InjOn (fun w => ∑ h : Fin (k * Fintype.card A), (t : ℝ) ^ (h : ℕ) * prefixCode k w (e h).1 (e h).2) (P : Set (List A)) := by
  let code : List A → LTabs.A11.Work (k * Fintype.card A) := fun w h => prefixCode k w (e h).1 (e h).2
  have hcode : ∀ w ∈ P, ∀ w' ∈ P, code w = code w' → w = w' := by
    intro w hw w' hw' h
    refine Classical.byContradiction fun hne => ?_
    refine ((separation_of_a_finite_domain k).2 w w' (hP w hw) (hP w' hw') hne).2.1 ?_
    funext j a
    have h1 := congrFun h (e.symm (j, a))
    have h2 : e (e.symm (j, a)) = (j, a) := e.apply_symm_apply _
    simp only [code, h2] at h1
    exact h1
  let f : Fin #P ≃ P := P.equivFin.symm
  obtain ⟨t, ht, hinj⟩ := LTabs.A11.bounded_projection (fun i => code (f i)) fun i j h =>
    f.injective (Subtype.ext (hcode _ (f i).2 _ (f j).2 h))
  refine ⟨t, ht, fun w hw w' hw' h => ?_⟩
  have h1 := @hinj (f.symm ⟨w, hw⟩) (f.symm ⟨w', hw'⟩) (by
    show LTabs.A11.linearProjection (t : ℝ) (code (f (f.symm ⟨w, hw⟩))) =
      LTabs.A11.linearProjection (t : ℝ) (code (f (f.symm ⟨w', hw'⟩)))
    rw [f.apply_symm_apply, f.apply_symm_apply]
    exact h)
  exact congrArg Subtype.val (f.symm.injective h1)

end
end LTIntRelease.LTInt.AppA
