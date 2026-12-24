/- Section G.4 (Rank, Directional Effect and Joint Law): the loads of Proposition 834 and helper lemmas. -/
import LTIntRelease.Chapter06.Section04.Lemmas.Contrasts
import LTIntRelease.Chapter06.Section05.Definitions
import LTIntRelease.Chapter06.Core.LegacyFunctionalPatternBounds

namespace LTIntRelease.LTInt.AppG
open Finset Ch6
noncomputable section
universe u v w

/-! ### The projection `Q` is self-adjoint and idempotent -/

section Projection
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

theorem kU_weight (x y : X) : D.μ x * D.kU x y = D.μ y * D.kU y x := by
  classical
  unfold Contrasts.kU Contrasts.aC
  by_cases h : D.S y = D.S x
  · rw [if_pos h, if_pos h.symm, h]
    ring
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    ring

theorem kC_weight (c c' : C) : D.ν c * D.kC c c' = D.ν c' * D.kC c' c := by
  classical
  unfold Contrasts.kC
  by_cases h : c' = c
  · rw [h]
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    ring

section Adjoint
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Q_adjoint (A Z : X → C → E) : tableInner D.μ D.ν (D.Q A) Z = tableInner D.μ D.ν A (D.Q Z) := by
  have hQ : ∀ (T : X → C → E) x c, D.Q T x c = ∑ p : X × C, (D.kU x p.1 * D.kC c p.2) • T p.1 p.2 := by
    intro T x c
    rw [Fintype.sum_prod_type]
    exact D.project_eq .Q T x c
  have h1 : tableInner D.μ D.ν (D.Q A) Z = ∑ q : X × C, ∑ p : X × C,
      D.μ q.1 * D.ν q.2 * (D.kU q.1 p.1 * D.kC q.2 p.2) * inner (𝕜 := ℝ) (A p.1 p.2) (Z q.1 q.2) := by
    unfold tableInner
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_
    rw [hQ, sum_inner, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [real_inner_smul_left]
    ring
  have h2 : tableInner D.μ D.ν A (D.Q Z) = ∑ p : X × C, ∑ q : X × C,
      D.μ p.1 * D.ν p.2 * (D.kU p.1 q.1 * D.kC p.2 q.2) * inner (𝕜 := ℝ) (A p.1 p.2) (Z q.1 q.2) := by
    unfold tableInner
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_
    rw [hQ, inner_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [real_inner_smul_right]
    ring
  rw [h1, h2, sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have h3 := kU_weight D q.1 p.1
  have h4 := kC_weight D q.2 p.2
  have h5 : D.μ q.1 * D.ν q.2 * (D.kU q.1 p.1 * D.kC q.2 p.2) =
      D.μ p.1 * D.ν p.2 * (D.kU p.1 q.1 * D.kC p.2 q.2) := by
    calc _ = (D.μ q.1 * D.kU q.1 p.1) * (D.ν q.2 * D.kC q.2 p.2) := by ring
      _ = (D.μ p.1 * D.kU p.1 q.1) * (D.ν p.2 * D.kC p.2 q.2) := by rw [h3, h4]
      _ = _ := by ring
  rw [h5]

end Adjoint

variable {E : Type v} [AddCommGroup E] [Module ℝ E]

theorem PU_idem (g : X → E) : D.PU (D.PU g) = D.PU g := by
  have h1 : ∀ s, D.classMean (D.PU g) s = D.classMean g s - D.mean g :=
    fun s => D.classMean_class (fun s => D.classMean g s - D.mean g) s
  have h2 : D.mean (fun x => D.classMean g (D.S x)) = D.mean g := by
    rw [D.mean_eq_classes g, D.mean_eq_classes fun x => D.classMean g (D.S x)]
    exact sum_congr rfl fun s _ => by rw [D.classMean_class (fun s => D.classMean g s) s]
  have h3 : D.mean (D.PU g) = 0 := by
    have h4 := D.mean_sub (fun x => D.classMean g (D.S x)) fun _ => D.mean g
    rw [h2, D.mean_const, sub_self] at h4
    exact h4
  funext x
  show D.classMean (D.PU g) (D.S x) - D.mean (D.PU g) = D.PU g x
  rw [h1, h3, sub_zero]
  rfl

theorem PC_idem (h : C → E) : D.PC (D.PC h) = D.PC h := by
  have h1 : ∑ c', D.ν c' • D.PC h c' = 0 := by
    show ∑ c', D.ν c' • (h c' - ∑ c'', D.ν c'' • h c'') = 0
    simp only [smul_sub, sum_sub_distrib]
    rw [← sum_smul, D.ν_sum, one_smul, sub_self]
  funext c
  show D.PC h c - ∑ c', D.ν c' • D.PC h c' = D.PC h c
  rw [h1, sub_zero]

theorem Q_idem (Z : X → C → E) : D.Q (D.Q Z) = D.Q Z := by
  have h1 : ∀ y, D.PC (D.Q Z y) = D.Q Z y := by
    intro y
    have h2 : D.Q Z y = D.PC fun c => D.classMean (fun y => Z y c) (D.S y) - D.mean fun y => Z y c :=
      funext fun c => D.Q_row Z y c
    rw [h2, PC_idem]
  funext x c
  show D.PU (fun y => D.PC (D.Q Z y) c) x = _
  have h3 : (fun y => D.PC (D.Q Z y) c) = D.PU fun y => D.PC (Z y) c := funext fun y => by rw [h1]; rfl
  rw [h3, PU_idem]
  rfl

end Projection

/-! ### The loads of Proposition 834 -/

section Loads
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Type w} [Fintype P]

/-- The table of responses with the natural part `O`; on the rows modified by the deletion of the record the response
is the value `g (arg x c)` of the reader at the argument of the row. -/
def readerResponse (O : X → C → E) (arg : X → C → P) (g : P → E) : Option S₀ → X → C → E
  | none => fun x c => g (arg x c)
  | some _ => O

open Classical in
/-- The load `w_p`: the coefficients `d_O` combined with the weights of the modified rows falling into the argument
`p`. -/
def load (O : X → C → E) (arg : X → C → P) (p : P) : E :=
  ∑ x, ∑ c, if arg x c = p then (D.μ x * D.ν c) • ((D.tnorm (D.Q O))⁻¹ • D.Q O) x c else 0

/-- The admissible responses: the constraint `K p` at the point `p` and the upper bounds `d` on the distances. -/
def admissibleReaders (K : P → Set E) (d : P → P → ℝ) : Set (P → E) :=
  {g | (∀ p, g p ∈ K p) ∧ ∀ p q, ‖g p - g q‖ ≤ d p q}

theorem participation_reader (O : X → C → E) (hO : 0 < D.tnorm (D.Q O)) (arg : X → C → P) (g : P → E) :
    D.participation (readerResponse O arg g) =
      D.tnorm (D.Q O) - ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g p) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = D.tnorm (D.Q O) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : X → C → E, T = fun x c => g (arg x c) := ⟨_, rfl⟩
  have h1 : D.participation (readerResponse O arg g) =
      tableInner D.μ D.ν (a⁻¹ • D.Q O) (D.Q O - D.Q T) := by rw [ha, hT]; rfl
  have h2 : tableInner D.μ D.ν (a⁻¹ • D.Q O) (D.Q O) = a := by
    rw [price_tableInner_smul_left, price_tableInner_self D.μ D.ν (fun x => (D.μ_pos x).le) fun c => (D.ν_pos c).le]
    show a⁻¹ * D.tnorm (D.Q O) ^ 2 = a
    rw [← ha] at hO ⊢
    field_simp
    try ring
  have h3 : tableInner D.μ D.ν (a⁻¹ • D.Q O) (D.Q T) = tableInner D.μ D.ν (a⁻¹ • D.Q O) T := by
    rw [price_tableInner_smul_left, price_tableInner_smul_left, Q_adjoint, Q_idem, ← Q_adjoint]
  have h4 : tableInner D.μ D.ν (a⁻¹ • D.Q O) T = ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g p) := by
    have h5 : ∀ p, inner (𝕜 := ℝ) (load D O arg p) (g p) = ∑ x, ∑ c, if arg x c = p then
        D.μ x * D.ν c * inner (𝕜 := ℝ) ((a⁻¹ • D.Q O) x c) (g p) else 0 := by
      intro p
      unfold load
      rw [sum_inner]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_inner]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : arg x c = p
      · rw [if_pos h, if_pos h, real_inner_smul_left, ha]
      · rw [if_neg h, if_neg h, inner_zero_left]
    rw [sum_congr rfl fun p _ => h5 p, sum_comm]
    unfold tableInner
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _), hT]
  rw [h1, price_tableInner_sub_right, h2, h3, h4, ha]

theorem admissible_compact [FiniteDimensional ℝ E] (K : P → Set E) (hK : ∀ p, IsClosed (K p)) (d : P → P → ℝ)
    (p₀ : P) (hb : Bornology.IsBounded (K p₀)) : IsCompact (admissibleReaders K d) := by
  haveI := FiniteDimensional.proper_real E
  have hc : IsClosed (admissibleReaders K d) := by
    have he : admissibleReaders K d =
        (⋂ p, {g : P → E | g p ∈ K p}) ∩ ⋂ p, ⋂ q, {g : P → E | ‖g p - g q‖ ≤ d p q} := by
      ext g
      simp [admissibleReaders]
    rw [he]
    exact (isClosed_iInter fun p => (hK p).preimage (continuous_apply p)).inter
      (isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_le ((continuous_apply p).sub (continuous_apply q)).norm continuous_const)
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : E)
  refine (isCompact_univ_pi fun p => isCompact_closedBall (0 : E) (d p p₀ + r)).of_isClosed_subset hc ?_
  intro g hg p _
  have h1 : ‖g p₀‖ ≤ r := by simpa using hr (hg.1 p₀)
  have h2 := hg.2 p p₀
  rw [mem_closedBall_zero_iff]
  calc ‖g p‖ = ‖(g p - g p₀) + g p₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖g p - g p₀‖ + ‖g p₀‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h2 h1

end Loads

/-! ### The Gibbs inequality for a conditional law -/

section Gibbs
open P01R P05
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (μ : Ω → ℝ)

theorem sum_mul_value {W : Type*} [Fintype W] [DecidableEq W] (X : Ω → W) (F : W → ℝ) :
    ∑ ω, μ ω * F (X ω) = ∑ w, prb μ X w * F w := by
  rw [← Finset.sum_fiberwise univ X fun ω => μ ω * F (X ω)]
  refine sum_congr rfl fun w _ => ?_
  rw [prb_mul]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

theorem mass_le_prb {W : Type*} [DecidableEq W] (hμ : ∀ ω, 0 ≤ μ ω) (Z : Ω → W) (ω : Ω) : μ ω ≤ prb μ Z (Z ω) :=
  single_le_sum (f := μ) (fun ω' _ => hμ ω') (mem_filter.2 ⟨mem_univ ω, rfl⟩)

/-- The conditional entropy is at most the logarithmic loss of any conditional law `q`. -/
theorem conditionalEnt_le_loss (hμ : ∀ ω, 0 ≤ μ ω) (Y : Ω → A) (T : Ω → B) (q : B → A → ℝ) (hq : ∀ t y, 0 ≤ q t y)
    (hq1 : ∀ t, ∑ y, q t y = 1) (hpos : ∀ ω, 0 < μ ω → 0 < q (T ω) (Y ω)) :
    conditionalEnt μ Y T ≤ ∑ ω, μ ω * -Real.log (q (T ω) (Y ω)) := by
  obtain ⟨V, hV⟩ : ∃ V : Ω → A × B, V = fun ω => (Y ω, T ω) := ⟨_, rfl⟩
  have h1 : ∀ ω, μ ω * (Real.log (prb μ T (T ω)) + Real.log (q (T ω) (Y ω)) - Real.log (prb μ V (V ω))) ≤
      μ ω * (prb μ T (V ω).2 * q (V ω).2 (V ω).1 / prb μ V (V ω)) - μ ω := by
    intro ω
    have e1 : (V ω).2 = T ω := by rw [hV]
    have e2 : (V ω).1 = Y ω := by rw [hV]
    rw [e1, e2]
    rcases (hμ ω).eq_or_lt with h | h
    · rw [← h]
      simp
    · have p1 : 0 < prb μ T (T ω) := h.trans_le (mass_le_prb μ hμ T ω)
      have p2 : 0 < prb μ V (V ω) := h.trans_le (mass_le_prb μ hμ V ω)
      have p3 := hpos ω h
      have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos p1 p3) p2)
      rw [Real.log_div (mul_pos p1 p3).ne' p2.ne', Real.log_mul p1.ne' p3.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h.le
      linarith
  have h2 : ∑ ω, μ ω * (prb μ T (V ω).2 * q (V ω).2 (V ω).1 / prb μ V (V ω)) ≤ ∑ ω, μ ω := by
    rw [sum_mul_value μ V fun w => prb μ T w.2 * q w.2 w.1 / prb μ V w]
    have h3 : ∀ w : A × B, prb μ V w * (prb μ T w.2 * q w.2 w.1 / prb μ V w) ≤ prb μ T w.2 * q w.2 w.1 := by
      intro w
      have h4 : 0 ≤ prb μ T w.2 * q w.2 w.1 := mul_nonneg (prb_nonneg μ hμ T _) (hq _ _)
      by_cases h5 : prb μ V w = 0
      · rw [h5, zero_mul]
        exact h4
      · rw [mul_div_cancel₀ _ h5]
    refine (sum_le_sum fun w _ => h3 w).trans_eq ?_
    rw [Fintype.sum_prod_type_right]
    rw [← sum_prb μ T]
    refine sum_congr rfl fun t _ => ?_
    show ∑ y, prb μ T t * q t y = _
    rw [← mul_sum, hq1, mul_one]
  have h3 := sum_le_sum fun ω (_ : ω ∈ univ) => h1 ω
  rw [sum_sub_distrib] at h3
  unfold conditionalEnt
  rw [ent_eq_surprisal, ent_eq_surprisal]
  have h4 : ∑ ω, μ ω * (Real.log (prb μ T (T ω)) + Real.log (q (T ω) (Y ω)) - Real.log (prb μ V (V ω))) =
      ∑ ω, μ ω * Real.log (prb μ T (T ω)) - ∑ ω, μ ω * -Real.log (q (T ω) (Y ω)) -
        ∑ ω, μ ω * Real.log (prb μ V (V ω)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [h4, hV] at h3
  rw [hV] at h2
  linarith

end Gibbs

end
end LTIntRelease.LTInt.AppG
