/- Chapter 2, Section 2.12 of the paper: "Recognition of an Incomplete Pattern".
Definition 187; Theorem 190, Theorem 191, Proposition 192, Lemma 193. -/
import LTIntRelease.Chapter02.Section12.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w t

/-! ### Definition 187. Posterior distribution -/

/- Definition 187: `FiniteLanguage.resMass`, `FiniteLanguage.possTypes`, `FiniteLanguage.admFill`,
`FiniteLanguage.postType`, `FiniteLanguage.ExactlyRecognized`, `FiniteLanguage.RecognizedWithReliability`
and `FiniteLanguage.typeLaw` in `Section12/Definitions.lean`. -/

/-! ### Theorem 190. Posterior distribution -/

open Classical in
/-- Theorem 190. Let `x` and `xy` be prefixes with positive masses.
1. `Ω_{xy} ⊆ Ω_x`, `M_{xy} ≤ M_x`, `Π(xy) ⊆ Π(x)` and `A_p(xy) ⊆ A_p(x)`; an exactly recognized type is
   preserved on all continuations of positive mass, while the set of fillings may strictly decrease; the same
   holds for the support of a coarse type and of a class of content (any feature `g` of the realization).
2. The law of the future is a mixture over types.
3. The refinement is diagonal, and `r_{xy}(p)` is given by Bayes' formula.
4. If `r_x(p) ≥ 1 - ε`, the total variation distance of the law of the future from `μ^p_x` is at most `ε`.
(The items 2--4 are proved for every event `E ⊆ Ω`; the events `{Y_fut ∈ B}` are a special case.) -/
theorem posterior_distribution {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (x y : List Sym) (hx : 0 < L.P x)
    (hxy : 0 < L.P (x ++ y)) :
    -- 1. monotonicity under refinement
    (L.cyl (x ++ y) ⊆ L.cyl x ∧
      (∀ (p : PT) (a : Fill p), L.resMass (x ++ y) p a ≤ L.resMass x p a) ∧
      L.possTypes (x ++ y) ⊆ L.possTypes x ∧
      (∀ p, L.admFill (x ++ y) p ⊆ L.admFill x p) ∧
      (∀ p, L.ExactlyRecognized x p → L.ExactlyRecognized (x ++ y) p) ∧
      (∀ {Z : Type w} (g : L.Ω → Z),
        P01R.featSupp L.μ L.str g (x ++ y) ⊆ P01R.featSupp L.μ L.str g x ∧
          ∀ z, P01R.featSupp L.μ L.str g x = {z} → P01R.featSupp L.μ L.str g (x ++ y) = {z}) ∧
      (∃ (L' : FiniteLanguage.{0, 0, 0} (Fin 3) (2 : Fin 3) 3 Unit Unit (fun _ => Bool))
          (x' y' : List (Fin 3)) (p : Unit),
        0 < L'.P (x' ++ y') ∧ L'.admFill (x' ++ y') p ⊂ L'.admFill x' p)) ∧
    -- 2. the law of the future is a mixture over types
    (∀ E : Finset L.Ω,
      L.postProb x E = ∑ p ∈ univ.image L.ptype, L.postType x p * L.typeLaw x p E) ∧
    -- 3. the refinement is diagonal
    ((∀ E : Finset L.Ω,
        L.postProb (x ++ y) E =
          L.postProb x (L.cyl (x ++ y) ∩ E) / L.postProb x (L.cyl (x ++ y))) ∧
      (∀ (p : PT) (E : Finset L.Ω),
        L.typeLaw (x ++ y) p E =
          L.typeLaw x p (L.cyl (x ++ y) ∩ E) / L.typeLaw x p (L.cyl (x ++ y))) ∧
      (∀ p : PT, L.postType (x ++ y) p =
        L.postType x p * L.typeLaw x p (L.cyl (x ++ y)) /
          ∑ p' ∈ univ.image L.ptype, L.postType x p' * L.typeLaw x p' (L.cyl (x ++ y)))) ∧
    -- 4. the total variation distance
    (∀ (p : PT) (ε : ℝ), L.RecognizedWithReliability x p ε → L.futTV x p ≤ ε) := by
  have hμ : ∀ ω, 0 ≤ L.μ ω := L.μ_nonneg
  have hx' : 0 < P01R.cylP L.μ L.str x := hx
  have hxy' : 0 < P01R.cylP L.μ L.str (x ++ y) := hxy
  have hposs : L.possTypes (x ++ y) ⊆ L.possTypes x := by
    rintro p ⟨a, ha⟩
    exact ⟨a, lt_of_lt_of_le ha (L.resMass_mono x y p a)⟩
  refine ⟨⟨P01R.cyl_append_subset L.str x y, L.resMass_mono x y, hposs, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p a ha
    exact lt_of_lt_of_le ha (L.resMass_mono x y p a)
  · intro p hp
    have hsub : L.possTypes (x ++ y) ⊆ {p} := by
      have hp' : L.possTypes x = {p} := hp
      rw [← hp']
      exact hposs
    obtain ⟨q, hq⟩ := L.possTypes_nonempty (x ++ y) hxy
    have hqp : q = p := hsub hq
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hqp ▸ hq))
  · intro Z g
    refine ⟨P01R.featSupp_mono L.str hμ g x y, fun z hz => ?_⟩
    have hsub : P01R.featSupp L.μ L.str g (x ++ y) ⊆ {z} := by
      rw [← hz]
      exact P01R.featSupp_mono L.str hμ g x y
    obtain ⟨z', hz'⟩ := L.featSupp_nonempty g (x ++ y) hxy
    have hzz : z' = z := hsub hz'
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hzz ▸ hz'))
  · obtain ⟨x', y', p, h⟩ := exLangB_strict
    exact ⟨exLangB, x', y', p, h⟩
  · intro E
    simp only [FiniteLanguage.postType_eq]
    exact P01R.future_mixture L.str L.ptype hμ x E
  · intro E
    exact P01R.refine_restrict L.str hμ x y E hxy'
  · intro p E
    exact P01R.refine_condLaw L.str L.ptype hμ x y p E
  · intro p
    simp only [FiniteLanguage.postType_eq]
    exact P01R.refine_bayes L.str L.ptype hμ x y p hxy'
  · intro p ε hr
    replace hr : 1 - ε ≤ L.postType x p := hr
    rw [FiniteLanguage.postType_eq] at hr
    have hle1 := P01R.postType_le_one L.str L.ptype hμ x p hx'
    have hε : 0 ≤ ε := by linarith
    unfold FiniteLanguage.futTV
    refine Real.sSup_le ?_ hε
    rintro t ⟨B, rfl⟩
    have := P01R.future_close L.str L.ptype hμ x p (L.futEvent x B) hx'
    exact this.trans (by linarith)

/-! ### Theorem 191. Stability of early recognition -/

open Classical in
/-- Theorem 191. Let `B ⊆ Ω` be an event, `x` a prefix of length `k` with `P(x) > 0` and
`r_k = μ(B | Ω_x) ≥ 1 - ε`. For `ω ∈ Ω_x` and `t ≥ k` let `r_t(ω)` be the posterior probability of `B` after
the first `t` symbols of its text (padded after `EOS`). Then for each `δ > 0`,
`μ(∃ t ∈ [k, N] : r_t ≤ 1 - δ | Ω_x) ≤ ε / δ`. (The event `B` of the paper, that the distinguished occurrence has
the declared type or class of types, is a special case.) -/
theorem early_recognition_stable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (B : Finset L.Ω) (x : List Sym)
    (hx : 0 < L.P x) {ε δ : ℝ} (hδ : 0 < δ)
    (hr : 1 - ε ≤ (∑ ω ∈ L.cyl x ∩ B, L.μ ω) / L.P x) :
    (∑ ω ∈ (L.cyl x).filter (fun ω => ∃ t ∈ Icc x.length N, L.postAt B t ω ≤ 1 - δ), L.μ ω) /
      L.P x ≤ ε / δ := by
  have h := P01R.early_recognition_stable L.str L.μ_nonneg B x hx hδ hr N
  simp only [FiniteLanguage.postAt_eq]
  exact h

/-! ### Proposition 192. Geometry of type tests -/

open Classical in
/-- Proposition 192. Let `B_1, …, B_d` be sets of continuations common to all prefixes `x ∈ Xs` under
consideration, `E^p_x = (μ^p_x(Y_fut ∈ B_j))_j` and `E_x = (P(Y_fut ∈ B_j | Ω_x))_j`. For each type `p` let `C_p ⊆ [0,1]^d`
be a nonempty compact convex set containing `E^p_x` for all `x ∈ Xs` with `r_x(p) > 0`, and let
`dist_∞(C_p, C_q) ≥ γ > 0` for `p ≠ q` (every pair of points is at distance at least `γ`). If `r_x(p) ≥ 1 - ε`,
then `dist_∞(E_x, C_p) ≤ ε`, and for each `E` with `‖E - E_x‖_∞ ≤ η` and `2(ε + η) < γ`
the type `p` is the unique minimizer of `q ↦ dist_∞(E, C_q)`. -/
theorem geometry_of_type_tests {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) {d : ℕ} (Bt : Fin d → Set (List Sym))
    (Xs : Set (List Sym)) (hXs : ∀ x ∈ Xs, 0 < L.P x) (C : PT → Set (Fin d → ℝ))
    (hne : ∀ p, (C p).Nonempty) (hcpt : ∀ p, IsCompact (C p)) (hconv : ∀ p, Convex ℝ (C p))
    (hcube : ∀ p, C p ⊆ Set.Icc 0 1)
    (hEp : ∀ x ∈ Xs, ∀ p, 0 < L.postType x p →
      (fun j => L.typeLaw x p (L.futEvent x (Bt j))) ∈ C p)
    {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ p q, p ≠ q → ∀ y ∈ C p, ∀ z ∈ C q, γ ≤ dist y z)
    (x : List Sym) (hx : x ∈ Xs) (p : PT) {ε : ℝ} (hr : L.RecognizedWithReliability x p ε) :
    -- 1. the distance of the external forecast to `C_p`
    Metric.infDist (fun j => L.postProb x (L.futEvent x (Bt j))) (C p) ≤ ε ∧
    -- 2. the type is the unique nearest one
    (∀ (E : Fin d → ℝ) (η : ℝ), dist E (fun j => L.postProb x (L.futEvent x (Bt j))) ≤ η →
      2 * (ε + η) < γ → ∀ q, q ≠ p → Metric.infDist E (C p) < Metric.infDist E (C q)) := by
  have hμ : ∀ ω, 0 ≤ L.μ ω := L.μ_nonneg
  have hx0 : 0 < P01R.cylP L.μ L.str x := hXs x hx
  replace hr : 1 - ε ≤ L.postType x p := hr
  have hr' : 1 - ε ≤ P01R.postType L.μ L.str L.ptype x p := by
    rw [← L.postType_eq]
    exact hr
  have hcubedist : ∀ y z : Fin d → ℝ, y ∈ Set.Icc (0 : Fin d → ℝ) 1 → z ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      dist y z ≤ 1 := by
    intro y z hy hz
    rw [dist_pi_le_iff zero_le_one]
    intro j
    rw [Real.dist_eq, abs_le]
    have h1 : (0 : ℝ) ≤ y j := by simpa using hy.1 j
    have h2 : y j ≤ 1 := by simpa using hy.2 j
    have h3 : (0 : ℝ) ≤ z j := by simpa using hz.1 j
    have h4 : z j ≤ 1 := by simpa using hz.2 j
    constructor <;> linarith
  have hEx : (fun j => L.postProb x (L.futEvent x (Bt j))) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    constructor
    · intro j
      show 0 ≤ P01R.condP L.μ L.str x (L.futEvent x (Bt j))
      exact div_nonneg (Finset.sum_nonneg (fun ω _ => hμ ω)) hx0.le
    · intro j
      show P01R.condP L.μ L.str x (L.futEvent x (Bt j)) ≤ 1
      unfold P01R.condP P01R.cylP
      have hx0' : 0 < ∑ ω ∈ P01R.cyl L.str x, L.μ ω := hx0
      rw [div_le_one hx0']
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun ω _ _ => hμ ω)
  refine ⟨?_, ?_⟩
  · by_cases hpos : 0 < L.postType x p
    · exact P01R.type_tests_close L.str L.ptype hμ (fun j => L.futEvent x (Bt j)) x hx0 C p
        (hEp x hx p hpos) hr'
    · have hε : 1 ≤ ε := by
        have : L.postType x p ≤ 0 := not_lt.mp hpos
        linarith
      obtain ⟨y0, hy0⟩ := hne p
      exact (Metric.infDist_le_dist_of_mem hy0).trans ((hcubedist _ _ hEx (hcube p hy0)).trans hε)
  · intro E η hE hγε q hq
    have hη : 0 ≤ η := (dist_nonneg).trans hE
    obtain ⟨y0, hy0⟩ := hne p
    obtain ⟨z0, hz0⟩ := hne q
    have hγ1 : γ ≤ 1 :=
      (hsep p q (Ne.symm hq) y0 hy0 z0 hz0).trans (hcubedist _ _ (hcube p hy0) (hcube q hz0))
    have hpos : 0 < L.postType x p := by
      have : ε < 1 / 2 := by linarith
      linarith
    exact P01R.type_tests_unique L.str L.ptype hμ (fun j => L.futEvent x (Bt j)) x hx0 C p
      (hEp x hx p hpos) hne hsep hr' E hE hγε q hq

/-! ### Lemma 193. Late contrast -/

/-- Lemma 193. Let `Q` and `Q'` be laws on strings of length `H ≥ 1` over a common finite alphabet, and
`d_j = max_u D_j(u)` the maximal discrepancy of the one-step laws at step `j` over histories of positive probability under both laws.
1. `TV(Q, Q') ≤ 1 - ∏_{j=1}^H (1 - d_j) ≤ ∑_{j=1}^H d_j ≤ H max_j d_j`.
2. If `TV(Q, Q') ≥ d ≥ 0`, there are `j ≤ H` and a common reachable history `u` of length `j - 1` with
   `D_j(u) ≥ 1 - (1 - d)^{1/H} ≥ d / H`.
3. If `q(· | ∅) = q'(· | ∅)` and `H > 1`, in item 2 `H` can be replaced by `H - 1` and `j ≥ 2` can be chosen. -/
theorem late_contrast_lemma {α : Type u} [Fintype α] (H : ℕ) (hH : 1 ≤ H) (Q Q' : List α → ℝ)
    (hQ : ∀ w, 0 ≤ Q w) (hQ' : ∀ w, 0 ≤ Q' w) (h1 : wsum H Q = 1) (h1' : wsum H Q' = 1) :
    -- 1. the chain of inequalities
    (tvW H Q Q' ≤ 1 - ∏ j ∈ Icc 1 H, (1 - maxDisc H Q Q' j) ∧
      1 - ∏ j ∈ Icc 1 H, (1 - maxDisc H Q Q' j) ≤ ∑ j ∈ Icc 1 H, maxDisc H Q Q' j ∧
      ∑ j ∈ Icc 1 H, maxDisc H Q Q' j ≤
        H * (Icc 1 H).sup' (Finset.nonempty_Icc.mpr hH) (maxDisc H Q Q')) ∧
    -- 2. a common reachable history with a large discrepancy
    (∀ d : ℝ, 0 ≤ d → d ≤ tvW H Q Q' →
      ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ j ≤ H ∧ u.length = j - 1 ∧ 0 < pmass H Q u ∧
        0 < pmass H Q' u ∧ 1 - (1 - d) ^ ((1 : ℝ) / H) ≤ Dstep H Q Q' u ∧
        d / H ≤ 1 - (1 - d) ^ ((1 : ℝ) / H)) ∧
    -- 3. the first conditional laws coincide
    (cond1 H Q [] = cond1 H Q' [] → 2 ≤ H → ∀ d : ℝ, 0 ≤ d → d ≤ tvW H Q Q' →
      ∃ (j : ℕ) (u : List α), 2 ≤ j ∧ j ≤ H ∧ u.length = j - 1 ∧ 0 < pmass H Q u ∧
        0 < pmass H Q' u ∧ 1 - (1 - d) ^ ((1 : ℝ) / ((H : ℝ) - 1)) ≤ Dstep H Q Q' u ∧
        d / ((H : ℝ) - 1) ≤ 1 - (1 - d) ^ ((1 : ℝ) / ((H : ℝ) - 1))) :=
  late_contrast_aux H hH Q Q' hQ hQ' h1 h1'

end

end LTIntRelease.LTInt.Ch2
