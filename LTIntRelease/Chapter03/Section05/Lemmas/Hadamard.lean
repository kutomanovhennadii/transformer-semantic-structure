/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): Hadamard's
lemma and the inclusions of the ideals of equality of states (Theorem 288). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions
import LTIntRelease.Chapter03.Section05.Lemmas.Smooth

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open scoped ContDiff

section Hadamard

/-- Theorem 288, Hadamard's lemma: a smooth function `G` on `ℝ^κ` has smooth coefficients `h_k` of
two arguments with `G(u) - G(v) = ∑_k (u_k - v_k) h_k(u, v)`. -/
theorem hadamard_lemma {κ : Type} [Fintype κ] (G : (κ → ℝ) → ℝ) (hG : ContDiff ℝ ∞ G) :
    ∃ h : κ → ((κ → ℝ) × (κ → ℝ)) → ℝ, (∀ k, ContDiff ℝ ∞ (h k)) ∧
      ∀ u v, G u - G v = ∑ k, (u k - v k) * h k (u, v) := by
  classical
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := (contDiff_infty_iff_fderiv.1 hG).2
  refine ⟨fun k z => ∫ t in (0 : ℝ)..1, fderiv ℝ G (z.2 + t • (z.1 - z.2)) (Pi.single k 1), ?_, ?_⟩
  · intro k
    rw [contDiff_infty]
    intro n
    refine contDiff_integral01 n
      (fun (z : (κ → ℝ) × (κ → ℝ)) (t : ℝ) => fderiv ℝ G (z.2 + t • (z.1 - z.2)) (Pi.single k 1)) ?_
    have hjoint : ContDiff ℝ ∞ (fun p : ((κ → ℝ) × (κ → ℝ)) × ℝ =>
        fderiv ℝ G (p.1.2 + p.2 • (p.1.1 - p.1.2)) (Pi.single k 1)) := by
      have harg : ContDiff ℝ ∞ (fun p : ((κ → ℝ) × (κ → ℝ)) × ℝ => p.1.2 + p.2 • (p.1.1 - p.1.2)) := by
        fun_prop
      exact (hdG.comp harg).clm_apply contDiff_const
    exact contDiff_infty.1 hjoint n
  · intro u v
    have hdiff : Differentiable ℝ G := (contDiff_infty_iff_fderiv.1 hG).1
    have hcont : Continuous (fderiv ℝ G) := hdG.continuous
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (v + t • (u - v)))
        (fderiv ℝ G (v + t • (u - v)) (u - v)) t := by
      intro t
      have h1 : HasFDerivAt G (fderiv ℝ G (v + t • (u - v))) (v + t • (u - v)) :=
        (hdiff _).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => v + t • (u - v)) (u - v) t := by
        simpa using ((hasDerivAt_id t).smul_const (u - v)).const_add v
      exact h1.comp_hasDerivAt t h2
    have hint : ∀ w : κ → ℝ, IntervalIntegrable (fun t : ℝ => fderiv ℝ G (v + t • (u - v)) w)
        MeasureTheory.volume 0 1 := by
      intro w
      refine Continuous.intervalIntegrable ?_ _ _
      have : Continuous fun t : ℝ => fderiv ℝ G (v + t • (u - v)) := hcont.comp (by fun_prop)
      exact this.clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hd t) (hint (u - v))
    have hdecomp : u - v = ∑ k, (u k - v k) • (Pi.single k (1 : ℝ) : κ → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ t : ℝ, fderiv ℝ G (v + t • (u - v)) (u - v) =
        ∑ k, (u k - v k) * fderiv ℝ G (v + t • (u - v)) (Pi.single k 1) := by
      intro t
      generalize fderiv ℝ G (v + t • (u - v)) = L
      conv_lhs => rw [hdecomp]
      simp [map_sum, smul_eq_mul]
    have h1 : (fun t : ℝ => G (v + t • (u - v))) 1 - (fun t : ℝ => G (v + t • (u - v))) 0 =
        G u - G v := by
      simp
    rw [h1] at hftc
    rw [← hftc]
    simp_rw [hsum]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro k _
      exact (hint (Pi.single k 1)).const_mul _

end Hadamard

section Ideals

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The smooth function of pairs `(x, y) ↦ P_j(x) - P_j(y)` for a smooth prefix computation `P`,
as an element of the ring `smoothPairs E`. -/
def pairDiff {ι : Type} [Fintype ι] (P : E → ι → ℝ) (hP : ContDiff ℝ ∞ P) (j : ι) : smoothPairs E :=
  ⟨fun z => P z.1 j - P z.2 j,
    ((contDiff_pi.1 hP j).comp contDiff_fst).sub ((contDiff_pi.1 hP j).comp contDiff_snd)⟩

theorem pairDiff_mem {ι : Type} [Fintype ι] (P : E → ι → ℝ) (hP : ContDiff ℝ ∞ P) (j : ι) :
    pairDiff P hP j ∈ fiberIdeal P :=
  Ideal.subset_span ⟨j, rfl⟩

/-- Theorem 288, Item 1 (one inclusion): if `P' = C ∘ P` with smooth `C` and smooth `P`, then
`J(P') ⊆ J(P)`; the proof is Hadamard's lemma for the coordinates of `C`. -/
theorem fiberIdeal_le_of_factor {κ κ' : Type} [Fintype κ] [Fintype κ'] (P : E → κ → ℝ) (P' : E → κ' → ℝ)
    (hP : ContDiff ℝ ∞ P) (C : (κ → ℝ) → (κ' → ℝ)) (hC : ContDiff ℝ ∞ C)
    (h : ∀ x, P' x = C (P x)) : fiberIdeal P' ≤ fiberIdeal P := by
  refine Ideal.span_le.2 ?_
  rintro g ⟨j, hg⟩
  obtain ⟨hh, hhs, hid⟩ := hadamard_lemma (fun w => C w j) (contDiff_pi.1 hC j)
  let a : κ → smoothPairs E := fun k =>
    ⟨fun z => hh k (P z.1, P z.2),
      (hhs k).comp ((hP.comp contDiff_fst).prodMk (hP.comp contDiff_snd))⟩
  have hgeq : g = ∑ k, a k * pairDiff P hP k := by
    apply Subtype.ext
    funext z
    rw [hg]
    simp only [pairDiff, a, AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul, Finset.sum_apply,
      Pi.mul_apply]
    rw [h z.1, h z.2, hid]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [SetLike.mem_coe, hgeq]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (pairDiff_mem P hP k)

/-- Theorem 288, Item 2: the ideal of the composition with a smooth change of the input coordinates is
the image of the ideal under the substitution of the pair of inputs. -/
theorem fiberIdeal_comp {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ι : Type}
    [Fintype ι] (P : E → ι → ℝ) (hP : ContDiff ℝ ∞ P) (φ : E' → E) (hφ : ContDiff ℝ ∞ φ) :
    fiberIdeal (fun y => P (φ y)) = Ideal.map (pairPullback φ hφ) (fiberIdeal P) := by
  unfold fiberIdeal
  rw [Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨j, hg⟩
    refine ⟨pairDiff P hP j, ⟨j, rfl⟩, ?_⟩
    apply Subtype.ext
    rw [hg]
    rfl
  · rintro ⟨g₀, ⟨j, hg₀⟩, rfl⟩
    refine ⟨j, ?_⟩
    funext z
    show g₀.1 (φ z.1, φ z.2) = _
    have := congrFun hg₀ (φ z.1, φ z.2)
    exact this

/-- Theorem 288, Item 3 (width): if the coordinates of `P` are among the coordinates of `P'`, then
`J(P) ⊆ J(P')`. -/
theorem fiberIdeal_le_of_coords {ι ι' : Type} (P : E → ι → ℝ) (P' : E → ι' → ℝ) (e : ι → ι')
    (h : ∀ x j, P x j = P' x (e j)) : fiberIdeal P ≤ fiberIdeal P' := by
  refine Ideal.span_le.2 ?_
  rintro g ⟨j, hg⟩
  apply Ideal.subset_span
  refine ⟨e j, ?_⟩
  rw [hg]
  funext z
  simp only [h]

end Ideals

end

end LTIntRelease.LTInt.Ch3
