/- Language and semantic patterns.
In the paper: Section 2.14.
Related paper statements: Lemma 203. -/
import Mathlib

/- Stability of observation classes. Laws on finite outcomes Out use weights; total variation is TV(p,q) = (1/2) Σ_o |p(o) − q(o)|. Object distance d(a,b) is the maximum total variation over a finite nonempty context family. -/

namespace LTIntRelease.LTInt.P01R

noncomputable section

open Finset

section Stability

variable {A Cc Out : Type*} [Fintype Cc] [Nonempty Cc] [Fintype Out]

/- Total variation of laws on a finite outcome set. -/

def tvO (p q : Out → ℝ) : ℝ := (1 / 2) * ∑ o, |p o - q o|

theorem tvO_comm (p q : Out → ℝ) : tvO p q = tvO q p := by
  unfold tvO
  congr 1
  exact Finset.sum_congr rfl (fun o _ => abs_sub_comm _ _)

theorem tvO_triangle (p q r : Out → ℝ) : tvO p r ≤ tvO p q + tvO q r := by
  unfold tvO
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun o _ => abs_sub_le _ _ _)) (by norm_num)

def dmax (P : A → Cc → Out → ℝ) (a b : A) : ℝ :=
  univ.sup' univ_nonempty (fun c => tvO (P a c) (P b c))

theorem tvO_le_dmax (P : A → Cc → Out → ℝ) (a b : A) (c : Cc) :
    tvO (P a c) (P b c) ≤ dmax P a b :=
  Finset.le_sup' (fun c => tvO (P a c) (P b c)) (mem_univ c)

/- Paper: Lemma 203 "Stability of observation classes" (Section 2.14). -/
theorem dmax_close (P Q : A → Cc → Out → ℝ) {ε : ℝ} (h : ∀ a c, tvO (Q a c) (P a c) ≤ ε)
    (a b : A) : |dmax Q a b - dmax P a b| ≤ 2 * ε := by
  have hPQ : dmax P a b ≤ dmax Q a b + 2 * ε := by
    refine Finset.sup'_le _ _ (fun c _ => ?_)
    show tvO (P a c) (P b c) ≤ dmax Q a b + 2 * ε
    have h1 := tvO_triangle (P a c) (Q a c) (P b c)
    have h2 := tvO_triangle (Q a c) (Q b c) (P b c)
    have h3 := h a c
    have h4 := h b c
    rw [tvO_comm] at h3
    have h5 := tvO_le_dmax Q a b c
    linarith
  have hQP : dmax Q a b ≤ dmax P a b + 2 * ε := by
    refine Finset.sup'_le _ _ (fun c _ => ?_)
    show tvO (Q a c) (Q b c) ≤ dmax P a b + 2 * ε
    have h1 := tvO_triangle (Q a c) (P a c) (Q b c)
    have h2 := tvO_triangle (P a c) (P b c) (Q b c)
    have h3 := h a c
    have h4 := h b c
    rw [tvO_comm] at h4
    have h5 := tvO_le_dmax P a b c
    linarith
  rw [abs_le]
  constructor <;> linarith

/- For t in (2ε, m − 2ε), the partition is recovered by thresholding. The inequality 4ε < m follows from nonemptiness of the threshold interval. -/

/- Paper: Lemma 203 "Stability of observation classes" (Section 2.14). -/
theorem classes_recovered (P Q : A → Cc → Out → ℝ) {ε m t : ℝ} (R : A → A → Prop)
    (h : ∀ a c, tvO (Q a c) (P a c) ≤ ε) (hR : ∀ a b, R a b ↔ dmax P a b = 0)
    (hm : ∀ a b, ¬ R a b → m ≤ dmax P a b) (ht1 : 2 * ε < t) (ht2 : t < m - 2 * ε) (a b : A) :
    R a b ↔ dmax Q a b < t := by
  have hc := dmax_close P Q h a b
  rw [abs_le] at hc
  constructor
  · intro hab
    have := (hR a b).mp hab
    linarith [hc.2]
  · intro hlt
    by_contra hab
    have := hm a b hab
    linarith [hc.1]

/- Sharpness of the threshold. -/

/- Bernoulli law with probability a of one. -/

def bern (a : ℝ) : Bool → ℝ := fun o => if o then a else 1 - a

theorem tvO_bern (a b : ℝ) : tvO (bern a) (bern b) = |a - b| := by
  have h1 : bern a true - bern b true = a - b := by simp [bern]
  have h2 : bern a false - bern b false = -(a - b) := by simp [bern]
  unfold tvO
  rw [Fintype.sum_bool, h1, h2, abs_neg]
  ring

theorem dmax_unit (P : A → Unit → Out → ℝ) (a b : A) : dmax P a b = tvO (P a ()) (P b ()) :=
  le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_rfl)) (tvO_le_dmax P a b ())

/- The common observed system q used in the sharpness construction. -/

def exQ : Fin 3 → Unit → Bool → ℝ := fun a _ => bern (![2 / 10, 4 / 10, 6 / 10] a)

/- System p with classes {1,2} and {3}. -/

def exP : Fin 3 → Unit → Bool → ℝ := fun a _ => bern (![3 / 10, 3 / 10, 7 / 10] a)

/- System p' with classes {1} and {2,3}. -/

def exP' : Fin 3 → Unit → Bool → ℝ := fun a _ => bern (![1 / 10, 5 / 10, 5 / 10] a)

/- At ε = m/4, two systems with the same m = 0.4 and different partitions are within ε = 0.1 of the same q; a rule using only q cannot recover both partitions. -/

/- Paper: Lemma 203 "Stability of observation classes" (Section 2.14). -/
theorem classes_threshold_sharp :
    (∀ a c, tvO (exQ a c) (exP a c) ≤ 1 / 10) ∧ (∀ a c, tvO (exQ a c) (exP' a c) ≤ 1 / 10) ∧
    dmax exP 0 1 = 0 ∧ dmax exP 0 2 = 4 / 10 ∧ dmax exP 1 2 = 4 / 10 ∧
    dmax exP' 0 1 = 4 / 10 ∧ dmax exP' 0 2 = 4 / 10 ∧ dmax exP' 1 2 = 0 := by
  refine ⟨fun a c => ?_, fun a c => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases a <;> simp [exQ, exP, tvO_bern, abs_le] <;> norm_num
  · fin_cases a <;> simp [exQ, exP', tvO_bern, abs_le] <;> norm_num
  all_goals
    rw [dmax_unit]
    simp [exP, exP', tvO_bern] <;> norm_num [abs_of_nonneg, abs_of_nonpos]

end Stability

end

end LTIntRelease.LTInt.P01R

