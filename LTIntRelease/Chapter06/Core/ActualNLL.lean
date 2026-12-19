/- Formation and reuse of semantic structures.
Related numbered paper statements: 320, 323, 324, 339. -/
import LTIntRelease.Chapter06.Core.CentralClosure

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Head

variable {A I : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype I] [DecidableEq I]

def headLogitCovector (W : A→I→ℝ) (a : A) : (I→ℝ)→L[ℝ] ℝ :=
  ∑ i,W a i • ContinuousLinearMap.proj i

theorem headLogitCovector_apply (W : A→I→ℝ) (a : A) (v : I→ℝ) :
    headLogitCovector W a v=∑ i,W a i*v i := by
  simp [headLogitCovector,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

/- Paper statement 324 (full). -/
theorem actual_head_logit_fderiv (W : A→I→ℝ) (b : A→ℝ)
    (a : A) (z : I→ℝ) :
    HasFDerivAt (fun v=>headLogits W b v a) (headLogitCovector W a) z := by
  have he : (fun v=>headLogits W b v a)=fun v=>b a+headLogitCovector W a v := by
    funext v
    rw [headLogitCovector_apply]
    rfl
  rw [he]
  exact (headLogitCovector W a).hasFDerivAt.const_add (b a)

def tokenNLL (W : A→I→ℝ) (b : A→ℝ) (a : A) (z : I→ℝ) : ℝ :=
  -Real.log (softmaxLaw (headLogits W b z) a)

def headNormCovector (W : A→I→ℝ) (b : A→ℝ) (z : I→ℝ) :
    (I→ℝ)→L[ℝ] ℝ :=
  ∑ a,softmaxLaw (headLogits W b z) a • headLogitCovector W a

def tokenNLLCovector (W : A→I→ℝ) (b : A→ℝ)
    (a : A) (z : I→ℝ) : (I→ℝ)→L[ℝ] ℝ :=
  headNormCovector W b z-headLogitCovector W a

theorem tokenNLL_log_sum (W : A→I→ℝ) (b : A→ℝ) (a : A) (z : I→ℝ) :
    tokenNLL W b a z=Real.log (expTotal (headLogits W b z))-headLogits W b z a := by
  unfold tokenNLL softmaxLaw
  rw [Real.log_div (Real.exp_pos _).ne' (expTotal_pos _).ne',Real.log_exp]
  ring

theorem actual_head_log_norm_fderiv (W : A→I→ℝ) (b : A→ℝ) (z : I→ℝ) :
    HasFDerivAt (fun v=>Real.log (expTotal (headLogits W b v)))
      (headNormCovector W b z) z := by
  have hd : HasFDerivAt (fun v=>expTotal (headLogits W b v))
      (∑ a,Real.exp (headLogits W b z a) • headLogitCovector W a) z := by
    unfold expTotal
    exact HasFDerivAt.sum (fun a _=>(actual_head_logit_fderiv W b a z).exp)
  have h := hd.log (expTotal_pos (headLogits W b z)).ne'
  have he : (expTotal (headLogits W b z))⁻¹ •
      (∑ a,Real.exp (headLogits W b z a) • headLogitCovector W a)=
      headNormCovector W b z := by
    unfold headNormCovector softmaxLaw
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [smul_smul]
    congr 1
    ring
  rw [he] at h
  exact h

/- Paper statement 323 (partial). -/
theorem actual_tokenNLL_fderiv (W : A→I→ℝ) (b : A→ℝ) (a : A) (z : I→ℝ) :
    HasFDerivAt (tokenNLL W b a) (tokenNLLCovector W b a z) z := by
  have he : tokenNLL W b a=
      fun v=>Real.log (expTotal (headLogits W b v))-headLogits W b v a :=
    funext (tokenNLL_log_sum W b a)
  rw [he]
  exact (actual_head_log_norm_fderiv W b z).sub (actual_head_logit_fderiv W b a z)

/- Paper statement 324 (full). -/
theorem actual_tokenNLL_coordinate (W : A→I→ℝ) (b : A→ℝ)
    (a : A) (z : I→ℝ) (i : I) :
    tokenNLLCovector W b a z (coordBasis i)=
      (∑ t,softmaxLaw (headLogits W b z) t*W t i)-W a i := by
  classical
  unfold tokenNLLCovector headNormCovector
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,headLogitCovector_apply]
  have he (t : A) : (∑ j,W t j*coordBasis i j)=W t i := by
    simp [coordBasis,mul_ite]
  simp_rw [he]

/- Paper statement 323 (partial). -/
theorem weighted_tokenNLL_coordinate (W : A→I→ℝ) (b : A→ℝ)
    (p : A→ℝ) (z : I→ℝ) (i : I) :
    (∑ a,p a*tokenNLLCovector W b a z (coordBasis i))=
      ∑ a,W a i*((∑ t,p t)*softmaxLaw (headLogits W b z) a-p a) := by
  simp_rw [actual_tokenNLL_coordinate,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    ring
  · apply Finset.sum_congr rfl
    intro a ha
    ring

-- No division by a zero type mass. We use joint next-token masses.

/- Paper statement 323 (partial). -/
theorem joint_mass_head_score (W : A→I→ℝ) (b : A→ℝ)
    (m : A→ℝ) (z : I→ℝ) (i : I) (total : ℝ) (hm : ∑ a,m a=total) :
    (∑ a,m a*tokenNLLCovector W b a z (coordBasis i))=
      ∑ a,W a i*(total*softmaxLaw (headLogits W b z) a-m a) := by
  rw [weighted_tokenNLL_coordinate,hm]

end Head

section LanguageHead

variable {Ω A X T O : Type*}
  [Fintype Ω] [DecidableEq Ω] [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype X] [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]

def headTokenLoss (W : A→O→ℝ) (b : A→ℝ) : X→A→(O→ℝ)→ℝ :=
  fun _ a=>tokenNLL W b a

def headTokenDerivative (W : A→O→ℝ) (b : A→ℝ)
    (H : X→O→ℝ) : X→A→(O→ℝ)→L[ℝ] ℝ :=
  fun x a=>tokenNLLCovector W b a (H x)

/- Paper statement 320 (partial). -/
theorem language_actual_NLL (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (W : A→O→ℝ) (b : A→ℝ) (x : X) (z : O→ℝ) :
    languagePrefixLoss μ Y pref (headTokenLoss W b) x z=
      LTIntRelease.LTInt.P04.crossEntropy
        (fun a=>contP μ Y (pref x) [a]) (softmaxLaw (headLogits W b z)) := rfl

/- Paper statements 320 (partial), 323 (partial). -/
theorem language_head_weighted_score
    (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (W : A→O→ℝ) (b : A→ℝ) (H : X→O→ℝ)
    (x : X) (o : O) (hn : ∑ a,contP μ Y (pref x) [a]=1) :
    cylP μ Y (pref x) *
      languagePrefixDerivative μ Y pref (headTokenDerivative W b H) x (coordBasis o)=
      cylP μ Y (pref x)*∑ a,W a o*
        (softmaxLaw (headLogits W b (H x)) a-contP μ Y (pref x) [a]) := by
  unfold languagePrefixDerivative headTokenDerivative
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [weighted_tokenNLL_coordinate,hn]
  simp only [one_mul]

theorem actual_ladder_joint_head_score
    (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A) (unit : Ω→T)
    (hμ : ∀ ω,0≤μ ω) (W : A→O→ℝ) (b : A→ℝ) (H : X→O→ℝ)
    (x : X) (t : T) (o : O) :
    ladderSignal μ Y pref unit (headTokenDerivative W b H) t x o=
      ∑ a,W a o*((∑ j,typeMass μ Y unit (pref x++[j]) t)*
        softmaxLaw (headLogits W b (H x)) a-
        typeMass μ Y unit (pref x++[a]) t) := by
  unfold ladderSignal headTokenDerivative
  rw [Finset.mul_sum]
  have he (a : A) :
      typeMass μ Y unit (pref x) t *
          (condLaw μ Y unit (pref x) t (cyl Y (pref x++[a])) *
            tokenNLLCovector W b a (H x) (coordBasis o))=
        typeMass μ Y unit (pref x++[a]) t *
          tokenNLLCovector W b a (H x) (coordBasis o) := by
    rw [← mul_assoc,weighted_type_next μ Y unit hμ]
  simp_rw [he]
  exact weighted_tokenNLL_coordinate W b
    (fun a=>typeMass μ Y unit (pref x++[a]) t) (H x) o

-- Actual class force, with the real token loss and its derivative
-- substituted for the formerly generic tokenLoss/d arguments.

/- Paper statement 339 (partial). -/
theorem actual_class_NLL_ladder_force {Z S I : Type*}
    [Fintype Z] [Fintype S] [DecidableEq S] [DecidableEq X]
    [Fintype I] [DecidableEq I]
    (μ : Ω→ℝ) (Y : Ω→List A) (pref : X→List A)
    (unit : Ω→T) (hμ : ∀ ω,0≤μ ω)
    (hm : ∀ x,0<cylP μ Y (pref x))
    (tag : Z→S) (inc : Z→X)
    (U : Set (X→I→ℝ)) (ho : IsOpen U)
    [DecidableRel (PrefixAnc pref)]
    (suffix : X→(X→I→ℝ)→(O→ℝ))
    (hc : CausalOn (PrefixAnc pref) U suffix) (z : X→I→ℝ) (hz : z∈U)
    (ds : X→(X→I→ℝ)→L[ℝ] (O→ℝ))
    (hs : ∀ x,HasFDerivAt (suffix x) (ds x) z)
    (W : A→O→ℝ) (b : A→ℝ) (s : S) (i : I) :
    let R := prefixRisk (fun x=>cylP μ Y (pref x))
      (languagePrefixLoss μ Y pref (headTokenLoss W b)) suffix
    classSum tag (fun k=>boundarySensitivity (fderiv ℝ R z) (inc k) i) s =
      ∑ t,∑ k∈univ.filter (fun k=>tag k=s),
        ∑ x∈univ.filter (fun x=>PrefixAnc pref (inc k) x),
          ∑ o,ds x (tableBasis (inc k,i)) o*
            (∑ a,W a o*((∑ j,typeMass μ Y unit (pref x++[j]) t)*
              softmaxLaw (headLogits W b (suffix x z)) a-
              typeMass μ Y unit (pref x++[a]) t)) := by
  dsimp only
  have h := actual_class_ladder_force μ Y pref unit hμ hm tag inc
    (PrefixAnc pref) U ho (headTokenLoss W b) suffix hc z hz ds
    (headTokenDerivative W b (fun x=>suffix x z)) hs
    (fun x a=>actual_tokenNLL_fderiv W b a (suffix x z)) s i
  dsimp only at h
  rw [h]
  simp_rw [actual_ladder_joint_head_score μ Y pref unit hμ W b]

end LanguageHead

end

end LTIntRelease.LTInt.P05

