/- Shared formal support for the paper results.
In the paper: Appendix A.1.
Related paper statements: Lemma 807. -/
import LTIntRelease.Support.LTabs.A11.ReferenceProgram

namespace LTIntRelease.LTabs.A11
noncomputable section
open Classical
open LTIntRelease.Literature.ModernCausal
open FiniteReference BOSCode

-- A finite vector of normalized position-token indicators.
/- Paper: Lemma 807 "Separation of a finite domain" (Appendix A.1). -/
def wordCode {A : Type} [DecidableEq A] (k : ℕ)
    (p : List A) (j : Fin k) (a : A) : ℝ :=
  if p[j.val]? = some a then 1/((p.length:ℝ)+1) else 0

theorem code_nonzero {A : Type} [DecidableEq A] (k : ℕ)
    (p : List A) (j : Fin k) (a : A) :
    wordCode k p j a ≠ 0 ↔ p[j.val]? = some a := by
  unfold wordCode
  by_cases h : p[j.val]? = some a
  · simp [h,show (p.length:ℝ)+1 ≠ 0 by positivity]
  · simp [h]

theorem code_positive_gap {A : Type} [DecidableEq A] (k : ℕ)
    (p q : List A) (hp : p.length ≤ k) (j : Fin k) (a : A)
    (h : p[j.val]? = some a) (h' : q[j.val]? ≠ some a) :
    1/((k:ℝ)+1) ≤ |wordCode k p j a-wordCode k q j a| := by
  have hl : (p.length:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hp
  unfold wordCode
  rw [if_pos h,if_neg h',sub_zero,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hl

theorem options_agree_implies_word {A : Type} (k : ℕ) (p q : List A)
    (hp : p.length ≤ k) (hq : q.length ≤ k)
    (h : ∀ j : Fin k, p[j.val]? = q[j.val]?) : p=q := by
  have hlen : p.length=q.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hj : p.length < k := hlt.trans_le hq
      have hh := h ⟨p.length,hj⟩
      change p[p.length]? = q[p.length]? at hh
      have he : p[p.length]? = none := by simp
      rw [he,List.getElem?_eq_getElem hlt] at hh
      simp at hh
    · have hj : q.length < k := hgt.trans_le hp
      have hh := h ⟨q.length,hj⟩
      change p[q.length]? = q[q.length]? at hh
      have he : q[q.length]? = none := by simp
      rw [he,List.getElem?_eq_getElem hgt] at hh
      simp at hh
  apply List.ext_getElem hlen
  intro j hj hj'
  have hh := h ⟨j,hj.trans_le hp⟩
  change p[j]? = q[j]? at hh
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] at hh
  exact Option.some.inj hh

/- Paper: Lemma 807 "Separation of a finite domain" (Appendix A.1). -/
theorem code_separated {A : Type} [DecidableEq A] (k : ℕ)
    (p q : List A) (hp : p.length ≤ k) (hq : q.length ≤ k) (hne : p ≠ q) :
    ∃ j : Fin k, ∃ a : A,
      1/((k:ℝ)+1) ≤ |wordCode k p j a-wordCode k q j a| := by
  have hh : ∃ j : Fin k, p[j.val]? ≠ q[j.val]? := by
    by_contra! h
    exact hne (options_agree_implies_word k p q hp hq h)
  obtain ⟨j,hj⟩ := hh
  cases hp' : p[j.val]? with
  | none =>
    cases hq' : q[j.val]? with
    | none => exact False.elim (hj (hp'.trans hq'.symm))
    | some a =>
      refine ⟨j,a,?_⟩
      rw [abs_sub_comm]
      exact code_positive_gap k q p hq j a hq' (by simp [hp'])
  | some a =>
    refine ⟨j,a,?_⟩
    exact code_positive_gap k p q hp j a hp' (fun hq' => hj (hp'.trans hq'.symm))

/- Paper: Lemma 807 "Separation of a finite domain" (Appendix A.1). -/
theorem code_injective {A : Type} [DecidableEq A] (k : ℕ)
    (p q : List A) (hp : p.length ≤ k) (hq : q.length ≤ k)
    (h : ∀ j a, wordCode k p j a = wordCode k q j a) : p=q := by
  by_contra hne
  obtain ⟨j,a,hgap⟩ := code_separated k p q hp hq hne
  rw [h j a,sub_self,abs_zero] at hgap
  exact (not_le_of_gt (by positivity : 0 < 1/((k:ℝ)+1))) hgap

-- Exact code on the state after the two means and the selector block.
theorem u3_code {A O : Type} [Fintype A] [Fintype O]
    [DecidableEq A] [DecidableEq O] [Nonempty A]
    (k : ℕ) (p : List A) (j : Fin k) (a : A) :
    readReg (u3 (O:=O) k (FiniteIdeal.streamOf p) p.length) (avgReg (j,a)) =
      wordCode k p j a := by
  rw [u3_read]
  change tagMean a (j.val+1) p.length (bosStream (FiniteIdeal.streamOf p)) = _
  rw [tagMean_exact]
  by_cases h : j.val < p.length
  · have hh : j.val+1 ≤ p.length := by omega
    simp [wordCode,hh,bosStream,FiniteIdeal.streamOf_get p j.val h,
      List.getElem?_eq_getElem h,q,Hardy.N]
  · have hh : ¬ j.val+1 ≤ p.length := by omega
    have he : p[j.val]? = none := by
      apply List.getElem?_eq_none
      omega
    simp [wordCode,hh,he]

theorem code_from_program {A O : Type} [Fintype A] [Fintype O]
    [DecidableEq A] [DecidableEq O] [Nonempty A]
    {k : ℕ} (D : Finset (List A)) (hD : ValidTable D k)
    (f : List A → O) (g : A → O)
    (p : List A) (j : Fin k) (a : A) :
    readReg (run (Reference.exceptionProgram D hD f g)
      (fun t => embedding (O:=O) k (bosStream (FiniteIdeal.streamOf p) t))
      3 p.length) (avgReg (j,a)) = wordCode k p j a := by
  unfold Reference.exceptionProgram
  rw [Transport.from_run]
  change readReg (u3 k (FiniteIdeal.streamOf p) p.length) (avgReg (j,a)) = _
  exact u3_code (O:=O) k p j a

-- Robustness of the finite coordinate code under independent
-- approximations of both words (not a claim about all lengths).
/- Paper: Lemma 807 "Separation of a finite domain" (Appendix A.1). -/
theorem approximate_code_separated {A : Type} [DecidableEq A]
    (k : ℕ) (p q : List A) (hp : p.length ≤ k) (hq : q.length ≤ k)
    (hne : p ≠ q) (u v : Fin k → A → ℝ) (e : ℝ)
    (he : 2*e < 1/((k:ℝ)+1))
    (hu : ∀ j a, |u j a-wordCode k p j a| ≤ e)
    (hv : ∀ j a, |v j a-wordCode k q j a| ≤ e) : u ≠ v := by
  intro huv
  obtain ⟨j,a,hgap⟩ := code_separated k p q hp hq hne
  have h := abs_sub_le (wordCode k p j a) (u j a) (wordCode k q j a)
  rw [abs_sub_comm (wordCode k p j a) (u j a),huv] at h
  have hu' := hu j a
  rw [huv] at hu'
  linarith [hu',hv j a]

end
end LTIntRelease.LTabs.A11
