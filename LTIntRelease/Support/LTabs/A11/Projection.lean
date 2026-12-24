/- Shared formal support for the paper results.
In the paper: Appendix A.1.
Related paper statements: Lemma 808. -/
import LTIntRelease.Support.LTabs.A11.PrimitiveBounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

namespace LTIntRelease.LTabs.A11
noncomputable section
open scoped BigOperators Polynomial
open Classical Polynomial

/- Paper: Lemma 808 "Scalar separation of a finite set" (Appendix A.1). -/
def linearProjection {d : ℕ} (t : ℝ) (u : Work d) : ℝ :=
  ∑ j : Fin d, t^j.val*u j

def differencePoly {d : ℕ} (u v : Work d) : ℝ[X] :=
  ∑ j : Fin d, monomial j.val (u j-v j)

theorem difference_coeff {d : ℕ} (u v : Work d) (j : Fin d) :
    (differencePoly u v).coeff j.val = u j-v j := by
  unfold differencePoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hne
    have hval : k.val ≠ j.val := fun h => hne (Fin.ext h)
    simp [hval,Ne.symm hval]
  · simp

theorem difference_nonzero {d : ℕ} (u v : Work d) (hne : u ≠ v) :
    differencePoly u v ≠ 0 := by
  intro h
  apply hne
  funext j
  have hc := difference_coeff u v j
  rw [h,Polynomial.coeff_zero] at hc
  linarith

theorem difference_eval {d : ℕ} (u v : Work d) (t : ℝ) :
    (differencePoly u v).eval t = linearProjection t u-linearProjection t v := by
  unfold differencePoly linearProjection
  rw [Polynomial.eval_finset_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.eval_monomial]
  ring

theorem difference_degree {d : ℕ} (u v : Work d) :
    (differencePoly u v).natDegree ≤ d-1 := by
  unfold differencePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_monomial_le (u j-v j)).trans (by omega)

theorem integer_nonroot (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ t : ℕ, t ≤ p.natDegree ∧ p.eval (t:ℝ) ≠ 0 := by
  by_contra! h
  let S : Finset ℝ := (Finset.range (p.natDegree+1)).image (fun n : ℕ => (n:ℝ))
  have hcard : S.card = p.natDegree+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h),
      Finset.card_range]
  have hsub : S.val ⊆ p.roots := by
    intro a ha
    change a ∈ S at ha
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
    exact (Polynomial.mem_roots hp).2
      (h n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  have hc := Polynomial.card_le_degree_of_subset_roots hsub
  omega

abbrev LowerPair (r : ℕ) := Σ i : Fin r, Fin i.val

def lowerIndex {r : ℕ} (p : LowerPair r) : Fin r :=
  ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩

theorem lower_ne {r : ℕ} (p : LowerPair r) : p.1 ≠ lowerIndex p := by
  intro h
  have hv := congrArg Fin.val h
  have ht := p.2.isLt
  simp only [lowerIndex] at hv
  omega

theorem lowerPair_card (r : ℕ) :
    Fintype.card (LowerPair r) = r*(r-1)/2 := by
  classical
  simp only [LowerPair,Fintype.card_sigma,Fintype.card_fin]
  have hsum : ∀ n : ℕ, 2*(∑ i : Fin n,i.val) = n*(n-1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc,Fin.val_last]
      cases n with
      | zero => simp at *
      | succ m =>
        simp only [Nat.succ_sub_one] at ih ⊢
        nlinarith
  have h := hsum r
  omega

def separatingPoly {d r : ℕ} (u : Fin r → Work d) : ℝ[X] :=
  ∏ p : LowerPair r, differencePoly (u p.1) (u (lowerIndex p))

theorem separatingPoly_nonzero {d r : ℕ} (u : Fin r → Work d)
    (hu : Function.Injective u) : separatingPoly u ≠ 0 := by
  unfold separatingPoly
  exact Finset.prod_ne_zero_iff.mpr (fun p _ =>
    difference_nonzero _ _ (fun h => lower_ne p (hu h)))

theorem separatingPoly_degree {d r : ℕ} (u : Fin r → Work d) :
    (separatingPoly u).natDegree ≤ (d-1)*(r*(r-1)/2) := by
  unfold separatingPoly
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : LowerPair r, (d-1) := Finset.sum_le_sum
      (fun p _ => difference_degree _ _)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,lowerPair_card,smul_eq_mul,Nat.mul_comm]

/- Paper: Lemma 808 "Scalar separation of a finite set" (Appendix A.1). -/
theorem bounded_projection {d r : ℕ} (u : Fin r → Work d)
    (hu : Function.Injective u) :
    ∃ t : ℕ, t ≤ (d-1)*(r*(r-1)/2) ∧
      Function.Injective (fun i => linearProjection (t:ℝ) (u i)) := by
  obtain ⟨t,ht,hne⟩ := integer_nonroot (separatingPoly u)
    (separatingPoly_nonzero u hu)
  refine ⟨t,ht.trans (separatingPoly_degree u),?_⟩
  intro i j he
  by_contra hij
  have hp : ∀ p : LowerPair r,
      (differencePoly (u p.1) (u (lowerIndex p))).eval (t:ℝ) ≠ 0 := by
    have hz : (∏ p : LowerPair r,
      (differencePoly (u p.1) (u (lowerIndex p))).eval (t:ℝ)) ≠ 0 := by
      simpa [separatingPoly,Polynomial.eval_prod] using hne
    exact fun p => Finset.prod_ne_zero_iff.mp hz p (Finset.mem_univ _)
  rcases lt_or_gt_of_ne hij with hij'|hji'
  · let p : LowerPair r := ⟨j,⟨i.val,hij'⟩⟩
    have hlow : lowerIndex p=i := Fin.ext rfl
    apply hp p
    rw [difference_eval,hlow]
    change linearProjection (t:ℝ) (u j)-linearProjection (t:ℝ) (u i)=0
    linarith
  · let p : LowerPair r := ⟨i,⟨j.val,hji'⟩⟩
    have hlow : lowerIndex p=j := Fin.ext rfl
    apply hp p
    rw [difference_eval,hlow]
    change linearProjection (t:ℝ) (u i)-linearProjection (t:ℝ) (u j)=0
    linarith

-- The scalar projection has a finite row norm. Its separation must be
-- preserved by the same error bound used for the vector code, not by another model.
theorem projection_close {d : ℕ} (t : ℝ) (u v : Work d) (e : ℝ)
    (h : ∀ j, |u j-v j|≤e) :
    |linearProjection t u-linearProjection t v|≤
      (∑ j : Fin d, |t^j.val|)*e := by
  simpa [linearProjection,A11.affineValue,rowSlope] using
    affine_close (fun j : Fin d => t^j.val) 0 u v e h

theorem approximate_projection_distinct {d : ℕ} (t : ℝ)
    (u v u' v' : Work d) (e : ℝ)
    (hu : ∀ j,|u' j-u j|≤e) (hv : ∀ j,|v' j-v j|≤e)
    (h : 2*(∑ j : Fin d,|t^j.val|)*e <
      |linearProjection t u-linearProjection t v|) :
    linearProjection t u'≠linearProjection t v' := by
  intro he
  have h1 := projection_close t u' u e hu
  have h2 := projection_close t v' v e hv
  have ht := abs_sub_le (linearProjection t u)
    (linearProjection t u') (linearProjection t v)
  rw [abs_sub_comm (linearProjection t u) (linearProjection t u'),he] at ht
  rw [he] at h1
  linarith

end
end LTIntRelease.LTabs.A11
