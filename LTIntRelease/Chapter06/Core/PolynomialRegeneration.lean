/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 643. -/
import LTIntRelease.Chapter06.Core.ExactRegenerationMaximum

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section FullSpan
variable {X S I D : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem residualDirection_indicator_integral (mu : X→ℝ) (f : X→ℝ)
    (R : X→D) (d : D) :
    residualDirection mu f R d=weightedMean (fun x=>mu x*f x)
      (fun x=>if R x=d then (1:ℝ) else 0) := by
  unfold residualDirection residualLaw classMass classSum weightedMean
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : R x=d <;> simp [he,smul_eq_mul]

theorem full_class_basis_signed_zero
    (mu : X→ℝ) (sigma : X→S) (k : I→S→ℝ) (R : X→D)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,classMass sigma mu s≠0)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (hspan : ∀ f : S→ℝ,(∑ s,classMass sigma mu s*f s=0)→
      ∃ a : I→ℝ,f=basisSynthesis k a) :
    (∀ i,residualDirection mu (fun x=>k i (sigma x)) R=0) ↔
      (∀ s,residualClassLaw mu sigma R s=residualLaw mu R) := by
  rw [← X_full_class_signed_characterization mu sigma R hmu1 hm]
  constructor
  · intro hz f hf
    obtain ⟨a,ha⟩ := hspan f hf
    let h := fun i x=>k i (sigma x)
    have hfa : (fun x=>f (sigma x))=basisSynthesis h a := by
      funext x
      exact congrFun ha (sigma x)
    funext d
    rw [residualDirection_indicator_integral,
      basisCoeff_test_expansion mu h (fun x=>f (sigma x)) a hfa]
    have hh : ∀ i,basisCoeff mu h (fun x=>if R x=d then (1:ℝ) else 0) i=0 := by
      intro i
      change weightedMean (fun x=>mu x*h i x)
        (fun x=>if R x=d then (1:ℝ) else 0)=0
      rw [← residualDirection_indicator_integral]
      exact congrFun (hz i) d
    simp [hh]
  · intro h i
    exact h (k i) (hc i)

end FullSpan

section PolynomialMoments
variable {X I C J H : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype C] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Coordinates of the kth tensor moment are products of k coordinates.
-- Lists permit repeated coordinates and the empty (constant) monomial.
def residualMonomial (l : List J) (z : J→ℝ) : ℝ :=
  (l.map z).prod

def monomialCoeff (mu : X→ℝ) (h : I→X→ℝ) (r : X→J→ℝ)
    (i : I) (l : List J) : ℝ :=
  ∑ x,mu x*h i x*residualMonomial l (r x)

def PolynomialResponse (r : X→J→ℝ) (m : ℕ) (F : X→C→H) : Prop :=
  ∃ L : Finset (List J),∃ A : C→List J→H,
    (∀ l∈L,l.length≤ m) ∧
    ∀ x c,F x c=∑ l∈L,residualMonomial l (r x) • A c l

theorem monomial_constant_linear_zero (mu : X→ℝ) (h : I→X→ℝ)
    (r : X→J→ℝ)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hr : ∀ i j,∑ x,mu x*h i x*r x j=0)
    (i : I) (l : List J) (hl : l.length≤1) :
    monomialCoeff mu h r i l=0 := by
  cases l with
  | nil => simpa [monomialCoeff,residualMonomial] using hc i
  | cons j l =>
    cases l with
    | nil => simpa [monomialCoeff,residualMonomial] using hr i j
    | cons k l => simp at hl

theorem polynomial_response_coefficient (mu : X→ℝ) (h : I→X→ℝ)
    (r : X→J→ℝ) (L : Finset (List J)) (A : C→List J→H)
    (F : X→C→H)
    (hF : ∀ x c,F x c=∑ l∈L,residualMonomial l (r x) • A c l)
    (i : I) (c : C) :
    basisCoeff mu h (fun x=>F x c) i=
      ∑ l∈L,monomialCoeff mu h r i l • A c l := by
  unfold basisCoeff weightedMean
  simp_rw [hF,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [← Finset.sum_smul]
  rfl

theorem polynomial_response_zero_of_moments (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (r : X→J→ℝ) (m : ℕ)
    (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hr : ∀ i j,∑ x,mu x*h i x*r x j=0)
    (hm : ∀ i l,2≤l.length→l.length≤ m→monomialCoeff mu h r i l=0)
    (F : X→C→H) (hF : PolynomialResponse r m F) :
    weightedRMS mu (directionalProjection mu h nu F)=0 := by
  obtain ⟨L,A,hL,hF⟩ := hF
  have hzero : ∀ i c,basisCoeff mu h (fun x=>F x c) i=0 := by
    intro i c
    rw [polynomial_response_coefficient mu h r L A F hF i c]
    apply Finset.sum_eq_zero
    intro l hl
    have hz : monomialCoeff mu h r i l=0 := by
      by_cases he : l.length≤1
      · exact monomial_constant_linear_zero mu h r hc hr i l he
      · exact hm i l (by omega) (hL l hl)
    rw [hz,zero_smul]
  rw [directionalProjection_norm mu h nu hmu ho]
  unfold directionalTable
  simp_rw [hzero]
  have he : (fun _ : I=>contextCentered nu (fun _ : C=>(0:H)))=0 := by
    funext i
    ext c
    simp [contextCentered,weightedCenter,weightedMean,weightedL2_apply]
  rw [he]
  rw [norm_eq_zero]
  ext i c
  simp [weightedL2_apply]

theorem identity_residualDirection (mu : X→ℝ) (f : X→ℝ) (x : X) :
    residualDirection mu f (id : X→X) x=mu x*f x := by
  classical
  simp [residualDirection,residualLaw,classMass,classSum]

-- Necessity and sufficiency. In the vector-valued case the
-- sufficient direction is polynomial_response_zero_of_moments.
-- Necessity uses a single free scalar output and one contrast.
/- Paper: Theorem 643 "When no continuation distinguishes the classes" (Section 6.7). -/
theorem X_polynomial_moment_characterization
    (mu : X→ℝ) (h : I→X→ℝ) (nu t : C→ℝ)
    (r : X→J→ℝ) (m : ℕ)
    (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hr : ∀ i j,∑ x,mu x*h i x*r x j=0)
    (hn : ∀ c,0≤nu c) (ht0 : ∑ c,nu c*t c=0)
    (ht1 : ∑ c,nu c*(t c)^2=1) :
    (∀ F : X→C→ℝ,PolynomialResponse r m F→
      weightedRMS mu (directionalProjection mu h nu F)=0) ↔
      (∀ i l,2≤l.length→l.length≤ m→monomialCoeff mu h r i l=0) := by
  constructor
  · intro hz i l h2 hl
    let F : X→C→ℝ := fun x c=>t c*residualMonomial l (r x)
    have hF : PolynomialResponse r m F := by
      refine ⟨{l},fun c _=>t c,?_,?_⟩
      · intro k hk
        have he : k=l := Finset.mem_singleton.mp hk
        simpa [he] using hl
      · intro x c
        simp [F,smul_eq_mul,mul_comm]
    have hh := hz F hF
    rw [directionalProjection_norm mu h nu hmu ho] at hh
    have he := directional_scalar_test_energy mu h nu t hn ht0 ht1
      (id : X→X) (fun x=>residualMonomial l (r x))
    change ‖directionalTable mu h nu F‖^2=_ at he
    rw [hh,zero_pow (by decide : (2:ℕ)≠0)] at he
    simp_rw [identity_residualDirection] at he
    change (0:ℝ)=∑ j,(monomialCoeff mu h r j l)^2 at he
    have hi : (monomialCoeff mu h r i l)^2≤∑ j,(monomialCoeff mu h r j l)^2 :=
      Finset.single_le_sum (fun j _=>sq_nonneg (monomialCoeff mu h r j l)) (Finset.mem_univ i)
    rw [← he] at hi
    nlinarith
  · intro hmom F hF
    exact polynomial_response_zero_of_moments mu h nu r m hmu ho hc hr hmom F hF

end PolynomialMoments
end
end LTIntRelease.LTInt.P05
