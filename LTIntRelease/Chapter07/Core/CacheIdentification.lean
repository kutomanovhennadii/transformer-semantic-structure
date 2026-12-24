/- Semantic invariants and carriers.
In the paper: Appendix H.2.
Related paper statements: Definition 847, Proposition 848. -/
import LTIntRelease.Chapter07.Core.CacheFactor

namespace LTIntRelease.LTInt.P06

open Finset

variable {J : Type*} [DecidableEq J]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The induction uses no rank hypothesis beyond separation of the
-- actual scalar nodes on the finite support.

theorem finite_moments_zero
    (s : Finset J) (x : J → ℝ) (c : J → E)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j)
    (hm : ∀ k : ℕ, k < s.card → ∑ i ∈ s, (x i)^k • c i = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have hinjs : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j :=
      fun i hi j hj h => hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h
    let c' : J → E := fun i => (x i-x a) • c i
    have hms : ∀ k : ℕ, k < s.card → ∑ i ∈ s, (x i)^k • c' i = 0 := by
      intro k hk
      have h0 := hm k (by rw [Finset.card_insert_of_not_mem ha]; omega)
      have h1 := hm (k+1) (by rw [Finset.card_insert_of_not_mem ha]; omega)
      have hs : ∑ i ∈ insert a s, (x i)^k • c' i =
          ∑ i ∈ s, (x i)^k • c' i := by
        rw [Finset.sum_insert ha]
        simp [c']
      have ht : ∀ i : J, (x i)^k • c' i =
          (x i)^(k+1) • c i - x a • ((x i)^k • c i) := by
        intro i
        dsimp [c']
        rw [smul_smul,smul_smul,← sub_smul]
        congr 1
        rw [pow_succ]
        ring
      rw [← hs]
      calc
        _ = ∑ i ∈ insert a s,
            ((x i)^(k+1) • c i - x a • ((x i)^k • c i)) :=
          Finset.sum_congr rfl (fun i _ => ht i)
        _ = 0 := by
          rw [Finset.sum_sub_distrib,← Finset.smul_sum,h0,h1,smul_zero,sub_zero]
    have hc' := ih c' hinjs hms
    have hc : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hne : x i-x a ≠ 0 := by
        intro h
        have he : x i = x a := sub_eq_zero.mp h
        have e := hinj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) he
        exact ha (e ▸ hi)
      have h := congrArg (fun z : E => (x i-x a)⁻¹ • z) (hc' i hi)
      simpa [c',smul_smul,hne] using h
    have hzero := hm 0 (by rw [Finset.card_insert_of_not_mem ha]; omega)
    have hs0 : ∑ i ∈ s, c i = 0 := Finset.sum_eq_zero hc
    simp only [pow_zero,one_smul,Finset.sum_insert ha,hs0,add_zero] at hzero
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hzero
    · exact hc i hi

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2);
   Proposition 848 "Identification of the measures from the numerator and the denominator" (Appendix H.2). -/
theorem finite_moments_identify
    (s : Finset J) (x : J → ℝ) (c d : J → E)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j)
    (hm : ∀ k : ℕ, k < s.card →
      ∑ i ∈ s, (x i)^k • c i = ∑ i ∈ s, (x i)^k • d i) :
    ∀ i ∈ s,c i = d i := by
  have hz : ∀ k : ℕ, k < s.card →
      ∑ i ∈ s, (x i)^k • (c i-d i) = 0 := by
    intro k hk
    simp only [smul_sub,Finset.sum_sub_distrib,hm k hk,sub_self]
  intro i hi
  exact sub_eq_zero.mp (finite_moments_zero s x (fun j => c j-d j) hinj hz i hi)

-- Use a fixed separating direction of the actual keys. The scalar
-- coordinates here are contractions of the declared tensor moments.

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2);
   Proposition 848 "Identification of the measures from the numerator and the denominator" (Appendix H.2). -/
theorem cache_moments_identify [Fintype J]
    (x : J → ℝ) (c d : J → E) (hinj : Function.Injective x)
    (n : ℕ) (hr : Fintype.card J ≤ 2*n)
    (hm : ∀ k : ℕ, k < 2*n → ∑ i : J, (x i)^k • c i =
      ∑ i : J, (x i)^k • d i) :
    c = d := by
  funext i
  apply finite_moments_identify (Finset.univ : Finset J) x c d
    (fun i _ j _ h => hinj h) _ i (Finset.mem_univ i)
  intro k hk
  apply hm k
  rw [Finset.card_univ] at hk
  omega

-- For the open-query proof, derivatives at q₀ give moments with
-- coefficients multiplied by a nonzero scalar exp⟨q₀,k⟩.

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2);
   Proposition 848 "Identification of the measures from the numerator and the denominator" (Appendix H.2). -/
theorem weighted_moment_identify [Fintype J]
    (x w : J → ℝ) (c d : J → E)
    (hx : Function.Injective x) (hw : ∀ i,w i ≠ 0)
    (hm : ∀ k : ℕ,k < Fintype.card J →
      ∑ i : J,(x i)^k • (w i • c i) =
      ∑ i : J,(x i)^k • (w i • d i)) :
    c = d := by
  have he : ∀ i, w i • c i = w i • d i := by
    intro i
    apply finite_moments_identify (Finset.univ : Finset J) x
      (fun j => w j • c j) (fun j => w j • d j)
      (fun i _ j _ h => hx h) _ i (Finset.mem_univ i)
    intro k hk
    simpa using hm k (by simpa using hk)
  funext i
  have h := congrArg (fun z : E => (w i)⁻¹ • z) (he i)
  simpa [smul_smul,hw i] using h

end LTIntRelease.LTInt.P06

