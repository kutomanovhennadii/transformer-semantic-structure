/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 649. -/
import LTIntRelease.Chapter06.Core.FullClassMoment

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section ActualM
variable {X S I C J E H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- M uses the actual admissible neutral state and the same continuation.
-- Only radial segment membership is required, not global convexity.
theorem actual_neutral_M {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hr : ∀ i,weightedMean (fun x=>mu x*h i x) M.residual=0)
    (coord : J→E→ₗ[ℝ] ℝ) (b : J→E)
    (he : ∀ u:E,u=∑ j,coord j u • b j)
    (hseg : ∀ x t c,t∈Icc (0:ℝ) 1→(M.z0+t • M.residual x,c)∈M.D)
    (G : C→E→H) (DG : C→E→E→L[ℝ] H)
    (DDG : C→E→E→L[ℝ] (E→L[ℝ] H))
    (DDDG : C→E→E→L[ℝ] (E→L[ℝ] (E→L[ℝ] H)))
    (hG : ∀ c z (hz : (z,c)∈M.D),G c z=M.comp ⟨(z,c),hz⟩)
    (h1 : ∀ c u,(u,c)∈M.D→HasFDerivAt (G c) (DG c u) u)
    (h2 : ∀ c u,(u,c)∈M.D→HasFDerivAt (DG c) (DDG c u) u)
    (h3 : ∀ c u,(u,c)∈M.D→HasFDerivAt (DDG c) (DDDG c u) u)
    (K : C→ℝ) (hK : ∀ c,0≤K c)
    (hbound : ∀ c u,(u,c)∈M.D→∀ v,‖DDDG c u v v v‖≤K c*‖v‖^3) :
    ∃ rem : X→C→H,
      (∀ x c,‖rem x c‖≤K c*‖M.residual x‖^3/6) ∧
      (∀ x,directionalProjection mu h nu (mixedResponse M none) x=
        (1/2:ℝ) • contextCentered nu (secondMomentRead mu h M.residual
          (fun u j=>coord j u) b (fun c=>DDG c M.z0) x)+
          directionalProjection mu h nu rem x) ∧
      weightedRMS mu (directionalProjection mu h nu (mixedResponse M none))≤
        (1/2:ℝ)*weightedRMS mu (fun x=>contextCentered nu
          (secondMomentRead mu h M.residual (fun u j=>coord j u) b
            (fun c=>DDG c M.z0) x))+
        Real.sqrt (∑ c,nu c*(K c)^2)*
          Real.sqrt (∑ x,mu x*‖M.residual x‖^6)/6 := by
  let D : Set E := {z | ∀ c,(z,c)∈M.D}
  have hW : ∀ x c,mixedResponse M none x c=G c (M.z0+M.residual x) := by
    intro x c
    have hp : (M.z0+M.residual x,c)∈M.D := by
      simpa [M.neutral] using M.valid none x c
    rw [hG c _ hp]
    unfold mixedResponse
    congr 1
    apply Subtype.ext
    simp [M.neutral]
  exact proposition_M_projected_taylor mu h nu hmu hn hn1 hc ho M.residual hr
    (fun u j=>coord j u) b he D M.z0
    (fun x t ht c=>hseg x t c ht) G DG DDG DDDG
    (fun c u hu=>h1 c u (hu c))
    (fun c u hu=>h2 c u (hu c))
    (fun c u hu=>h3 c u (hu c)) K hK
    (fun c u hu=>hbound c u (hu c)) (mixedResponse M none) hW

theorem physical_residual_coordinate_center
    (sigma : X→S) (mu : X→ℝ) (r : X→E)
    (hr : ∀ s,classAverage sigma mu r s=0)
    (coord : J→E→ₗ[ℝ] ℝ) (s : S) (j : J) :
    classAverage sigma mu (fun x=>coord j (r x)) s=0 := by
  rw [classAverage_linear sigma mu r (coord j) s,hr s,map_zero]

end ActualM

section ClassResidualSubstitution
variable {X S D : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D]

-- The context expectation may be included inside the scalar loss psi;
-- no linearity or Lipschitz property of the underlying reader is used.
def naturalClassResidualLoss (mu : X→ℝ) (sigma : X→S)
    (R : X→D) (psi : S→D→ℝ) : ℝ :=
  weightedMean mu (fun x=>psi (sigma x) (R x))

def swappedClassResidualLoss (mu : X→ℝ) (sigma : X→S)
    (R : X→D) (psi : S→D→ℝ) : ℝ :=
  weightedMean (classMass sigma mu)
    (fun s=>weightedMean mu (fun x=>psi s (R x)))

theorem natural_class_residual_loss_law (mu : X→ℝ)
    (sigma : X→S) (R : X→D) (psi : S→D→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0) :
    naturalClassResidualLoss mu sigma R psi=
      weightedMean (classMass sigma mu)
        (fun s=>weightedMean (residualClassLaw mu sigma R s) (psi s)) := by
  unfold naturalClassResidualLoss
  rw [← average_over_classes sigma mu (fun x=>psi (sigma x) (R x)) hm]
  unfold weightedMean
  apply Finset.sum_congr rfl
  intro s hs
  dsimp only
  rw [show (∑ d,residualClassLaw mu sigma R s d • psi s d)=
      classAverage sigma mu (fun x=>psi s (R x)) s from
        residualClassLaw_mean mu sigma R (psi s) s]
  congr 1
  unfold classAverage classSum
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s <;> simp [he]

theorem swapped_class_residual_loss_law (mu : X→ℝ)
    (sigma : X→S) (R : X→D) (psi : S→D→ℝ) :
    swappedClassResidualLoss mu sigma R psi=
      weightedMean (classMass sigma mu)
        (fun s=>weightedMean (residualLaw mu R) (psi s)) := by
  unfold swappedClassResidualLoss
  simp_rw [residualLaw_mean mu R]

theorem independent_donor_recipient_loss (mu : X→ℝ)
    (sigma : X→S) (R : X→D) (psi : S→D→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0) :
    weightedMean mu (fun y=>weightedMean mu (fun x=>psi (sigma y) (R x)))=
      swappedClassResidualLoss mu sigma R psi := by
  let F := fun s=>weightedMean mu (fun x=>psi s (R x))
  change weightedMean mu (fun y=>F (sigma y))=_
  rw [← average_over_classes sigma mu (fun y=>F (sigma y)) hm]
  unfold swappedClassResidualLoss weightedMean
  apply Finset.sum_congr rfl
  intro s hs
  rw [classAverage_class_function sigma mu F s (hm s)]
  rfl

-- Exact RMS equality for nonnegative squared loss. In fact the
-- equality of expectations holds for any finite scalar loss.
theorem independent_residual_substitution_loss (mu : X→ℝ)
    (sigma : X→S) (R : X→D) (psi : S→D→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hind : ∀ s,residualClassLaw mu sigma R s=residualLaw mu R) :
    swappedClassResidualLoss mu sigma R psi=naturalClassResidualLoss mu sigma R psi := by
  rw [swapped_class_residual_loss_law,natural_class_residual_loss_law mu sigma R psi hm]
  simp_rw [hind]

/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem independent_residual_substitution_rms (mu : X→ℝ)
    (sigma : X→S) (R : X→D) (psi : S→D→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hind : ∀ s,residualClassLaw mu sigma R s=residualLaw mu R) :
    Real.sqrt (weightedMean mu
      (fun y=>weightedMean mu (fun x=>psi (sigma y) (R x))))=
      Real.sqrt (naturalClassResidualLoss mu sigma R psi) := by
  rw [independent_donor_recipient_loss mu sigma R psi hm,
      independent_residual_substitution_loss mu sigma R psi hm hind]

theorem residual_mass_positive_at (mu : X→ℝ) (R : X→D)
    (hmu : ∀ x,0< mu x) (x : X) :
    0<residualLaw mu R (R x) := by
  classical
  unfold residualLaw classMass classSum
  have hh : (if R x=R x then mu x else 0)≤
      ∑ y,if R y=R x then mu y else 0 :=
    Finset.single_le_sum (f:=fun y=>if R y=R x then mu y else 0)
      (fun y _=>by dsimp only; split; exact (hmu y).le; exact le_rfl) (Finset.mem_univ x)
  simp only [if_pos rfl] at hh
  exact (hmu x).trans_le hh

theorem nonzero_conditional_residual_witness (mu : X→ℝ) (sigma : X→S)
    (R : X→D) (s : S) (d : D)
    (h : residualClassLaw mu sigma R s d≠0) :
    ∃ x,sigma x=s ∧ R x=d := by
  classical
  by_contra hn
  push_neg at hn
  have hz : classSum sigma (fun x=>if R x=d then mu x else 0) s=0 := by
    unfold classSum
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hs : sigma x=s
    · have hd := hn x hs
      simp [hs,hd]
    · simp [hs]
  exact h (by simp [residualClassLaw,hz])

end ClassResidualSubstitution

section NaturalSupport
variable {X S D C E : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [AddCommMonoid E]

-- Unlike MarkedMix, this lemma assumes ONLY natural admissibility.
-- Equal support, not equal probabilities, gives a natural witness.
-- Neutral deletion is deliberately not included in this conclusion.
/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem natural_support_realizes_mixed
    (mu : X→ℝ) (sigma : X→S) (R : X→D) (e : D→E)
    (hmu : ∀ x,0< mu x)
    (hsupp : ∀ s d,residualLaw mu R d≠0→ residualClassLaw mu sigma R s d≠0)
    (z0 : E) (J : S→E) (Z : X→E)
    (hZ : ∀ x,Z x=z0+J (sigma x)+e (R x))
    (V : Set (E×C)) (hV : ∀ x c,(Z x,c)∈V)
    (s : S) (x : X) (c : C) :
    ∃ y,sigma y=s ∧ R y=R x ∧ Z y=z0+J s+e (R x) ∧
      (z0+J s+e (R x),c)∈V := by
  obtain ⟨y,hy,hR⟩ := nonzero_conditional_residual_witness mu sigma R s (R x)
    (hsupp s (R x) (ne_of_gt (residual_mass_positive_at mu R hmu x)))
  have heq : Z y=z0+J s+e (R x) := by rw [hZ y,hy,hR]
  exact ⟨y,hy,hR,heq,heq ▸ hV y c⟩

end NaturalSupport
end
end LTIntRelease.LTInt.P05
