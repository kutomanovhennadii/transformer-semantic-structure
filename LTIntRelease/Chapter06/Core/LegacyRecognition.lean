/- Formation and reuse of semantic structures.
In the paper: Section 6.1; Appendix G.3.
Related paper statements: Lemma 562, Proposition 826, Corollary 827. -/
import LTIntRelease.Chapter06.Core.LegacyRead

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Late

variable {A : Type*} [Fintype A]

end Late

section Phase

variable {Ω A S J : Type*} [Fintype Ω] [DecidableEq Ω]
  [DecidableEq A] [DecidableEq S] [Fintype J]

def typeEvent (pt : Ω→S) (p : S) : Finset Ω :=
  univ.filter (fun w=>pt w=p)

theorem phase_cell_cylinder (Y : Ω→List A) (w : Ω) (t : ℕ)
    (ht : t≤(Y w).length) :
    cellOf (prefObs Y) t w=cyl Y ((Y w).take t) := by
  ext v
  simp only [cellOf,prefObs,cyl,mem_filter,mem_univ,true_and]
  rw [List.prefix_iff_eq_take,List.length_take,min_eq_left ht]
  simp [eq_comm]

/- Paper: Lemma 562 "Contribution of repetitions" (Section 6.1). -/
theorem cylinder_type_mass (mu : Ω→ℝ) (Y : Ω→List A) (pt : Ω→S)
    (p : S) (x : List A) :
    ∑ w∈cyl Y x ∩ typeEvent pt p,mu w=typeMass mu Y pt x p := by
  unfold typeMass
  congr 1
  ext w
  simp [typeEvent]

/- Paper: Proposition 826 "Recognition by tests" (Appendix G.3). -/
theorem actual_phase_posterior (mu : Ω→ℝ) (Y : Ω→List A) (pt : Ω→S)
    (p : S) (w : Ω) (t : ℕ) (ht : t≤(Y w).length) :
    postAt mu Y (typeEvent pt p) t w=postType mu Y pt ((Y w).take t) p := by
  unfold postAt postType cylP
  rw [phase_cell_cylinder Y w t ht,cylinder_type_mass]

def phaseRecognized (Cs : S→Set (J→ℝ)) (E : J→ℝ) (p : S) : Prop :=
  ∀ q,q≠p→Metric.infDist E (Cs p)<Metric.infDist E (Cs q)

/- Paper: Proposition 826 "Recognition by tests" (Appendix G.3);
   Corollary 827 "Preservation of recognition" (Appendix G.3). -/
theorem actual_phase_type_margin (mu : Ω→ℝ) (Y : Ω→List A) (pt : Ω→S)
    (hmu : ∀ w,0≤ mu w) (Bt : J→Finset Ω) (x : List A)
    (hx : 0<cylP mu Y x) (Cs : S→Set (J→ℝ)) (p : S)
    (hp : (fun j=>condLaw mu Y pt x p (Bt j))∈Cs p)
    (hne : ∀ q,(Cs q).Nonempty)
    (γ ε η : ℝ)
    (hsep : ∀ q q',q≠q'→∀ y∈Cs q,∀ z∈Cs q',γ≤dist y z)
    (hr : 1-ε≤postType mu Y pt x p) (E : J→ℝ)
    (hE : dist E (fun j=>condP mu Y x (Bt j))≤η)
    (hgap : 2*(ε+η)<γ) :
    phaseRecognized Cs E p := by
  intro q hq
  exact type_tests_unique Y pt hmu Bt x hx Cs p hp hne hsep hr E hE hgap q hq

-- Only genuinely reached phases are included; no evaluation after
-- EOS. Positive probability histories have positive cylinder mass.

open scoped Classical in

/- Paper: Corollary 827 "Preservation of recognition" (Appendix G.3). -/
theorem stable_observed_type
    (mu : Ω→ℝ) (Y : Ω→List A) (pt : Ω→S) (hmu : ∀ w,0≤ mu w)
    (p : S) (x : List A) (hx : 0<cylP mu Y x)
    (ε δ η γ : ℝ) (hδ : 0<δ) (hgap : 2*(δ+η)<γ)
    (hr : 1-ε≤postType mu Y pt x p) (N : ℕ)
    (Bt : ℕ→List A→J→Finset Ω)
    (Cs : ℕ→List A→S→Set (J→ℝ))
    (E : ℕ→List A→J→ℝ)
    (hphase : ∀ w∈cyl Y x,0< mu w→∀ t∈Finset.Icc x.length N,
      t≤(Y w).length→
      let y := (Y w).take t
      0<cylP mu Y y ∧
      (fun j=>condLaw mu Y pt y p (Bt t y j))∈Cs t y p ∧
      (∀ q,(Cs t y q).Nonempty) ∧
      (∀ q q',q≠q'→∀ a∈Cs t y q,∀ b∈Cs t y q',γ≤dist a b) ∧
      dist (E t y) (fun j=>condP mu Y y (Bt t y j))≤η) :
    let good := fun w=>∀ t∈Finset.Icc x.length N,t≤(Y w).length→
      phaseRecognized (Cs t ((Y w).take t)) (E t ((Y w).take t)) p
    1-ε/δ≤(∑ w∈(cyl Y x).filter good,mu w)/cylP mu Y x := by
  classical
  dsimp only
  let good := fun w=>∀ t∈Finset.Icc x.length N,t≤(Y w).length→
    phaseRecognized (Cs t ((Y w).take t)) (E t ((Y w).take t)) p
  let hit := fun w=>∃ t∈Finset.Icc x.length N,postAt mu Y (typeEvent pt p) t w≤1-δ
  have hr' : 1-ε≤(∑ w∈cyl Y x∩typeEvent pt p,mu w)/cylP mu Y x := by
    rw [cylinder_type_mass]
    exact hr
  have hbad := early_recognition_stable Y hmu (typeEvent pt p) x hx hδ hr' N
  have hgood : ∀ w∈cyl Y x,0< mu w→¬hit w→ good w := by
    intro w hw hm hh t ht hl
    obtain ⟨hy,hp,hne,hsep,hE⟩:=hphase w hw hm t ht hl
    have hpost : 1-δ≤postType mu Y pt ((Y w).take t) p := by
      rw [← actual_phase_posterior mu Y pt p w t hl]
      exact (lt_of_not_ge (fun h=>hh ⟨t,ht,h⟩)).le
    exact actual_phase_type_margin mu Y pt hmu (Bt t ((Y w).take t))
      ((Y w).take t) hy (Cs t ((Y w).take t)) p hp hne γ δ η hsep
      hpost (E t ((Y w).take t)) hE hgap
  have hmass : cylP mu Y x≤
      (∑ w∈(cyl Y x).filter good,mu w)+(∑ w∈(cyl Y x).filter hit,mu w) := by
    unfold cylP
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w hw
    change mu w ≤ (if good w then mu w else 0) + (if hit w then mu w else 0)
    by_cases hg : good w
    · rw [if_pos hg]
      split <;> linarith [hmu w]
    · rw [if_neg hg, zero_add]
      split
      · exact le_rfl
      · rename_i hh
        exact le_of_not_gt (fun hp => hg (hgood w hw hp hh))
  have hh := (div_le_div_of_nonneg_right hmass hx.le)
  rw [div_self hx.ne',add_div] at hh
  change (∑ w∈(cyl Y x).filter hit,mu w)/cylP mu Y x≤ε/δ at hbad
  change 1-ε/δ≤(∑ w∈(cyl Y x).filter good,mu w)/cylP mu Y x
  linarith

end Phase

end

end LTIntRelease.LTInt.P05

