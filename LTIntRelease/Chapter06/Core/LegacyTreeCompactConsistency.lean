/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeExactKL

import Mathlib.Topology.Order.Compact

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology

open scoped BigOperators

noncomputable section

section Compact

variable {C : Type*} [Fintype C] [Nonempty C]

-- Compactness is only over the fixed finite candidate set and the
-- common compact rho interval. No fixed network width as eta→0.

theorem tree_compact_identification_gap (F : C→ℝ→ℝ)
    (R rho : ℝ) (c0 : C) (hr : rho∈Set.Icc 0 R)
    (hc : ∀ c,ContinuousOn (F c) (Set.Icc 0 R))
    (hp : ∀ c r,r∈Set.Icc 0 R→(c≠c0 ∨ r≠rho)→0<F c r)
    (e : ℝ) (he : 0<e) :
    ∃ gap:ℝ,0<gap ∧ ∀ c r,r∈Set.Icc 0 R→
      (c≠c0 ∨ e≤|r-rho|)→ gap≤F c r := by
  classical
  let bad (c : C) : Set ℝ := if c=c0 then
    Set.Icc 0 R ∩ {r:ℝ | e≤|r-rho|} else Set.Icc 0 R
  have hb (c : C) : bad c⊆Set.Icc 0 R := by
    intro r h
    by_cases h' : c=c0
    · exact (show r∈Set.Icc 0 R ∩ {r:ℝ|e≤|r-rho|} from by simpa [bad,h'] using h).1
    · simpa [bad,h'] using h
  have hclosed : IsClosed {r:ℝ|e≤|r-rho|} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  have hcomp (c : C) : IsCompact (bad c) := by
    by_cases h : c=c0
    · simpa [bad,h] using isCompact_Icc.inter_right hclosed
    · simpa [bad,h] using (isCompact_Icc : IsCompact (Set.Icc 0 R))
  have hpos (c : C) : ∀ r∈bad c,0<F c r := by
    intro r h
    apply hp c r (hb c h)
    by_cases hc' : c=c0
    · right
      have hdist : e≤|r-rho| := (show r∈Set.Icc 0 R ∩ {r:ℝ|e≤|r-rho|} from
        by simpa [bad,hc'] using h).2
      intro H
      subst r
      simp at hdist
      linarith
    · exact Or.inl hc'
  have H (c : C) := (hcomp c).exists_forall_le' ((hc c).mono (hb c)) (hpos c)
  choose g hg hg' using H
  obtain ⟨c,hcmin,hmin⟩:=Finset.exists_min_image (univ:Finset C) g univ_nonempty
  refine ⟨g c,hg c,?_⟩
  intro c' r hr' hbad
  have hm : r∈bad c' := by
    by_cases h : c'=c0
    · rcases hbad with hne|hd
      · exact (hne h).elim
      · simpa [bad,h] using And.intro hr' hd
    · simpa [bad,h] using hr'
  exact (hmin c' (mem_univ c')).trans (hg' c' r hm)

theorem tree_compact_identification_convergence (F : C→ℝ→ℝ)
    (R rho : ℝ) (c0 : C) (hr : rho∈Set.Icc 0 R)
    (hc : ∀ c,ContinuousOn (F c) (Set.Icc 0 R))
    (hp : ∀ c r,r∈Set.Icc 0 R→(c≠c0 ∨ r≠rho)→0<F c r)
    (cs : ℕ→C) (rs : ℕ→ℝ) (hrs : ∀ n,rs n∈Set.Icc 0 R)
    (hlim : Tendsto (fun n=>F (cs n) (rs n)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,cs n=c0) ∧ Tendsto rs atTop (𝓝 rho) := by
  constructor
  · obtain ⟨g,hg,H⟩:=tree_compact_identification_gap F R rho c0 hr hc hp 1 zero_lt_one
    filter_upwards [(tendsto_order.mp hlim).2 g hg] with n hn
    by_contra h
    exact (not_lt_of_ge (H (cs n) (rs n) (hrs n) (Or.inl h))) hn
  · apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨g,hg,H⟩:=tree_compact_identification_gap F R rho c0 hr hc hp e he
    obtain ⟨n0,hn0⟩:=eventually_atTop.mp ((tendsto_order.mp hlim).2 g hg)
    refine ⟨n0,fun n hn=>?_⟩
    rw [Real.dist_eq]
    by_contra! h
    exact (not_lt_of_ge (H (cs n) (rs n) (hrs n) (Or.inr h))) (hn0 n hn)

end Compact

section TreeFamily

variable {C : Type*} [Fintype C] [Nonempty C]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ t,learnedLeafCount (trees t)=N) (m : ℕ)

def treeFamilyMass (c : C) (rho : ℝ) : (Fin N→LearnedToken m)→ℝ :=
  learnedCommonTextMass N (trees c) (counts c) m rho

def treeFamilyKL (c0 : C) (rho0 : ℝ) (c : C) (rho : ℝ) : ℝ :=
  treeTextKL (treeFamilyMass N trees counts m c0 rho0)
    (treeFamilyMass N trees counts m c rho)

theorem tree_family_interval_positive (hm : 0< m) (R : ℝ) (hR : R<1)
    (c : C) (rho : ℝ) (hr : rho∈Set.Icc 0 R) (x : Fin N→LearnedToken m) :
    0<treeFamilyMass N trees counts m c rho x := by
  apply learned_common_mass_positive N (trees c) (counts c) m hm
  rw [abs_of_nonneg hr.1]
  exact hr.2.trans_lt hR

theorem tree_family_kl_continuous (hm : 0< m) (R : ℝ) (hR : R<1)
    (c0 : C) (rho0 : ℝ) (c : C) :
    ContinuousOn (treeFamilyKL N trees counts m c0 rho0 c) (Set.Icc 0 R) := by
  unfold treeFamilyKL
  apply tree_kl_continuous_on
  · intro x
    exact (learned_common_mass_continuous N (trees c) (counts c) m x).continuousOn
  · exact fun r hr x=>tree_family_interval_positive N trees counts m hm R hR c r hr x

theorem tree_family_kl_nonnegative (hm : 0< m) (R : ℝ) (hR : R<1)
    (c0 c : C) (rho0 rho : ℝ) (h0 : rho0∈Set.Icc 0 R) (hr : rho∈Set.Icc 0 R) :
    0≤treeFamilyKL N trees counts m c0 rho0 c rho := by
  unfold treeFamilyKL
  apply tree_kl_nonnegative
  · exact tree_family_interval_positive N trees counts m hm R hR c0 rho0 h0
  · exact tree_family_interval_positive N trees counts m hm R hR c rho hr
  · exact learned_common_mass_total N (trees c0) (counts c0) m hm rho0
  · exact learned_common_mass_total N (trees c) (counts c) m hm rho

theorem tree_family_kl_unique (hm : 0< m) (R rho0 : ℝ) (hR : R<1)
    (c0 c : C) (h0 : rho0∈Set.Icc 0 R) (hpos : 0<rho0)
    (rho : ℝ) (hr : rho∈Set.Icc 0 R)
    (i0 j0 : Fin N) (D : C→Fin N→Fin N→ℕ)
    (hD : ∀ t i j,D t i j=learnedPathDistance
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm i))
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm j)))
    (hsib : ∀ t,D t i0 j0=2)
    (hinj : ∀ t t', (∀ i j,D t i j=D t' i j)→t=t') :
    treeFamilyKL N trees counts m c0 rho0 c rho=0 ↔ c=c0 ∧ rho=rho0 := by
  unfold treeFamilyKL
  rw [tree_kl_eq_zero_iff _
    _ (tree_family_interval_positive N trees counts m hm R hR c0 rho0 h0)
    (tree_family_interval_positive N trees counts m hm R hR c rho hr)
    (learned_common_mass_total N (trees c0) (counts c0) m hm rho0)
    (learned_common_mass_total N (trees c) (counts c) m hm rho)]
  constructor
  · intro h
    have H := learned_token_law_identifies N trees counts m hm i0 j0 D hD hsib hinj
      c0 c rho0 rho ⟨hpos,h0.2.trans_lt hR⟩ hr.1 (congrFun h)
    exact ⟨H.1.symm,H.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem tree_family_selection_consistency (hm : 0< m) (R rho0 : ℝ) (hR : R<1)
    (c0 : C) (h0 : rho0∈Set.Icc 0 R) (hpos : 0<rho0)
    (i0 j0 : Fin N) (D : C→Fin N→Fin N→ℕ)
    (hD : ∀ t i j,D t i j=learnedPathDistance
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm i))
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm j)))
    (hsib : ∀ t,D t i0 j0=2)
    (hinj : ∀ t t',(∀ i j,D t i j=D t' i j)→t=t')
    (cs : ℕ→C) (rs : ℕ→ℝ) (hrs : ∀ n,rs n∈Set.Icc 0 R)
    (hlim : Tendsto (fun n=>treeFamilyKL N trees counts m c0 rho0 (cs n) (rs n))
      atTop (𝓝 0)) :
    (∀ᶠ n in atTop,cs n=c0) ∧ Tendsto rs atTop (𝓝 rho0) := by
  apply tree_compact_identification_convergence _ R rho0 c0 h0
    (tree_family_kl_continuous N trees counts m hm R hR c0 rho0) _ cs rs hrs hlim
  intro c r hr hbad
  have hge := tree_family_kl_nonnegative N trees counts m hm R hR c0 c rho0 r h0 hr
  apply lt_of_le_of_ne hge
  intro hz
  have H := (tree_family_kl_unique N trees counts m hm R rho0 hR c0 c h0 hpos
    r hr i0 j0 D hD hsib hinj).mp hz.symm
  exact hbad.elim (fun h=>h H.1) (fun h=>h H.2)

end TreeFamily

end

end LTIntRelease.LTInt.P05

