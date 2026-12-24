/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 394, items 4 to 6: the
entropy). They are not statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Definitions

namespace LTIntRelease.LTInt.Ch4
open Finset
open scoped Classical
noncomputable section

/-! ### An elementary bound for the entropy of a split class -/

section Binary

theorem hasDerivAt_split {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x * Real.log (x + b) - x * Real.log x)
      (Real.log (x + b) + x / (x + b) - (Real.log x + 1)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log (x + b))
      (1 * Real.log (x + b) + x * (1 / (x + b))) x := by
    have := (hasDerivAt_id x).mul (((hasDerivAt_id x).add_const b).log (by simp; positivity))
    simpa using this
  have h2 := Real.hasDerivAt_mul_log hx.ne'
  have h3 := h1.sub h2
  convert h3 using 1
  ring

theorem split_mono {b s t : ℝ} (hb : 0 < b) (hs : 0 < s) (hst : s ≤ t) :
    s * Real.log ((s + b) / s) ≤ t * Real.log ((t + b) / t) := by
  have hmono : MonotoneOn (fun x : ℝ => x * Real.log (x + b) - x * Real.log x) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_split hb hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hasDerivAt_split hb hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_split hb hx).deriv]
      have hxb : 0 < x + b := by linarith [hx.out]
      have hx0 : 0 < x := hx
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hxb hx0)
      rw [inv_div, Real.log_div hxb.ne' hx0.ne'] at h1
      have h2 : 1 - x / (x + b) = b / (x + b) := by field_simp
      have h3 : x / (x + b) - 1 = - (b / (x + b)) := by field_simp
      nlinarith [h1, h2, h3]
  have key : ∀ x : ℝ, 0 < x → x * Real.log ((x + b) / x) =
      x * Real.log (x + b) - x * Real.log x := by
    intro x hx
    rw [Real.log_div (by linarith) hx.ne', mul_sub]
  rw [key s hs, key t (lt_of_lt_of_le hs hst)]
  exact hmono hs (lt_of_lt_of_le hs hst) hst

theorem binary_lower {u x y : ℝ} (hu : 0 < u) (hx : u ≤ x) (hy : u ≤ y) :
    2 * u * Real.log 2 ≤ x * Real.log ((x + y) / x) + y * Real.log ((x + y) / y) := by
  have hxpos : 0 < x := lt_of_lt_of_le hu hx
  have hypos : 0 < y := lt_of_lt_of_le hu hy
  have h2 : ∀ {z : ℝ}, u ≤ z → u * Real.log 2 ≤ u * Real.log ((u + z) / u) := by
    intro z hz
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ?_) hu.le
    rw [le_div_iff₀ hu]
    linarith
  have h1 : u * Real.log ((u + y) / u) ≤ x * Real.log ((x + y) / x) :=
    split_mono hypos hu hx
  have h1' : u * Real.log ((u + x) / u) ≤ y * Real.log ((y + x) / y) :=
    split_mono hxpos hu hy
  rw [add_comm y x] at h1'
  have := h2 hy
  have := h2 hx
  linarith

end Binary

/-! ### The entropies as sums over labels -/

section Labels

variable {D : Type*} [Fintype D]

theorem classMass_pos_of {ν : D → ℝ} (hν : ∀ d, 0 < ν d) {Z : Type*} (f : D → Z) (d : D) :
    0 < classMass ν f (f d) := by
  unfold classMass
  exact Finset.sum_pos (fun d' _ => hν d') ⟨d, by simp⟩

theorem entropy_eq_labels (ν : D → ℝ) {Z : Type*} (f : D → Z) :
    entropy ν f = - ∑ d, ν d * Real.log (classMass ν f (f d)) := by
  have h : ∑ d, ν d * Real.log (classMass ν f (f d)) =
      ∑ z ∈ univ.image f, classMass ν f z * Real.log (classMass ν f z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := univ.image f)
      (fun d _ => Finset.mem_image_of_mem f (mem_univ d))]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : ∀ d ∈ univ.filter (fun d => f d = z),
        ν d * Real.log (classMass ν f (f d)) = ν d * Real.log (classMass ν f z) := by
      intro d hd
      rw [(Finset.mem_filter.1 hd).2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    rfl
  rw [h, entropy, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Real.negMulLog]
  ring

theorem condEntropy_eq_labels {Y S : Type*} (ν : D → ℝ) (hν : ∀ d, 0 < ν d) (R : D → Y)
    (P : D → S) :
    condEntropy ν R P = - ∑ d, ν d * Real.log
      (classMass ν (fun d => (R d, P d)) (R d, P d) / classMass ν P (P d)) := by
  let g : D → Y × S := fun d => (R d, P d)
  let T : Y × S → ℝ := fun p => classMass ν g p *
    Real.log (classMass ν g p / classMass ν P p.2)
  have step1 : condEntropy ν R P =
      ∑ s ∈ univ.image P, ∑ y ∈ univ.image R, - T (y, s) := by
    unfold condEntropy
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hs
    have hms : 0 < classMass ν P (P d) := classMass_pos_of hν P d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Real.negMulLog, T, g]
    field_simp
    ring
  have step2 : ∑ s ∈ univ.image P, ∑ y ∈ univ.image R, - T (y, s) =
      ∑ p ∈ (univ.image R) ×ˢ (univ.image P), - T p := by
    rw [Finset.sum_comm, Finset.sum_product]
  have step3 : ∑ p ∈ (univ.image R) ×ˢ (univ.image P), - T p =
      ∑ p ∈ univ.image g, - T p := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem R (mem_univ d),
        Finset.mem_image_of_mem P (mem_univ d)⟩
    · intro p _ hp
      have : classMass ν g p = 0 := by
        unfold classMass
        refine Finset.sum_eq_zero fun d hd => ?_
        exact (hp (Finset.mem_image.2 ⟨d, mem_univ d, by simpa using hd⟩)).elim
      simp [T, this]
  have step4 : ∑ d, ν d * Real.log (classMass ν g (g d) / classMass ν P (g d).2) =
      ∑ p ∈ univ.image g, T p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := univ.image g)
      (fun d _ => Finset.mem_image_of_mem g (mem_univ d))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∀ d ∈ univ.filter (fun d => g d = p), ν d * Real.log (classMass ν g (g d) /
        classMass ν P (g d).2) = ν d * Real.log (classMass ν g p / classMass ν P p.2) := by
      intro d hd
      rw [(Finset.mem_filter.1 hd).2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    change _ * _ = classMass ν g p * _
    congr 1
    unfold classMass
    exact Finset.sum_congr (by ext d; simp) fun _ _ => rfl
  rw [step1, step2, step3, Finset.sum_neg_distrib, ← step4]

end Labels

/-! ### Theorem 394, items 4 to 6 -/

section Items

variable {D Y S : Type*} [Fintype D]

omit [Fintype D] in
theorem finset_eq_of_sum_eq {ν : D → ℝ} (hν : ∀ d, 0 < ν d) {s t : Finset D} (hst : s ⊆ t)
    (h : ∑ d ∈ s, ν d = ∑ d ∈ t, ν d) : s = t := by
  have h1 := Finset.sum_sdiff hst (f := ν)
  have h2 : ∑ d ∈ t \ s, ν d = 0 := by linarith
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => (hν d).le)).1 h2
  have h4 : t \ s = ∅ := by
    by_contra hne
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact (hν d).ne' (h3 d hd)
  exact (Finset.sdiff_eq_empty_iff_subset.1 h4 |> fun h5 => Finset.Subset.antisymm hst h5)

theorem entropy_items (ν : D → ℝ) (hν : ∀ d, 0 < ν d) (R : D → Y) (P : D → S)
    (hle : eqRel R ≤ eqRel P) :
    (entropy ν R - entropy ν P = condEntropy ν R P ∧ 0 ≤ condEntropy ν R P) ∧
    (entropy ν R = entropy ν P ↔ eqRel R = eqRel P) ∧
    (eqRel R ≠ eqRel P → 2 * (⨅ d, ν d) * Real.log 2 ≤ entropy ν R - entropy ν P) := by
  have hsub : ∀ d, univ.filter (fun d' => R d' = R d) ⊆ univ.filter (fun d' => P d' = P d) := by
    intro d d' hd'
    simp only [Finset.mem_filter, mem_univ, true_and] at hd' ⊢
    exact hle (show eqRel R d' d from hd')
  have hcls : ∀ d, classMass ν (fun d => (R d, P d)) (R d, P d) = classMass ν R (R d) := by
    intro d
    unfold classMass
    congr 1
    ext d'
    simp only [Finset.mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, hle (show eqRel R d' d from h)⟩
  have hmono : ∀ d, classMass ν R (R d) ≤ classMass ν P (P d) := by
    intro d
    unfold classMass
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub d) (fun d' _ _ => (hν d').le)
  have hposR : ∀ d, 0 < classMass ν R (R d) := classMass_pos_of hν R
  have hposP : ∀ d, 0 < classMass ν P (P d) := classMass_pos_of hν P
  have hcond : condEntropy ν R P = - ∑ d, ν d * Real.log
      (classMass ν R (R d) / classMass ν P (P d)) := by
    rw [condEntropy_eq_labels ν hν R P]
    simp_rw [hcls]
  have hdiff : entropy ν R - entropy ν P = condEntropy ν R P := by
    rw [hcond, entropy_eq_labels, entropy_eq_labels]
    have : ∀ d, ν d * Real.log (classMass ν R (R d) / classMass ν P (P d)) =
        ν d * Real.log (classMass ν R (R d)) - ν d * Real.log (classMass ν P (P d)) := by
      intro d
      rw [Real.log_div (hposR d).ne' (hposP d).ne', mul_sub]
    simp_rw [this]
    rw [Finset.sum_sub_distrib]
    ring
  have hterm : ∀ d, 0 ≤ ν d * (- Real.log (classMass ν R (R d) / classMass ν P (P d))) := by
    intro d
    have h1 : 0 ≤ classMass ν R (R d) / classMass ν P (P d) := (div_pos (hposR d) (hposP d)).le
    have h2 : classMass ν R (R d) / classMass ν P (P d) ≤ 1 :=
      (div_le_one (hposP d)).2 (hmono d)
    have := Real.log_nonpos h1 h2
    exact mul_nonneg (hν d).le (by linarith)
  have hcond' : condEntropy ν R P = ∑ d, ν d * (- Real.log
      (classMass ν R (R d) / classMass ν P (P d))) := by
    rw [hcond, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hnn : 0 ≤ condEntropy ν R P := by
    rw [hcond']
    exact Finset.sum_nonneg fun d _ => hterm d
  refine ⟨⟨hdiff, hnn⟩, ?_, ?_⟩
  · -- item 5
    constructor
    · intro hH
      have h0 : condEntropy ν R P = 0 := by rw [← hdiff, hH, sub_self]
      rw [hcond'] at h0
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hterm d)).1 h0
      have hmass : ∀ d, classMass ν R (R d) = classMass ν P (P d) := by
        intro d
        have h1 := hz d (mem_univ d)
        have h2 : Real.log (classMass ν R (R d) / classMass ν P (P d)) = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          · exact absurd h (hν d).ne'
          · linarith
        have h3 : 0 < classMass ν R (R d) / classMass ν P (P d) :=
          div_pos (hposR d) (hposP d)
        have h4 := Real.exp_log h3
        rw [h2, Real.exp_zero] at h4
        have h5 := (eq_div_iff (hposP d).ne').1 h4
        linarith
      refine le_antisymm hle ?_
      intro a b hab
      have hab' : P a = P b := hab
      have heq := finset_eq_of_sum_eq hν (hsub a) (hmass a)
      have hb : b ∈ univ.filter (fun d' => P d' = P a) := by
        simp only [Finset.mem_filter, mem_univ, true_and]
        exact hab'.symm
      rw [← heq] at hb
      simp only [Finset.mem_filter, mem_univ, true_and] at hb
      exact hb.symm
    · intro heq
      have hmass : ∀ d, classMass ν R (R d) = classMass ν P (P d) := by
        intro d
        unfold classMass
        congr 1
        ext d'
        simp only [Finset.mem_filter, mem_univ, true_and]
        constructor
        · intro h
          exact hle (show eqRel R d' d from h)
        · intro h
          have : eqRel R d' d := by rw [heq]; exact h
          exact this
      have : condEntropy ν R P = 0 := by
        rw [hcond']
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [hmass d, div_self (hposP d).ne', Real.log_one]
        ring
      linarith
  · -- item 6
    intro hne
    have hex : ∃ a b, P a = P b ∧ R a ≠ R b := by
      refine Classical.by_contradiction fun hcon => ?_
      apply hne
      refine le_antisymm hle ?_
      intro a b hab
      by_contra hRab
      exact hcon ⟨a, b, hab, hRab⟩
    obtain ⟨a, b, hPab, hRab⟩ := hex
    set Fa := univ.filter (fun d' => R d' = R a) with hFa
    set Fb := univ.filter (fun d' => R d' = R b) with hFb
    set Fp := univ.filter (fun d' => P d' = P a) with hFp
    have hdisj : Disjoint Fa Fb := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2
      exact hRab (h1.symm.trans h2)
    have hFaP : Fa ⊆ Fp := hsub a
    have hFbP : Fb ⊆ Fp := by
      intro d hd
      have hdb : P d = P b := (Finset.mem_filter.1 (hsub b hd)).2
      exact Finset.mem_filter.2 ⟨mem_univ d, hdb.trans hPab.symm⟩
    set x := classMass ν R (R a) with hx
    set y := classMass ν R (R b) with hy
    set c := classMass ν P (P a) with hc
    have hxy : x + y ≤ c := by
      have : ∑ d ∈ Fa ∪ Fb, ν d ≤ ∑ d ∈ Fp, ν d :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hFaP hFbP)
          (fun d' _ _ => (hν d').le)
      rwa [Finset.sum_union hdisj] at this
    have hxa : ν a ≤ x := by
      rw [hx]
      unfold classMass
      exact Finset.single_le_sum (f := ν) (fun d' _ => (hν d').le) (by simp)
    have hyb : ν b ≤ y := by
      rw [hy]
      unfold classMass
      exact Finset.single_le_sum (f := ν) (fun d' _ => (hν d').le) (by simp)
    have hbddb : BddBelow (Set.range ν) := ⟨0, by rintro _ ⟨d, rfl⟩; exact (hν d).le⟩
    haveI : Nonempty D := ⟨a⟩
    obtain ⟨d0, hd0⟩ := exists_eq_ciInf_of_finite (f := ν) (ι := D) (α := ℝ)
    have hnuPos : 0 < ⨅ d, ν d := by rw [← hd0]; exact hν d0
    have hnua : ⨅ d, ν d ≤ ν a := ciInf_le hbddb a
    have hnub : ⨅ d, ν d ≤ ν b := ciInf_le hbddb b
    have hxpos : 0 < x := hposR a
    have hypos : 0 < y := hposR b
    have hbin := binary_lower hnuPos (hnua.trans hxa) (hnub.trans hyb)
    -- the sum over the two atoms
    have hcPb : classMass ν P (P b) = c := by rw [hc, hPab]
    have hlb : x * Real.log (c / x) + y * Real.log (c / y) ≤ condEntropy ν R P := by
      rw [hcond']
      have hsubsum : ∑ d ∈ Fa ∪ Fb, ν d * (- Real.log
          (classMass ν R (R d) / classMass ν P (P d))) ≤ ∑ d, ν d * (- Real.log
          (classMass ν R (R d) / classMass ν P (P d))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun d _ _ => hterm d)
      rw [Finset.sum_union hdisj] at hsubsum
      have hA : ∑ d ∈ Fa, ν d * (- Real.log (classMass ν R (R d) / classMass ν P (P d))) =
          x * Real.log (c / x) := by
        have : ∀ d ∈ Fa, ν d * (- Real.log (classMass ν R (R d) / classMass ν P (P d))) =
            ν d * Real.log (c / x) := by
          intro d hd
          have hd' : R d = R a := (Finset.mem_filter.1 hd).2
          have hPd : P d = P a := (Finset.mem_filter.1 (hFaP hd)).2
          rw [hd', hPd, ← hx, ← hc, ← Real.log_inv, inv_div]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
        rfl
      have hB : ∑ d ∈ Fb, ν d * (- Real.log (classMass ν R (R d) / classMass ν P (P d))) =
          y * Real.log (c / y) := by
        have : ∀ d ∈ Fb, ν d * (- Real.log (classMass ν R (R d) / classMass ν P (P d))) =
            ν d * Real.log (c / y) := by
          intro d hd
          have hd' : R d = R b := (Finset.mem_filter.1 hd).2
          have hPd : P d = P a := (Finset.mem_filter.1 (hFbP hd)).2
          rw [hd', hPd, ← hy, ← hc, ← Real.log_inv, inv_div]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
        rfl
      rw [hA, hB] at hsubsum
      exact hsubsum
    have hmon : x * Real.log ((x + y) / x) + y * Real.log ((x + y) / y) ≤
        x * Real.log (c / x) + y * Real.log (c / y) := by
      have h1 : Real.log ((x + y) / x) ≤ Real.log (c / x) :=
        Real.log_le_log (div_pos (by linarith) hxpos) (div_le_div_of_nonneg_right hxy hxpos.le)
      have h2 : Real.log ((x + y) / y) ≤ Real.log (c / y) :=
        Real.log_le_log (div_pos (by linarith) hypos) (div_le_div_of_nonneg_right hxy hypos.le)
      nlinarith [mul_le_mul_of_nonneg_left h1 hxpos.le, mul_le_mul_of_nonneg_left h2 hypos.le]
    rw [hdiff]
    linarith

end Items

end
end LTIntRelease.LTInt.Ch4
