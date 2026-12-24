/- Invariants and the geometry of representations.
In the paper: Section 4.2; Appendix G.3.
Related paper statements: Proposition 342, Proposition 822. -/
import LTIntRelease.Chapter03.Core.Interface
import LTIntRelease.Support.LTabs.A04.Core
import LTIntRelease.Support.LTabs.A05.Observation

namespace LTIntRelease.LTInt.P02
open scoped BigOperators
noncomputable section

section Attention
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/- Paper: Proposition 822 "Composition of normalized messages" (Appendix G.3). -/
def react (B M : F) (Z l : ℝ) : F := (Z+l)⁻¹ • (B+M)

theorem scalar_reflect (a b : ℝ) (v : F) (hv : v ≠ 0)
    (h : a • v = b • v) : a = b := by
  by_contra hab
  have hz : (a-b) • v = 0 := by rw [sub_smul, h, sub_self]
  apply hv
  calc
    v = (a-b)⁻¹ • ((a-b) • v) := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]
    _ = 0 := by rw [hz, smul_zero]

theorem scale_reflect (a : ℝ) (ha : a ≠ 0) (v w : F)
    (h : a • v = a • w) : v = w := by
  have h' := congrArg (fun x : F => a⁻¹ • x) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h'

theorem kernel_as_react {I : Type*} [DecidableEq I]
    (G H : Finset I) (hd : Disjoint G H) (w : I → ℝ) (v : I → F) :
    LTIntRelease.LTabs.A04.kernel (G ∪ H) w v =
      react (LTIntRelease.LTabs.A04.avg H w v) (LTIntRelease.LTabs.A04.avg G w v)
        (LTIntRelease.LTabs.A04.mass H w) (LTIntRelease.LTabs.A04.mass G w) := by
  let J := G ∪ H
  have hm : LTIntRelease.LTabs.A04.mass J w =
      LTIntRelease.LTabs.A04.mass H w + LTIntRelease.LTabs.A04.mass G w := by
    simp only [J, LTIntRelease.LTabs.A04.mass, Finset.sum_union hd]
    exact add_comm _ _
  have hv : LTIntRelease.LTabs.A04.avg J w v =
      LTIntRelease.LTabs.A04.avg H w v + LTIntRelease.LTabs.A04.avg G w v := by
    simp only [J, LTIntRelease.LTabs.A04.avg, Finset.sum_union hd]
    exact add_comm _ _
  calc
    LTIntRelease.LTabs.A04.kernel J w v =
        (LTIntRelease.LTabs.A04.mass J w)⁻¹ • LTIntRelease.LTabs.A04.avg J w v := by
      unfold LTIntRelease.LTabs.A04.kernel LTIntRelease.LTabs.A04.avg
        LTIntRelease.LTabs.A04.weight
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_smul, div_eq_mul_inv, mul_comm (w j)]
    _ = _ := by rw [hm, hv]; rfl

theorem react_contrast (B0 B1 M : F) (Z l : ℝ) :
    react B1 M Z l - react B0 M Z l = (Z+l)⁻¹ • (B1-B0) := by
  unfold react
  rw [← smul_sub]
  have h : B1 + M - (B0 + M) = B1 - B0 := by abel
  rw [h]

/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2);
   Proposition 822 "Composition of normalized messages" (Appendix G.3). -/
theorem react_pair_iff (B0 B1 M N : F) (Z l m : ℝ)
    (hB : B0 ≠ B1) (hl : 0 < Z+l) (hm : 0 < Z+m) :
    (react B0 M Z l = react B0 N Z m ∧
      react B1 M Z l = react B1 N Z m) ↔ l = m ∧ M = N := by
  constructor
  · rintro ⟨h0,h1⟩
    have hc : (Z+l)⁻¹ • (B1-B0) = (Z+m)⁻¹ • (B1-B0) := by
      rw [← react_contrast B0 B1 M, ← react_contrast B0 B1 N, h0,h1]
    have hinv := scalar_reflect _ _ _ (sub_ne_zero.mpr (Ne.symm hB)) hc
    have hden : Z+l = Z+m := by
      simpa only [inv_inv] using congrArg (fun t : ℝ => t⁻¹) hinv
    have he : l = m := by linarith
    subst m
    unfold react at h0
    have hh := scale_reflect _ (inv_ne_zero hl.ne') _ _ h0
    exact ⟨rfl, add_left_cancel hh⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem exp_value_pair_iff (s t : ℝ) (v w : F) :
    (Real.exp s = Real.exp t ∧ Real.exp s • v = Real.exp t • w) ↔
      s = t ∧ v = w := by
  constructor
  · rintro ⟨h0,h1⟩
    have hst := Real.exp_injective h0
    subst t
    exact ⟨rfl, scale_reflect _ (Real.exp_pos s).ne' _ _ h1⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem context_family_iff {C : Type*} (B : C → F) (Z : C → ℝ)
    (c0 c1 : C) (hZ : Z c0 = Z c1) (hB : B c0 ≠ B c1)
    (M N : F) (l m : ℝ) (hl : 0 < Z c0+l) (hm : 0 < Z c0+m) :
    (∀ c, react (B c) M (Z c) l = react (B c) N (Z c) m) ↔
      l = m ∧ M = N := by
  constructor
  · intro h
    exact (react_pair_iff (B c0) (B c1) M N (Z c0) l m hB hl hm).1
      ⟨h c0, by rw [hZ]; exact h c1⟩
  · rintro ⟨rfl,rfl⟩ c
    rfl

/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2). -/
theorem fixed_other_visible (u v other : F) :
    u + other = v + other ↔ u = v := by
  constructor
  · exact add_right_cancel
  · intro h; rw [h]

/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2). -/
theorem sum_visible {I : Type*} [Fintype I] (D : I → Set F)
    (a b : I → F) (hd : ∀ i, a i-b i ∈ D i)
    (hzero : ∀ d : I → F, (∀ i, d i ∈ D i) →
      (∑ i, d i) = 0 → ∀ i, d i = 0) :
    (∑ i, a i) = (∑ i, b i) ↔ a = b := by
  constructor
  · intro hs
    have hz : (∑ i, (a i-b i)) = 0 := by
      rw [Finset.sum_sub_distrib, hs, sub_self]
    funext i
    exact sub_eq_zero.mp (hzero (fun i => a i-b i) hd hz i)
  · intro h
    rw [h]

def wantedMass (Z k : ℝ) : ℝ := k⁻¹-Z
def wantedMoment (k : ℝ) (B y : F) : F := k⁻¹ • y-B

theorem coefficient_bounds (Z l : ℝ) (hz : 0 < Z) (hl : 0 < l) :
    0 < (Z+l)⁻¹ ∧ (Z+l)⁻¹ < 1/Z := by
  constructor
  · exact inv_pos.mpr (add_pos hz hl)
  · simpa only [one_div] using one_div_lt_one_div_of_lt hz (show Z < Z+l by linarith)

theorem wanted_mass_pos (Z k : ℝ) (hz : 0 < Z) (hk : 0 < k)
    (hlt : k < 1/Z) : 0 < wantedMass Z k := by
  have hh := (lt_div_iff₀ hz).1 hlt
  have h' : Z < 1/k := (lt_div_iff₀ hk).2 (by simpa only [mul_comm] using hh)
  unfold wantedMass
  rw [one_div] at h'
  linarith

theorem wanted_pair (B0 B1 y0 y1 : F) (Z k : ℝ)
    (hk : 0 < k) (hy : y1-y0 = k • (B1-B0)) :
    react B0 (wantedMoment k B0 y0) Z (wantedMass Z k) = y0 ∧
    react B1 (wantedMoment k B0 y0) Z (wantedMass Z k) = y1 := by
  have hden : Z + wantedMass Z k = k⁻¹ := by unfold wantedMass; ring
  have h0 : react B0 (wantedMoment k B0 y0) Z (wantedMass Z k) = y0 := by
    unfold react wantedMoment
    rw [hden, inv_inv]
    have hB : B0+(k⁻¹ • y0-B0) = k⁻¹ • y0 := by abel
    rw [hB, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hc := react_contrast B0 B1 (wantedMoment k B0 y0) Z (wantedMass Z k)
  rw [h0, hden, inv_inv, ← hy] at hc
  have h1 := congrArg (fun x : F => x + y0) hc
  exact ⟨h0, by simpa only [sub_add_cancel] using h1⟩

theorem calibrated_pair_iff (B0 B1 y0 y1 M : F) (Z l k : ℝ)
    (hz : 0 < Z) (hl : 0 < l) (hk : 0 < k) (hlt : k < 1/Z)
    (hB : B0 ≠ B1) (hy : y1-y0 = k • (B1-B0)) :
    (react B0 M Z l = y0 ∧ react B1 M Z l = y1) ↔
      l = wantedMass Z k ∧ M = wantedMoment k B0 y0 := by
  have ht := wanted_pair B0 B1 y0 y1 Z k hk hy
  have hm := wanted_mass_pos Z k hz hk hlt
  have he := react_pair_iff B0 B1 M (wantedMoment k B0 y0) Z l
    (wantedMass Z k) hB (add_pos hz hl) (add_pos hz hm)
  constructor
  · intro h
    exact he.mp ⟨h.1.trans ht.1.symm, h.2.trans ht.2.symm⟩
  · intro h
    have h' := he.mpr h
    exact ⟨h'.1.trans ht.1, h'.2.trans ht.2⟩

theorem calibrated_family_iff {C : Type*} (B y : C → F) (Z : C → ℝ)
    (c0 c1 : C) (hZ : Z c0 = Z c1) (hB : B c0 ≠ B c1)
    (M Mstar : F) (l lstar : ℝ)
    (hl : 0 < Z c0+l) (hs : 0 < Z c0+lstar)
    (compat : ∀ c, y c = react (B c) Mstar (Z c) lstar) :
    (∀ c, react (B c) M (Z c) l = y c) ↔ l=lstar ∧ M=Mstar := by
  simp only [compat]
  exact context_family_iff B Z c0 c1 hZ hB M Mstar l lstar hl hs

end Attention
end
end LTIntRelease.LTInt.P02
