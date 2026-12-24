/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 84. -/
import LTIntRelease.Support.LTabs.A07.Affine

open Set Filter
open scoped BigOperators InnerProductSpace Topology
noncomputable section
namespace LTIntRelease.LTabs.A07

def nearestScore {X A : Type*} [MetricSpace X] (e : A → X) (h : X) (a : A) : ℝ :=
  -dist h (e a)

theorem nearest_pair_bound {X A : Type*} [MetricSpace X] (e : A → X) (h k : X) (a b : A) :
    |margin (nearestScore e k) a b - margin (nearestScore e h) a b| ≤ 2 * dist h k := by
  have h1 := dist_triangle h k (e a)
  have h2 := dist_triangle k h (e a)
  have h3 := dist_triangle h k (e b)
  have h4 := dist_triangle k h (e b)
  rw [dist_comm k h] at h2 h4
  unfold margin nearestScore
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem nearest_safe {X A : Type*} [MetricSpace X] (D : X → A) (e : A → X)
    (hg : Greedy D (nearestScore e)) (h k : X) (a : A)
    (hb : ∀ b, b ≠ a → 2 * dist h k < dist h (e b) - dist h (e a)) : D k = a := by
  apply strict_choice D _ hg a
  apply strict_after_pair_bound (nearestScore e h) (nearestScore e k) a
  intro b hne
  exact lt_of_le_of_lt (nearest_pair_bound e h k a b) (by
    unfold margin nearestScore
    linarith [hb b hne])

theorem nearest_duplicate {X A : Type*} [MetricSpace X] (e : A → X) (a b : A)
    (hb : b ≠ a) (he : e a = e b) :
    strictRegion (nearestScore e) a = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro h hh
  have hp := hh b hb
  change -dist h (e b) < -dist h (e a) at hp
  rw [he] at hp
  exact (lt_irrefl _) hp

theorem squared_distance_order {X : Type*} [MetricSpace X] (h x y : X) :
    -dist h x < -dist h y ↔ -(dist h x)^2 < -(dist h y)^2 := by
  have hx : 0 ≤ dist h x := dist_nonneg
  have hy : 0 ≤ dist h y := dist_nonneg
  constructor
  · intro ht
    nlinarith [mul_pos (show 0 < dist h x-dist h y by linarith)
      (show 0 < dist h x+dist h y by linarith)]
  · intro ht
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ dist h y-dist h x by linarith) (add_nonneg hy hx)]

theorem nearest_affine_identity {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : A → X) (h : X) (a : A) :
    -‖h-e a‖^2 = -‖h‖^2 + (2*⟪e a,h⟫_ℝ - ‖e a‖^2) := by
  rw [norm_sub_sq_real,real_inner_comm (e a) h]
  ring

theorem nearest_affine_margin {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : A → X) (h : X) (a b : A) :
    margin (fun j => -‖h-e j‖^2) a b =
      margin (affineScores (fun j => (2:ℝ) • e j) (fun j => -‖e j‖^2) h) a b := by
  unfold margin affineScores
  change -‖h-e a‖^2 - -‖h-e b‖^2 =
    (⟪(2:ℝ) • e a,h⟫_ℝ + -‖e a‖^2) - (⟪(2:ℝ) • e b,h⟫_ℝ + -‖e b‖^2)
  rw [nearest_affine_identity e h a,nearest_affine_identity e h b]
  simp only [real_inner_smul_left]
  ring

def normalizedEmbedding {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : A → X) (a : A) : X := ‖e a‖⁻¹ • e a

def cosineScore {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : A → X) (h : X) (a : A) : ℝ :=
  ⟪e a,h⟫_ℝ/(‖h‖*‖e a‖)

theorem cosine_identity {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : A → X) (h : X) (a : A) (hh : h ≠ 0) (he : e a ≠ 0) :
    cosineScore e h a = ⟪normalizedEmbedding e a,h⟫_ℝ/‖h‖ := by
  unfold cosineScore normalizedEmbedding
  rw [real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hh,norm_ne_zero_iff.mpr he]
  left
  ring

theorem cosine_order {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : A → X) (h : X) (a b : A) (hh : h ≠ 0) (he : ∀ j, e j ≠ 0) :
    cosineScore e h b < cosineScore e h a ↔
      ⟪normalizedEmbedding e b,h⟫_ℝ < ⟪normalizedEmbedding e a,h⟫_ℝ := by
  rw [cosine_identity e h a hh (he a),cosine_identity e h b hh (he b)]
  exact div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hh)

theorem cosine_margin {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : A → X) (h : X) (a b : A) (hh : h ≠ 0) (he : ∀ j, e j ≠ 0) :
    margin (cosineScore e h) a b =
      ⟪normalizedEmbedding e a-normalizedEmbedding e b,h⟫_ℝ/‖h‖ := by
  unfold margin
  rw [cosine_identity e h a hh (he a),cosine_identity e h b hh (he b),inner_sub_left,sub_div]

/- Paper: Definition 84 "Softmax with temperature" (Section 1.6). -/
def softmaxT {A : Type*} [Fintype A] (z : A → ℝ) (tau : ℝ) (a : A) : ℝ :=
  Real.exp (z a/tau) / ∑ b, Real.exp (z b/tau)

theorem softmaxT_den_pos {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) (tau : ℝ) :
    0 < ∑ b, Real.exp (z b/tau) := by
  exact Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty

theorem softmaxT_pos {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) (tau : ℝ) (a : A) :
    0 < softmaxT z tau a := div_pos (Real.exp_pos _) (softmaxT_den_pos z tau)

theorem softmaxT_sum {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) (tau : ℝ) :
    ∑ a, softmaxT z tau a = 1 := by
  unfold softmaxT
  rw [← Finset.sum_div,div_self (ne_of_gt (softmaxT_den_pos z tau))]

theorem softmaxT_order {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ)
    (tau : ℝ) (ht : 0 < tau) (a b : A) :
    softmaxT z tau b < softmaxT z tau a ↔ z b < z a := by
  unfold softmaxT
  rw [div_lt_div_iff_of_pos_right (softmaxT_den_pos z tau),Real.exp_lt_exp,
    div_lt_div_iff_of_pos_right ht]

theorem softmaxT_equal {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ)
    (tau : ℝ) (ht : 0 < tau) (a b : A) :
    softmaxT z tau a = softmaxT z tau b ↔ z a = z b := by
  constructor
  · intro he
    rcases lt_trichotomy (z a) (z b) with h | h | h
    · have hc := (softmaxT_order z tau ht b a).mpr h
      rw [he] at hc; exact False.elim ((lt_irrefl _) hc)
    · exact h
    · have hc := (softmaxT_order z tau ht a b).mpr h
      rw [he] at hc; exact False.elim ((lt_irrefl _) hc)
  · intro he; simp [softmaxT,he]

theorem softmaxT_strict_iff {A : Type*} [Fintype A] [Nonempty A]
    (z : A → ℝ) (tau : ℝ) (ht : 0 < tau) (a : A) :
    (∀ b, b ≠ a → softmaxT z tau b < softmaxT z tau a) ↔
      ∀ b, b ≠ a → z b < z a := by
  constructor <;> intro h b hb
  · exact (softmaxT_order z tau ht a b).mp (h b hb)
  · exact (softmaxT_order z tau ht a b).mpr (h b hb)

theorem softmaxT_lt_one {A : Type*} [Fintype A] [Nonempty A]
    (z : A → ℝ) (tau : ℝ) (a b : A) (hb : b ≠ a) :
    softmaxT z tau a < 1 := by
  classical
  have hsum := softmaxT_sum z tau
  have hp := softmaxT_pos z tau b
  have hle : softmaxT z tau a + softmaxT z tau b ≤ ∑ c, softmaxT z tau c := by
    have hs : ({a,b} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun c _ _ => (softmaxT_pos z tau c).le)
    simpa [Finset.sum_insert,Ne.symm hb] using hh
  linarith

def shiftedExp {A : Type*} (z : A → ℝ) (M tau : ℝ) (a : A) : ℝ :=
  Real.exp ((z a-M)/tau)

theorem shifted_softmax {A : Type*} [Fintype A] [Nonempty A]
    (z : A → ℝ) (M tau : ℝ) (ht : tau ≠ 0) (a : A) :
    softmaxT z tau a = shiftedExp z M tau a / ∑ b, shiftedExp z M tau b := by
  have he (b : A) : shiftedExp z M tau b = Real.exp (z b/tau) / Real.exp (M/tau) := by
    unfold shiftedExp
    rw [sub_div,Real.exp_sub]
  unfold softmaxT
  simp_rw [he]
  rw [← Finset.sum_div]
  field_simp [ne_of_gt (Real.exp_pos (M/tau)),ne_of_gt (softmaxT_den_pos z tau)]

theorem shifted_exp_limit {A : Type*} (z : A → ℝ) (M : ℝ) (a : A)
    (hm : z a ≤ M) :
    Tendsto (fun tau : ℝ => shiftedExp z M tau a) (𝓝[>] (0:ℝ))
      (𝓝 (if z a = M then 1 else 0)) := by
  by_cases he : z a = M
  · simp [shiftedExp,he]
  · have hn : z a-M < 0 := sub_neg.mpr (lt_of_le_of_ne hm he)
    have hi : Tendsto (fun tau : ℝ => tau⁻¹) (𝓝[>] (0:ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hc : Tendsto (fun tau : ℝ => tau⁻¹ * (z a-M)) (𝓝[>] (0:ℝ)) atBot :=
      (tendsto_mul_const_atBot_of_neg hn).mpr hi
    have hh := Real.tendsto_exp_atBot.comp hc
    have hf : (fun tau : ℝ => shiftedExp z M tau a) =
        Real.exp ∘ (fun tau : ℝ => tau⁻¹ * (z a-M)) := by
      funext tau
      unfold shiftedExp
      rw [Function.comp_apply,div_eq_mul_inv,mul_comm]
    rw [hf,if_neg he]
    exact hh

theorem softmaxT_zero_limit {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (z : A → ℝ) (M : ℝ) (hm : ∀ b, z b ≤ M) (ha : ∃ b, z b = M) (a : A) :
    Tendsto (fun tau : ℝ => softmaxT z tau a) (𝓝[>] (0:ℝ))
      (𝓝 ((if z a = M then 1 else 0) /
        ∑ b, (if z b = M then (1:ℝ) else 0))) := by
  classical
  have hn : 0 < ∑ b, (if z b = M then (1:ℝ) else 0) := by
    obtain ⟨b,hb⟩ := ha
    have hle : (if z b = M then (1:ℝ) else 0) ≤
        ∑ j, (if z j = M then (1:ℝ) else 0) :=
      Finset.single_le_sum (f := fun j => if z j = M then (1:ℝ) else 0)
        (fun j _ => by
          show (0:ℝ) ≤ if z j = M then 1 else 0
          split <;> norm_num) (Finset.mem_univ b)
    rw [if_pos hb] at hle
    linarith
  have hsum : Tendsto (fun tau : ℝ => ∑ b, shiftedExp z M tau b) (𝓝[>] (0:ℝ))
      (𝓝 (∑ b, (if z b = M then (1:ℝ) else 0))) := by
    exact tendsto_finset_sum _ (fun b _ => shifted_exp_limit z M b (hm b))
  have hdiv := (shifted_exp_limit z M a (hm a)).div hsum (ne_of_gt hn)
  apply hdiv.congr'
  filter_upwards [self_mem_nhdsWithin] with tau ht
  exact (shifted_softmax z M tau (ne_of_gt ht) a).symm

end LTIntRelease.LTabs.A07
