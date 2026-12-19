/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A07.Geometry

open Set
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
namespace LTIntRelease.LTabs.A07

variable {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def affineScores (w : A → X) (bias : A → ℝ) (h : X) (a : A) : ℝ :=
  ⟪w a, h⟫_ℝ + bias a

theorem affine_margin (w : A → X) (bias : A → ℝ) (h : X) (a b : A) :
    margin (affineScores w bias h) a b = ⟪w a - w b, h⟫_ℝ + (bias a - bias b) := by
  unfold margin affineScores
  rw [inner_sub_left]
  ring

theorem affine_strict_iff (w : A → X) (bias : A → ℝ) (a : A) (h : X) :
    h ∈ strictRegion (affineScores w bias) a ↔
      ∀ b, b ≠ a → 0 < ⟪w a - w b, h⟫_ℝ + (bias a - bias b) := by
  constructor
  · intro hh b hb
    have hpos : 0 < margin (affineScores w bias h) a b := sub_pos.mpr (hh b hb)
    rwa [affine_margin] at hpos
  · intro hh b hb
    apply sub_pos.mp
    change 0 < margin (affineScores w bias h) a b
    rw [affine_margin]
    exact hh b hb

theorem affine_continuous (w : A → X) (bias : A → ℝ) (a : A) :
    Continuous (fun h => affineScores w bias h a) := by
  unfold affineScores
  fun_prop

theorem affine_strict_open [Finite A] (w : A → X) (bias : A → ℝ) (a : A) :
    IsOpen (strictRegion (affineScores w bias) a) :=
  strict_open _ _ (affine_continuous w bias)

theorem affine_strict_convex (w : A → X) (bias : A → ℝ) (a : A) :
    Convex ℝ (strictRegion (affineScores w bias) a) := by
  intro x hx y hy u v hu hv huv
  apply (affine_strict_iff w bias a _).mpr
  intro b hb
  have hx' := (affine_strict_iff w bias a x).mp hx b hb
  have hy' := (affine_strict_iff w bias a y).mp hy b hb
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rcases eq_or_lt_of_le hu with h0 | hpos
  · have hv1 : v = 1 := by linarith
    rw [← h0,hv1,zero_mul,one_mul,zero_add]
    exact hy'
  · have h1 := mul_pos hpos hx'
    have h2 := mul_nonneg hv hy'.le
    have hh : (u+v)*(bias a-bias b)=bias a-bias b := by rw [huv,one_mul]
    nlinarith

theorem affine_min_concave [Fintype A] [DecidableEq A] (w : A → X) (bias : A → ℝ)
    (a : A) (hn : (competitors a).Nonempty) (x y : X) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * minMargin (affineScores w bias x) a hn +
      v * minMargin (affineScores w bias y) a hn ≤
      minMargin (affineScores w bias (u • x + v • y)) a hn := by
  apply le_minMargin
  intro b hb
  have hx := minMargin_le (affineScores w bias x) a b hn hb
  have hy := minMargin_le (affineScores w bias y) a b hn hb
  rw [affine_margin] at hx hy ⊢
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left hx hu
  have h2 := mul_le_mul_of_nonneg_left hy hv
  have hh : (u+v)*(bias a-bias b)=bias a-bias b := by rw [huv,one_mul]
  linarith [show u*(⟪w a-w b,x⟫_ℝ+(bias a-bias b))+
    v*(⟪w a-w b,y⟫_ℝ+(bias a-bias b)) =
      u*⟪w a-w b,x⟫_ℝ+v*⟪w a-w b,y⟫_ℝ+(u+v)*(bias a-bias b) by ring]

theorem constant_obstruction (w : A → X) (bias : A → ℝ) (a b : A)
    (hb : b ≠ a) (hw : w a = w b) (hc : bias a ≤ bias b) :
    strictRegion (affineScores w bias) a = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro h hh
  have hp := (affine_strict_iff w bias a h).mp hh b hb
  rw [hw,sub_self,inner_zero_left,zero_add] at hp
  linarith

theorem affine_all_constant (w : A → X) (bias : A → ℝ) (a : A)
    (hw : ∀ b, b ≠ a → w a = w b)
    (hb : ∀ b, b ≠ a → bias b < bias a) :
    strictRegion (affineScores w bias) a = Set.univ := by
  ext h
  simp only [Set.mem_univ,iff_true]
  apply (affine_strict_iff w bias a h).mpr
  intro b hne
  rw [hw b hne,sub_self,inner_zero_left,zero_add]
  exact sub_pos.mpr (hb b hne)

theorem halfspace_distance_lower (v h x : X) (c : ℝ)
    (hv : v ≠ 0) (hx : ⟪v,x⟫_ℝ+c ≤ 0) :
    (⟪v,h⟫_ℝ+c)/‖v‖ ≤ dist h x := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (div_le_iff₀ hn).mpr
  rw [dist_eq_norm]
  have hh := real_inner_le_norm v (h-x)
  rw [inner_sub_right] at hh
  nlinarith

theorem halfspace_projection (v h : X) (c : ℝ)
    (hv : v ≠ 0) (hm : 0 < ⟪v,h⟫_ℝ+c) :
    ∃ q : X, ⟪v,q⟫_ℝ+c = 0 ∧ dist h q = (⟪v,h⟫_ℝ+c)/‖v‖ := by
  let m := ⟪v,h⟫_ℝ+c
  let t := m / ‖v‖^2
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht : 0 ≤ t := div_nonneg hm.le (sq_nonneg _)
  refine ⟨h-t • v,?_,?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    dsimp [t,m]
    field_simp [ne_of_gt hn]
  · rw [dist_eq_norm,show h-(h-t • v)=t • v by abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    dsimp [t,m]
    field_simp [ne_of_gt hn]
    ring

def changingCompetitors [Fintype A] [DecidableEq A] (w : A → X) (a : A) : Finset A := by
  classical
  exact (competitors a).filter (fun b => w a ≠ w b)

def affineRadius [Fintype A] [DecidableEq A] (w : A → X) (bias : A → ℝ)
    (h : X) (a : A) (hn : (changingCompetitors w a).Nonempty) : ℝ :=
  (changingCompetitors w a).inf' hn
    (fun b => margin (affineScores w bias h) a b / ‖w a-w b‖)

theorem affine_radius_exact [Fintype A] [DecidableEq A] (w : A → X) (bias : A → ℝ)
    (h : X) (a : A) (hs : h ∈ strictRegion (affineScores w bias) a)
    (hn : (changingCompetitors w a).Nonempty) :
    rho (strictRegion (affineScores w bias) a) h =
      ENNReal.ofReal (affineRadius w bias h a hn) := by
  classical
  have hmem (b : A) : b ∈ changingCompetitors w a ↔ b ≠ a ∧ w a ≠ w b := by
    simp [changingCompetitors,competitors]
  apply le_antisymm
  · obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_inf' hn
      (fun b => margin (affineScores w bias h) a b / ‖w a-w b‖)
    have hb' := (hmem b).mp hb
    have hp := (affine_strict_iff w bias a h).mp hs b hb'.1
    obtain ⟨q,hq,hd⟩ := halfspace_projection (w a-w b) h (bias a-bias b)
      (sub_ne_zero.mpr hb'.2) hp
    have hout : q ∉ strictRegion (affineScores w bias) a := by
      intro hh
      have hlt := (affine_strict_iff w bias a q).mp hh b hb'.1
      linarith
    have heq : affineRadius w bias h a hn = dist h q := by
      unfold affineRadius
      rw [he,affine_margin,hd]
    rw [heq]
    exact rho_le_of_outside _ _ _ hout
  · apply (rho_ge_iff _ _ _).mpr
    intro x hx
    have hx' : ∃ b, b ≠ a ∧ ⟪w a-w b,x⟫_ℝ+(bias a-bias b) ≤ 0 := by
      by_contra! hh
      exact hx ((affine_strict_iff w bias a x).mpr hh)
    obtain ⟨b,hb,hbx⟩ := hx'
    have hv : w a ≠ w b := by
      intro he
      have hp := (affine_strict_iff w bias a h).mp hs b hb
      rw [he,sub_self,inner_zero_left,zero_add] at hp hbx
      linarith
    have hmin : affineRadius w bias h a hn ≤
        margin (affineScores w bias h) a b / ‖w a-w b‖ := by
      exact Finset.inf'_le _ ((hmem b).mpr ⟨hb,hv⟩)
    rw [affine_margin] at hmin
    exact hmin.trans (halfspace_distance_lower _ _ _ _ (sub_ne_zero.mpr hv) hbx)

theorem affine_no_changing [Fintype A] [DecidableEq A] (w : A → X) (bias : A → ℝ)
    (a : A) (h : X) (hs : h ∈ strictRegion (affineScores w bias) a)
    (hn : ¬ (changingCompetitors w a).Nonempty) :
    strictRegion (affineScores w bias) a = Set.univ := by
  classical
  have hw (b : A) (hb : b ≠ a) : w a = w b := by
    by_contra hv
    exact hn ⟨b,by simp [changingCompetitors,competitors,hb,hv]⟩
  apply affine_all_constant w bias a hw
  intro b hb
  have hp := (affine_strict_iff w bias a h).mp hs b hb
  rw [hw b hb,sub_self,inner_zero_left,zero_add] at hp
  linarith

theorem hull_obstruction [Fintype A] [DecidableEq A] (w : A → X) (bias : A → ℝ)
    (a : A) (lam : A → ℝ)
    (hl : ∀ b ∈ competitors a, 0 ≤ lam b)
    (hs : ∑ b ∈ competitors a, lam b = 1)
    (hw : w a = ∑ b ∈ competitors a, lam b • w b)
    (hb : bias a ≤ ∑ b ∈ competitors a, lam b * bias b) :
    strictRegion (affineScores w bias) a = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro h hh
  have hex : ∃ b ∈ competitors a, 0 < lam b := by
    by_contra! he
    have hz : ∑ b ∈ competitors a, lam b ≤ 0 := by
      exact Finset.sum_nonpos (fun b hb => he b hb)
    linarith
  obtain ⟨b,hbmem,hpos⟩ := hex
  have hsum : ∑ j ∈ competitors a, lam j * affineScores w bias h j <
      ∑ j ∈ competitors a, lam j * affineScores w bias h a := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left (le_of_lt (hh j (by simpa [competitors] using hj))) (hl j hj)
    · exact ⟨b,hbmem,mul_lt_mul_of_pos_left (hh b (by simpa [competitors] using hbmem)) hpos⟩
  rw [← Finset.sum_mul,hs,one_mul] at hsum
  have hi : ⟪w a,h⟫_ℝ = ∑ j ∈ competitors a, lam j * ⟪w j,h⟫_ℝ := by
    rw [hw,sum_inner]
    simp_rw [real_inner_smul_left]
  unfold affineScores at hsum
  simp_rw [mul_add] at hsum
  rw [Finset.sum_add_distrib,← hi] at hsum
  linarith

theorem hull_converse [FiniteDimensional ℝ X] [Fintype A] [DecidableEq A]
    (w : A → X) (c : ℝ) (a : A) (hn : (competitors a).Nonempty)
    (hout : w a ∉ convexHull ℝ (Set.range (fun b : {b : A // b ≠ a} => w b.1))) :
    (strictRegion (affineScores w (fun _ => c)) a).Nonempty := by
  classical
  let K := convexHull ℝ (Set.range (fun b : {b : A // b ≠ a} => w b.1))
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hcompact : IsCompact K := (Set.finite_range _).isCompact_convexHull
  have hne : K.Nonempty := by
    obtain ⟨b,hb⟩ := hn
    have hb' : b ≠ a := by simpa [competitors] using hb
    exact ⟨w b,subset_convexHull ℝ _ ⟨⟨b,hb'⟩,rfl⟩⟩
  obtain ⟨q,hq,hd⟩ := exists_norm_eq_iInf_of_complete_convex hne hcompact.isComplete hK (w a)
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hK hq).mp hd
  let v := w a - q
  have hv : v ≠ 0 := by
    intro hz
    have he : w a = q := sub_eq_zero.mp hz
    exact hout (he.symm ▸ hq)
  refine ⟨v,?_⟩
  intro b hb
  have hbK : w b ∈ K := subset_convexHull ℝ _ ⟨⟨b,hb⟩,rfl⟩
  have hle := hproj (w b) hbK
  have hp : 0 < ⟪v,v⟫_ℝ := real_inner_self_pos.mpr hv
  have he : ⟪v,w a-w b⟫_ℝ=⟪v,v⟫_ℝ-⟪v,w b-q⟫_ℝ := by
    dsimp [v]
    rw [inner_sub_right,inner_sub_right,inner_sub_right]
    ring
  change affineScores w (fun _ => c) v b < affineScores w (fun _ => c) v a
  unfold affineScores
  rw [real_inner_comm (w a-w b) v,inner_sub_left] at he
  change ⟪v,w b-q⟫_ℝ ≤ 0 at hle
  linarith

theorem affine_positive_scale (w : A → X) (a : A) (h : X) (t : ℝ)
    (ht : 0 < t) (hs : h ∈ strictRegion (affineScores w (fun _ => 0)) a) :
    t • h ∈ strictRegion (affineScores w (fun _ => 0)) a := by
  intro b hb
  have hh := hs b hb
  change affineScores w (fun _ => 0) h b < affineScores w (fun _ => 0) h a at hh
  change affineScores w (fun _ => 0) (t • h) b < affineScores w (fun _ => 0) (t • h) a
  unfold affineScores at hh ⊢
  simp only [add_zero,real_inner_smul_right] at hh ⊢
  exact mul_lt_mul_of_pos_left hh ht

end LTIntRelease.LTabs.A07
