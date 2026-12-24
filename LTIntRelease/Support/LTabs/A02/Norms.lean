/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Definition 26. -/
import LTIntRelease.Support.LTabs.A02.Transfer
namespace LTIntRelease.LTabs.A02
open Set Function
open LTIntRelease.LTabs.A01
open scoped BigOperators
noncomputable section
variable {X X' Y Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/- Paper: Definition 26 "Transported norm and distance" (Section 1.3). -/
def transportedNorm (c : X ≃L[ℝ] X') (x : X') : ℝ := ‖c.symm x‖

theorem transportedNorm_nonneg (c : X ≃L[ℝ] X') (x : X') :
    0 ≤ transportedNorm c x := norm_nonneg _

theorem transportedNorm_zero_iff (c : X ≃L[ℝ] X') (x : X') :
    transportedNorm c x = 0 ↔ x = 0 := by simp [transportedNorm]

theorem transportedNorm_add (c : X ≃L[ℝ] X') (x y : X') :
    transportedNorm c (x+y) ≤ transportedNorm c x + transportedNorm c y := by
  simpa [transportedNorm,map_add] using norm_add_le (c.symm x) (c.symm y)

theorem transportedNorm_smul (c : X ≃L[ℝ] X') (a : ℝ) (x : X') :
    transportedNorm c (a • x) = ‖a‖ * transportedNorm c x := by simp [transportedNorm,norm_smul]

@[simp] theorem transportedNorm_apply (c : X ≃L[ℝ] X') (x : X) :
    transportedNorm c (c x) = ‖x‖ := by simp [transportedNorm]

/- Paper: Definition 26 "Transported norm and distance" (Section 1.3). -/
def transportedDist (c : X ≃ X') (x y : X') : ℝ := dist (c.symm x) (c.symm y)

theorem transportedDist_triangle (c : X ≃ X') (x y z : X') :
    transportedDist c x z ≤ transportedDist c x y + transportedDist c y z :=
  dist_triangle _ _ _

theorem transportedDist_comm (c : X ≃ X') (x y : X') :
    transportedDist c x y = transportedDist c y x := dist_comm _ _

theorem transportedDist_zero (c : X ≃ X') (x y : X') :
    transportedDist c x y = 0 ↔ x=y := by simp [transportedDist]

theorem transportedDist_nonneg (c : X ≃ X') (x y : X') :
    0 ≤ transportedDist c x y := dist_nonneg

@[simp] theorem transportedDist_apply (c : X ≃ X') (x y : X) :
    transportedDist c (c x) (c y) = dist x y := by simp [transportedDist]

theorem fixed_norm_bound (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (T : X →L[ℝ] Y) :
    ‖conjugateCLM c d T‖ ≤ ‖(d : Y →L[ℝ] Y')‖ * ‖T‖ * ‖(c.symm : X' →L[ℝ] X)‖ := by
  unfold conjugateCLM
  calc
    ‖(d : Y →L[ℝ] Y').comp (T.comp (c.symm : X' →L[ℝ] X))‖ ≤
      ‖(d : Y →L[ℝ] Y')‖ * ‖T.comp (c.symm : X' →L[ℝ] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(d : Y →L[ℝ] Y')‖ * (‖T‖*‖(c.symm : X' →L[ℝ] X)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

theorem conjugateCLM_symm (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (T : X →L[ℝ] Y) :
    conjugateCLM c.symm d.symm (conjugateCLM c d T) = T := by ext x; simp [conjugateCLM]

theorem fixed_norm_bound_inverse (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (T : X →L[ℝ] Y) :
    ‖T‖ ≤ ‖(d.symm : Y' →L[ℝ] Y)‖ * ‖conjugateCLM c d T‖ * ‖(c : X →L[ℝ] X')‖ := by
  simpa only [conjugateCLM_symm,ContinuousLinearEquiv.symm_symm] using
    fixed_norm_bound c.symm d.symm (conjugateCLM c d T)

theorem opNorm_change_eq (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') (T : X →L[ℝ] Y)
    (hc : ∀ x, ‖c x‖=‖x‖) (hd : ∀ y, ‖d y‖=‖y‖) :
    ‖conjugateCLM c d T‖=‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hcx : ‖c.symm x‖=‖x‖ := by simpa using (hc (c.symm x)).symm
    change ‖d (T (c.symm x))‖ ≤ _
    rw [hd,← hcx]
    exact T.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (conjugateCLM c d T).le_opNorm (c x)
    simpa [conjugateCLM,hc,hd] using h

theorem transported_operator_ratios (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (T : X →L[ℝ] Y) (x : X') :
    transportedNorm d (conjugateCLM c d T x) / transportedNorm c x =
      ‖T (c.symm x)‖ / ‖c.symm x‖ := by simp [transportedNorm,conjugateCLM]

theorem interface_commute {A A' B B' : Type*} (c : A ≃ A') (d : B ≃ B') (p : A → B) :
    ∀ x, changeStep c d p (c x)=d (p x) := changeStep_apply c d p

theorem skip_change (c d : X ≃L[ℝ] X') :
    linChange c d id = fun x => d (c.symm x) := rfl

section BlockBounds
variable {n : ℕ} {E E' F F' : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]

theorem blockNorm_change_bound (c : State E ≃L[ℝ] State E')
    (d : State F ≃L[ℝ] State F') (T : State E →L[ℝ] State F) (i j : Fin n) :
    blockNormMatrix (conjugateCLM c d T) i j ≤
      ∑ k : Fin n, blockNormMatrix (d : State F →L[ℝ] State F') i k *
        (∑ a : Fin n, blockNormMatrix T k a *
          blockNormMatrix (c.symm : State E' →L[ℝ] State E) a j) := by
  unfold conjugateCLM
  apply (blockNorm_comp_bound _ _ i j).trans
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (blockNorm_comp_bound _ _ k j) (blockNorm_nonneg _ _ _)
end BlockBounds

section Tangent
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

def tangentForm (r : Reparam P P') (G : P → P → P → ℝ) (q : P') (u v : P') :=
  G (r.backward q) (fderiv ℝ r.backward q u) (fderiv ℝ r.backward q v)

theorem tangent_form (r : Reparam P P') (G : P → P → P → ℝ) (p u v : P)
    (hp : p ∈ r.source) :
    tangentForm r G (r.forward p) (fderiv ℝ r.forward p u) (fderiv ℝ r.forward p v) =
      G p u v := by simp [tangentForm,r.left_inv hp,tangent_inverse r p u hp,tangent_inverse r p v hp]
end Tangent

theorem transported_operator_bound_iff (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (T : X →L[ℝ] Y) (K : ℝ) :
    (∀ x, transportedNorm d (conjugateCLM c d T x) ≤ K*transportedNorm c x) ↔
      (∀ x, ‖T x‖ ≤ K*‖x‖) := by
  constructor
  · intro h x
    simpa [transportedNorm,conjugateCLM] using h (c x)
  · intro h x
    simpa [transportedNorm,conjugateCLM] using h (c.symm x)

theorem lip_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (f : X → Y) (U : Set X) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x ∈ U, ∀ y ∈ U, ‖f x-f y‖ ≤ K*‖x-y‖)
    (x y : X) (hx : x ∈ U) (hy : y ∈ U) :
    ‖linChange c d f (c x)-linChange c d f (c y)‖ ≤
      ‖(d : Y →L[ℝ] Y')‖*K*‖(c.symm : X' →L[ℝ] X)‖*‖c x-c y‖ := by
  rw [linChange_apply,linChange_apply,← map_sub]
  have h1 := (d : Y →L[ℝ] Y').le_opNorm (f x-f y)
  have h2 := (c.symm : X' →L[ℝ] X).le_opNorm (c x-c y)
  have h3 : ‖x-y‖ ≤ ‖(c.symm : X' →L[ℝ] X)‖*‖c x-c y‖ := by
    simpa [map_sub] using h2
  calc
    _ ≤ ‖(d : Y →L[ℝ] Y')‖*‖f x-f y‖ := h1
    _ ≤ ‖(d : Y →L[ℝ] Y')‖*(K*‖x-y‖) :=
      mul_le_mul_of_nonneg_left (h x hx y hy) (norm_nonneg _)
    _ ≤ ‖(d : Y →L[ℝ] Y')‖*(K*(‖(c.symm : X' →L[ℝ] X)‖*‖c x-c y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK) (norm_nonneg _)
    _ = _ := by ring

theorem finite_cap_bound {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, a i ≤ K := by
  classical
  refine ⟨∑ i, max 0 (a i),Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro i
  exact (le_max_right 0 (a i)).trans (Finset.single_le_sum (fun j _ => le_max_left 0 (a j)) (Finset.mem_univ i))

section LocalIsometry
variable {n : ℕ} {E E' F F' : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]

theorem block_change_pointwise (c : State E ≃L[ℝ] State E') (d : State F ≃L[ℝ] State F')
    (ci : ∀ i,E i ≃L[ℝ] E' i) (di : ∀ i,F i ≃L[ℝ] F' i)
    (hc : ∀ x i,c x i=ci i (x i)) (hd : ∀ x i,d x i=di i (x i))
    (T : State E →L[ℝ] State F) (i j : Fin n) :
    block (conjugateCLM c d T) i j = conjugateCLM (ci j) (di i) (block T i j) := by
  classical
  ext v
  have he : c.symm (injectCoord j v) = injectCoord j ((ci j).symm v) := by
    apply c.injective
    rw [c.apply_symm_apply]
    funext k
    rw [hc]
    by_cases hk : k=j
    · subst k
      simp [injectCoord]
    · simp [injectCoord,hk,Ne.symm hk]
  change d (T (c.symm (injectCoord j v))) i =
    di i (T (injectCoord j ((ci j).symm v)) i)
  rw [he,hd]

theorem blockNorm_change_eq_pointwise (c : State E ≃L[ℝ] State E') (d : State F ≃L[ℝ] State F')
    (ci : ∀ i,E i ≃L[ℝ] E' i) (di : ∀ i,F i ≃L[ℝ] F' i)
    (hc : ∀ x i,c x i=ci i (x i)) (hd : ∀ x i,d x i=di i (x i))
    (hci : ∀ i x, ‖ci i x‖=‖x‖) (hdi : ∀ i x, ‖di i x‖=‖x‖)
    (T : State E →L[ℝ] State F) (i j : Fin n) :
    blockNormMatrix (conjugateCLM c d T) i j=blockNormMatrix T i j := by
  unfold blockNormMatrix
  rw [block_change_pointwise c d ci di hc hd T i j]
  exact opNorm_change_eq (ci j) (di i) (block T i j) (hci j) (hdi i)
end LocalIsometry

section Multilinear
variable {m : ℕ}
theorem multilinear_eval_bound (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y) (u : Fin m → X') :
    ‖d (T (fun i => c.symm (u i)))‖ ≤
      ‖(d : Y →L[ℝ] Y')‖ * ‖T‖ * ‖(c.symm : X' →L[ℝ] X)‖^m * ∏ i, ‖u i‖ := by
  classical
  have hprod : (∏ i : Fin m, ‖c.symm (u i)‖) ≤
      ∏ i : Fin m, ‖(c.symm : X' →L[ℝ] X)‖ * ‖u i‖ := by
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (c.symm : X' →L[ℝ] X).le_opNorm (u i))
  calc
    _ ≤ ‖(d : Y →L[ℝ] Y')‖ * ‖T (fun i => c.symm (u i))‖ := (d : Y →L[ℝ] Y').le_opNorm _
    _ ≤ ‖(d : Y →L[ℝ] Y')‖ * (‖T‖ * ∏ i : Fin m,‖c.symm (u i)‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖(d : Y →L[ℝ] Y')‖ * (‖T‖ * ∏ i : Fin m, ‖(c.symm : X' →L[ℝ] X)‖*‖u i‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]; ring
end Multilinear

theorem transported_operator_sup (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (T : X →L[ℝ] Y) :
    sSup (Set.range (fun x : X' =>
      transportedNorm d (conjugateCLM c d T x) / transportedNorm c x)) =
    sSup (Set.range (fun x : X => ‖T x‖/‖x‖)) := by
  congr 1
  ext k
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨c.symm x,(transported_operator_ratios c d T x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨c x,by simpa using transported_operator_ratios c d T (c x)⟩

section Positive
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

theorem tangent_form_positive (r : Reparam P P') (G : P → P → P → ℝ)
    (q : P') (hq : q ∈ r.target) (u : P') (hu : u ≠ 0)
    (hG : ∀ p ∈ r.source,∀ v, v ≠ 0 → 0 < G p v v) :
    0 < tangentForm r G q u u := by
  apply hG (r.backward q) (r.backward_maps hq)
  intro hz
  have hh := congrArg (fun T : P' →L[ℝ] P' => T u) (inverse_deriv_right r q hq)
  apply hu
  simpa [hz] using hh.symm
end Positive

end
end LTIntRelease.LTabs.A02
