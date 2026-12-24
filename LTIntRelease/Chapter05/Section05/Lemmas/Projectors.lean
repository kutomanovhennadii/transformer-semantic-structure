/- Auxiliary lemmas for Section 5.5 of the paper: the finite ensemble, the weighted spaces and the projectors of Definition 482. -/
import LTIntRelease.Chapter05.Section05.Definitions

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

theorem le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push_neg at hc
  nlinarith

/-! ### The finite ensemble -/

theorem FinWeight.prod_mass {X C : Type*} [Fintype X] [Fintype C] (μ : FinWeight X) (ν : FinWeight C)
    (x : X) (c : C) : (μ.prod ν).mass (x, c) = μ.mass x * ν.mass c := rfl

theorem FinWeight.nonempty {X : Type*} [Fintype X] (μ : FinWeight X) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_one
  simp at this

theorem FinWeight.minMass_le {X : Type*} [Fintype X] (μ : FinWeight X) (x : X) :
    μ.minMass ≤ μ.mass x :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact (μ.pos y).le⟩ x

theorem FinWeight.minMass_pos {X : Type*} [Fintype X] (μ : FinWeight X) : 0 < μ.minMass := by
  haveI := μ.nonempty
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite (f := μ.mass)
  unfold FinWeight.minMass
  rw [← hx]
  exact μ.pos x

/-! ### Basic facts on the weighted spaces -/

namespace WL2
variable {X : Type*} [Fintype X] {m : FinWeight X}

theorem inner_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : WL2 m E) :
    ⟪f, g⟫_ℝ = ∑ x, m.mass x * ⟪f x, g x⟫_ℝ := rfl

theorem norm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : WL2 m E) :
    ‖f‖ ^ 2 = ∑ x, m.mass x * ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  exact Finset.sum_congr rfl (fun x _ => by rw [real_inner_self_eq_norm_sq])

theorem inner_real (f g : WL2 m ℝ) : ⟪f, g⟫_ℝ = ∑ x, m.mass x * (f x * g x) := by
  rw [inner_def]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem ext {E : Type*} {f g : WL2 m E} (h : ∀ x, f x = g x) : f = g := funext h

theorem sum_apply {E : Type*} [AddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → WL2 m E)
    (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

theorem norm_mass_mul_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : WL2 m E) (x : X) : m.mass x * ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_eq f]
  exact Finset.single_le_sum (f := fun x => m.mass x * ‖f x‖ ^ 2)
    (fun y _ => mul_nonneg (m.pos y).le (sq_nonneg _)) (Finset.mem_univ x)

theorem norm_le_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : WL2 m E)
    (g : WL2 m ℝ) (h : ∀ x, ‖f x‖ ≤ g x) : ‖f‖ ≤ ‖g‖ := by
  refine le_of_sq_le_sq_nonneg (norm_nonneg _) ?_
  rw [norm_sq_eq f, norm_sq_eq g]
  refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (m.pos x).le)
  have h3 : ‖f x‖ ≤ ‖g x‖ := (h x).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  nlinarith [norm_nonneg (f x), h3]

end WL2

/-! ### The projector `P_U` -/

section Proj
variable {X : Type*} [Fintype X] (μ : FinWeight X) (U : Submodule ℝ (WL2 μ ℝ))

/-- The `k`-th element of the orthonormal basis of `U` used in `projU`. -/
def bU (k : Fin (Module.finrank ℝ U)) : WL2 μ ℝ := (stdOrthonormalBasis ℝ U k : WL2 μ ℝ)

theorem bU_mem (k : Fin (Module.finrank ℝ U)) : bU μ U k ∈ U := Submodule.coe_mem _

/-- The coefficient `E_μ[b_k g]`. -/
def coefU {V : Type*} [AddCommGroup V] [Module ℝ V] (k : Fin (Module.finrank ℝ U))
    (g : WL2 μ V) : V :=
  ∑ y, (μ.mass y * bU μ U k y) • g y

theorem projU_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (g : WL2 μ V) (x : X) :
    projU μ U g x = ∑ k, bU μ U k x • coefU μ U k g := rfl

theorem bU_orth (k l : Fin (Module.finrank ℝ U)) :
    ∑ y, μ.mass y * (bU μ U k y * bU μ U l y) = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ U).orthonormal k l
  rw [← WL2.inner_real]
  exact h

theorem coefU_const (hU : ∀ f ∈ U, ∑ x, μ.mass x * f x = 0) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (k : Fin (Module.finrank ℝ U)) (v : V) :
    coefU μ U k (WL2.mk μ fun _ => v) = 0 := by
  unfold coefU
  simp only [WL2.mk_apply, ← Finset.sum_smul]
  rw [hU _ (bU_mem μ U k), zero_smul]

theorem projU_const (hU : ∀ f ∈ U, ∑ x, μ.mass x * f x = 0) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (v : V) : projU μ U (WL2.mk μ fun _ => v) = 0 := by
  refine WL2.ext (fun x => ?_)
  rw [projU_apply]
  exact Finset.sum_eq_zero (fun k _ => by rw [coefU_const μ U hU, smul_zero])

theorem projU_comp_linear {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (ℓ : V →ₗ[ℝ] V') (g : WL2 μ V) :
    projU μ U (WL2.mk μ fun x => ℓ (g x)) = WL2.mk μ fun x => ℓ (projU μ U g x) := by
  refine WL2.ext (fun x => ?_)
  rw [projU_apply, WL2.mk_apply, projU_apply, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul]
  congr 1
  unfold coefU
  simp only [WL2.mk_apply, map_sum, map_smul]

theorem coefU_proj {V : Type*} [AddCommGroup V] [Module ℝ V] (g : WL2 μ V)
    (k : Fin (Module.finrank ℝ U)) : coefU μ U k (projU μ U g) = coefU μ U k g := by
  change ∑ y, (μ.mass y * bU μ U k y) • (projU μ U g) y = coefU μ U k g
  have hy : ∀ y, (projU μ U g) y = ∑ l, bU μ U l y • coefU μ U l g :=
    fun y => projU_apply μ U g y
  simp only [hy, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h2 : ∀ l, ∑ y, (μ.mass y * bU μ U k y * bU μ U l y) • coefU μ U l g =
      (if k = l then (1 : ℝ) else 0) • coefU μ U l g := by
    intro l
    rw [← bU_orth μ U k l, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [mul_assoc]
  simp only [h2]
  simp

theorem projU_idem {V : Type*} [AddCommGroup V] [Module ℝ V] (g : WL2 μ V) :
    projU μ U (projU μ U g) = projU μ U g := by
  refine WL2.ext (fun x => ?_)
  rw [projU_apply, projU_apply μ U g]
  simp only [coefU_proj]

theorem coefU_eq_zero_of_projU {V : Type*} [AddCommGroup V] [Module ℝ V] (g : WL2 μ V)
    (h : projU μ U g = 0) (k : Fin (Module.finrank ℝ U)) : coefU μ U k g = 0 := by
  rw [← coefU_proj, h]
  unfold coefU
  simp

theorem inner_projU {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g h : WL2 μ V) :
    ⟪projU μ U g, h⟫_ℝ = ∑ k, ⟪coefU μ U k g, coefU μ U k h⟫_ℝ := by
  rw [WL2.inner_def]
  have hx : ∀ x, ⟪projU μ U g x, h x⟫_ℝ = ∑ k, bU μ U k x * ⟪coefU μ U k g, h x⟫_ℝ := by
    intro x
    rw [projU_apply, sum_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]
  simp only [hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hc : coefU μ U k h = ∑ y, (μ.mass y * bU μ U k y) • h y := rfl
  rw [hc, inner_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [real_inner_smul_right]
  ring

theorem inner_projU_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g h : WL2 μ V) : ⟪projU μ U g, h⟫_ℝ = ⟪g, projU μ U h⟫_ℝ := by
  rw [real_inner_comm (projU μ U h) g, inner_projU, inner_projU]
  exact Finset.sum_congr rfl (fun k _ => real_inner_comm _ _)

theorem norm_sq_projU {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : WL2 μ V) :
    ‖projU μ U g‖ ^ 2 = ⟪g, projU μ U g⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_projU_comm, projU_idem]

theorem norm_projU_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : WL2 μ V) :
    ‖projU μ U g‖ ≤ ‖g‖ := by
  have h1 := norm_sq_projU μ U g
  have h2 := real_inner_le_norm g (projU μ U g)
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg g, norm_nonneg (projU μ U g)]

theorem norm_sub_projU_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : WL2 μ V) : ‖g - projU μ U g‖ ≤ ‖g‖ := by
  have h1 := norm_sq_projU μ U g
  have h3 : ‖g - projU μ U g‖ ^ 2 = ‖g‖ ^ 2 - ‖projU μ U g‖ ^ 2 := by
    rw [norm_sub_sq_real, ← h1]
    ring
  have h4 : ‖g - projU μ U g‖ ^ 2 ≤ ‖g‖ ^ 2 := by nlinarith [sq_nonneg ‖projU μ U g‖]
  exact le_of_sq_le_sq_nonneg (norm_nonneg _) h4

end Proj

/-! ### Tables -/

section Tab
variable {X C : Type*} [Fintype X] [Fintype C] (μ : FinWeight X) (ν : FinWeight C)

/-- The slice of a table at the context `c`. -/
def slice {V : Type*} [AddCommGroup V] (T : WL2 (μ.prod ν) V) (c : C) : WL2 μ V :=
  WL2.mk μ fun x => T (x, c)

theorem norm_sq_tab {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : WL2 (μ.prod ν) V) : ‖T‖ ^ 2 = ∑ x, μ.mass x * ∑ c, ν.mass c * ‖T (x, c)‖ ^ 2 := by
  rw [WL2.norm_sq_eq T, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [FinWeight.prod_mass]
  ring

theorem norm_sq_tab_slice {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : WL2 (μ.prod ν) V) : ‖T‖ ^ 2 = ∑ c, ν.mass c * ‖slice μ ν T c‖ ^ 2 := by
  rw [WL2.norm_sq_eq T, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [WL2.norm_sq_eq (slice μ ν T c), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show μ.mass x * ν.mass c * ‖T (x, c)‖ ^ 2 = ν.mass c * (μ.mass x * ‖T (x, c)‖ ^ 2)
  ring

theorem centerC_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (T : WL2 (μ.prod ν) V) (x : X)
    (c : C) : centerC μ ν T (x, c) = T (x, c) - ∑ c', ν.mass c' • T (x, c') := rfl

theorem projTab_slice {V : Type*} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ (WL2 μ ℝ))
    (T : WL2 (μ.prod ν) V) (x : X) (c : C) :
    projTab μ ν U T (x, c) = projU μ U (slice μ ν T c) x := rfl

theorem sum_norm_sub_mean {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : C → V) (m : V) (hm : m = ∑ c', ν.mass c' • v c') :
    ∑ c, ν.mass c * ‖v c - m‖ ^ 2 ≤ ∑ c, ν.mass c * ‖v c‖ ^ 2 := by
  have h : ∀ c, ‖v c - m‖ ^ 2 = ‖v c‖ ^ 2 - 2 * ⟪v c, m⟫_ℝ + ‖m‖ ^ 2 :=
    fun c => norm_sub_sq_real _ _
  have h1 : ‖m‖ ^ 2 = ∑ c, ν.mass c * ⟪v c, m⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪m, m⟫_ℝ = ⟪∑ c, ν.mass c • v c, m⟫_ℝ := by rw [← hm]
      _ = _ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun c _ => by rw [real_inner_smul_left]
  have h2 : ∑ c, ν.mass c * ‖m‖ ^ 2 = ‖m‖ ^ 2 := by
    rw [← Finset.sum_mul, ν.sum_one, one_mul]
  have h3 : ∑ c, ν.mass c * ‖v c - m‖ ^ 2 =
      ∑ c, ν.mass c * ‖v c‖ ^ 2 - 2 * ∑ c, ν.mass c * ⟪v c, m⟫_ℝ + ∑ c, ν.mass c * ‖m‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [h c]
    ring
  rw [h3, h2, ← h1]
  nlinarith [sq_nonneg ‖m‖]

theorem norm_centerC_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : WL2 (μ.prod ν) V) : ‖centerC μ ν T‖ ≤ ‖T‖ := by
  refine le_of_sq_le_sq_nonneg (norm_nonneg _) ?_
  rw [norm_sq_tab μ ν (centerC μ ν T), norm_sq_tab μ ν T]
  refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (μ.pos x).le)
  have h := sum_norm_sub_mean ν (fun c => T (x, c)) (∑ c', ν.mass c' • T (x, c')) rfl
  simp only [centerC_apply]
  exact h

theorem norm_projTab_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) V) : ‖projTab μ ν U T‖ ≤ ‖T‖ := by
  refine le_of_sq_le_sq_nonneg (norm_nonneg _) ?_
  rw [norm_sq_tab_slice μ ν (projTab μ ν U T), norm_sq_tab_slice μ ν T]
  refine Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ (ν.pos c).le)
  have h : slice μ ν (projTab μ ν U T) c = projU μ U (slice μ ν T c) := rfl
  rw [h]
  have := norm_projU_le μ U (slice μ ν T c)
  nlinarith [norm_nonneg (projU μ U (slice μ ν T c))]

theorem norm_Qop_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) V) : ‖Qop μ ν U T‖ ≤ ‖T‖ :=
  (norm_projTab_le μ ν U (centerC μ ν T)).trans (norm_centerC_le μ ν T)

theorem centerC_of_const_c {V : Type*} [AddCommGroup V] [Module ℝ V] (T : WL2 (μ.prod ν) V)
    (g : X → V) (hT : ∀ x c, T (x, c) = g x) : centerC μ ν T = 0 := by
  refine WL2.ext (fun p => ?_)
  obtain ⟨x, c⟩ := p
  rw [centerC_apply]
  simp only [hT, ← Finset.sum_smul, ν.sum_one, one_smul, sub_self, WL2.zero_apply]

theorem Qop_const_c {V : Type*} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ (WL2 μ ℝ))
    (T : WL2 (μ.prod ν) V) (g : X → V) (hT : ∀ x c, T (x, c) = g x) : Qop μ ν U T = 0 := by
  show projTab μ ν U (centerC μ ν T) = 0
  rw [centerC_of_const_c μ ν T g hT, map_zero]

theorem Qop_const_x {V : Type*} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ (WL2 μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, μ.mass x * f x = 0) (T : WL2 (μ.prod ν) V) (h : C → V)
    (hT : ∀ x c, T (x, c) = h c) : Qop μ ν U T = 0 := by
  refine WL2.ext (fun p => ?_)
  obtain ⟨x, c⟩ := p
  show projTab μ ν U (centerC μ ν T) (x, c) = 0
  rw [projTab_slice]
  have : slice μ ν (centerC μ ν T) c =
      WL2.mk μ fun _ => h c - ∑ c', ν.mass c' • h c' := by
    refine WL2.ext (fun y => ?_)
    show centerC μ ν T (y, c) = _
    rw [centerC_apply]
    simp only [hT, WL2.mk_apply]
  simp only [this, projU_const μ U hU, WL2.zero_apply]

theorem Qop_linear_kill {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    (U : Submodule ℝ (WL2 μ ℝ)) (ℓ : C → W →ₗ[ℝ] V) (r : X → W)
    (hr : ∀ k, coefU μ U k (WL2.mk μ r) = 0) :
    Qop μ ν U (WL2.mk (μ.prod ν) fun p => ℓ p.2 (r p.1)) = 0 := by
  refine WL2.ext (fun p => ?_)
  obtain ⟨x, c⟩ := p
  show projTab μ ν U (centerC μ ν _) (x, c) = 0
  rw [projTab_slice, projU_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have h1 : coefU μ U k (slice μ ν (centerC μ ν
      (WL2.mk (μ.prod ν) fun p => ℓ p.2 (r p.1))) c) =
      (ℓ c - ∑ c', ν.mass c' • ℓ c') (coefU μ U k (WL2.mk μ r)) := by
    unfold coefU
    rw [map_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [map_smul]
    congr 1
    show centerC μ ν _ (y, c) = _
    rw [centerC_apply]
    simp [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h1, hr k, map_zero, smul_zero]

end Tab

end
end LTIntRelease.LTInt.Ch5
