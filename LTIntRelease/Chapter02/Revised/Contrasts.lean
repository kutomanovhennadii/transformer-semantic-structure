/- Language and semantic patterns.
In the paper: Section 2.15.
Related paper statements: Definition 204, Proposition 206, Definition 207. -/
import LTIntRelease.Chapter02.Revised.Recognition
import LTIntRelease.Chapter02.Core.Hierarchy

/-!
# Chapter 2 of the paper: joint contrasts

Formalization of the statements of the paper listed in the header.

Functions on `X = U × V` are considered with the inner product `⟨g,h⟩ = Σ μ g h`.
The space of joint contrasts `H₀` is defined as in the paper (`InH0`); its form with zero
conditional sums is the subspace `H0sub`. Independence of the sum `V_U + V_V + H₀` is proved for
any positive masses, and the dimension of `H₀` for any nonzero masses; the product measure is needed
only for the orthogonality `V_U ⊥ V_V` and for the explicit decomposition.

The Hoeffding–Efron–Stein decomposition is given by the defining properties of the paper (`IsHES`). Its
uniqueness is proved for any finite measure with positive masses, so the interaction
degree is well defined. The formation order is the rank of a history from the adopted
formalization of the pattern language (`RankSpec`, `rank_unique`).
-/

namespace LTIntRelease.LTInt.P01R
noncomputable section
open Finset

/-! ## The space of joint contrasts (items 1–3) -/

section Contrasts
variable {U V : Type*} [Fintype U] [Fintype V]
variable (μ : U × V → ℝ)

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- Inner product `⟨g,h⟩ = E_μ[gh]`. -/
def ip (g h : U × V → ℝ) : ℝ := ∑ x, μ x * g x * h x

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15);
   Definition 207 "Correlation immunity" (Section 2.15). -/
/-- Centered function: `E_μ g = 0`. -/
def Centered (g : U × V → ℝ) : Prop := ∑ x, μ x * g x = 0

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- A function in `V_U`: a centered function of the first group of roles. -/
def InVU (g : U × V → ℝ) : Prop := Centered μ g ∧ ∃ g1 : U → ℝ, ∀ x, g x = g1 x.1

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- A function in `V_V`: a centered function of the second group of roles. -/
def InVV (g : U × V → ℝ) : Prop := Centered μ g ∧ ∃ g2 : V → ℝ, ∀ x, g x = g2 x.2

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- A function in `H₀ = L²₀(μ) ∩ (V_U + V_V)^⊥`. -/
def InH0 (ξ : U × V → ℝ) : Prop :=
  Centered μ ξ ∧ ∀ g h, InVU μ g → InVV μ h → ip μ ξ (g + h) = 0

/-- Conditional mean `E_μ[ξ | u]`. -/
def condU (ξ : U × V → ℝ) (u : U) : ℝ := (∑ v, μ (u, v) * ξ (u, v)) / ∑ v, μ (u, v)

/-- Conditional mean `E_μ[ξ | v]`. -/
def condV (ξ : U × V → ℝ) (v : V) : ℝ := (∑ u, μ (u, v) * ξ (u, v)) / ∑ u, μ (u, v)

/-- Multiplication of a function by the weights `μ`. -/
def mulW : (U × V → ℝ) →ₗ[ℝ] (U × V → ℝ) where
  toFun ξ := fun x => μ x * ξ x
  map_add' a b := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Row and column sums of a function on `U × V`. -/
def margins : (U × V → ℝ) →ₗ[ℝ] (U → ℝ) × (V → ℝ) where
  toFun η := (fun u => ∑ v, η (u, v), fun v => ∑ u, η (u, v))
  map_add' a b := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' c a := by
    ext <;> simp [Finset.mul_sum]

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15);
   Definition 207 "Correlation immunity" (Section 2.15). -/
/-- Subspace of functions with zero conditional sums over each group of roles. -/
def H0sub : Submodule ℝ (U × V → ℝ) := LinearMap.ker (margins ∘ₗ mulW μ)

theorem mem_H0sub (ξ : U × V → ℝ) :
    ξ ∈ H0sub μ ↔
      (∀ u, ∑ v, μ (u, v) * ξ (u, v) = 0) ∧ ∀ v, ∑ u, μ (u, v) * ξ (u, v) = 0 := by
  simp only [H0sub, LinearMap.mem_ker, LinearMap.comp_apply, margins, mulW, LinearMap.coe_mk,
    AddHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]

/-- Inner product with a function of the form `g₁(u) + g₂(v)`, via conditional sums. -/
theorem ip_sep (ξ : U × V → ℝ) (g1 : U → ℝ) (g2 : V → ℝ) :
    ip μ ξ ((fun x => g1 x.1) + fun x => g2 x.2) =
      ∑ u, g1 u * (∑ v, μ (u, v) * ξ (u, v)) + ∑ v, g2 v * ∑ u, μ (u, v) * ξ (u, v) := by
  unfold ip
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring

/-- A function in `H0sub` is orthogonal to every function of the form `g₁(u) + g₂(v)`, including
an uncentered one. -/
theorem ip_H0sub_sep {ξ : U × V → ℝ} (hξ : ξ ∈ H0sub μ) (g1 : U → ℝ) (g2 : V → ℝ) :
    ip μ ξ ((fun x => g1 x.1) + fun x => g2 x.2) = 0 := by
  rw [mem_H0sub] at hξ
  rw [ip_sep]
  simp [hξ.1, hξ.2]

theorem centered_of_H0sub {ξ : U × V → ℝ} (hξ : ξ ∈ H0sub μ) : Centered μ ξ := by
  rw [mem_H0sub] at hξ
  unfold Centered
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero (fun u _ => hξ.1 u)

theorem sum_ind_fst [DecidableEq U] (u0 : U) (F : U × V → ℝ) :
    ∑ x, F x * (if x.1 = u0 then 1 else 0) = ∑ v, F (u0, v) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u0]
  · simp
  · intro u _ hu
    simp [hu]
  · intro h
    exact absurd (mem_univ u0) h

theorem sum_ind_snd [DecidableEq V] (v0 : V) (F : U × V → ℝ) :
    ∑ x, F x * (if x.2 = v0 then 1 else 0) = ∑ u, F (u, v0) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single v0]
  · simp
  · intro v _ hv
    simp [hv]
  · intro h
    exact absurd (mem_univ v0) h

/-- Item 1, in the form of conditional sums. -/
theorem inH0_iff (hμ1 : ∑ x, μ x = 1) (ξ : U × V → ℝ) : InH0 μ ξ ↔ ξ ∈ H0sub μ := by
  classical
  constructor
  · rintro ⟨hc, h⟩
    have hR : ∑ u, ∑ v, μ (u, v) * ξ (u, v) = 0 := by
      unfold Centered at hc
      rw [Fintype.sum_prod_type] at hc
      exact hc
    have hC : ∑ v, ∑ u, μ (u, v) * ξ (u, v) = 0 := by
      rw [Finset.sum_comm]
      exact hR
    rw [mem_H0sub]
    constructor
    · intro u0
      obtain ⟨m0, hm0⟩ : ∃ m : ℝ, m = ∑ v, μ (u0, v) := ⟨_, rfl⟩
      obtain ⟨g1, hg1⟩ : ∃ g : U → ℝ, ∀ u, g u = (if u = u0 then (1 : ℝ) else 0) - m0 :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨g2, hg2⟩ : ∃ g : V → ℝ, ∀ v, g v = 0 := ⟨_, fun _ => rfl⟩
      have hg : InVU μ (fun x => g1 x.1) := by
        refine ⟨?_, g1, fun x => rfl⟩
        unfold Centered
        have e : ∀ x : U × V, μ x * g1 x.1 = μ x * (if x.1 = u0 then 1 else 0) - m0 * μ x :=
          fun x => by
            rw [hg1]
            ring
        rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, sum_ind_fst,
          ← Finset.mul_sum, hμ1, ← hm0]
        ring
      have hh : InVV μ (fun x => g2 x.2) := by
        refine ⟨?_, g2, fun x => rfl⟩
        unfold Centered
        simp [hg2]
      have key := h _ _ hg hh
      rw [ip_sep] at key
      simp only [hg1, hg2, zero_mul, Finset.sum_const_zero, add_zero, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        mem_univ, if_true, ← Finset.mul_sum, hR, mul_zero, sub_zero] at key
      exact key
    · intro v0
      obtain ⟨n0, hn0⟩ : ∃ m : ℝ, m = ∑ u, μ (u, v0) := ⟨_, rfl⟩
      obtain ⟨g1, hg1⟩ : ∃ g : U → ℝ, ∀ u, g u = 0 := ⟨_, fun _ => rfl⟩
      obtain ⟨g2, hg2⟩ : ∃ g : V → ℝ, ∀ v, g v = (if v = v0 then (1 : ℝ) else 0) - n0 :=
        ⟨_, fun _ => rfl⟩
      have hg : InVU μ (fun x => g1 x.1) := by
        refine ⟨?_, g1, fun x => rfl⟩
        unfold Centered
        simp [hg1]
      have hh : InVV μ (fun x => g2 x.2) := by
        refine ⟨?_, g2, fun x => rfl⟩
        unfold Centered
        have e : ∀ x : U × V, μ x * g2 x.2 = μ x * (if x.2 = v0 then 1 else 0) - n0 * μ x :=
          fun x => by
            rw [hg2]
            ring
        rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, sum_ind_snd,
          ← Finset.mul_sum, hμ1, ← hn0]
        ring
      have key := h _ _ hg hh
      rw [ip_sep] at key
      simp only [hg1, hg2, zero_mul, Finset.sum_const_zero, zero_add, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        mem_univ, if_true, ← Finset.mul_sum, hC, mul_zero, sub_zero] at key
      exact key
  · intro hξ
    refine ⟨centered_of_H0sub μ hξ, fun g h hg hh => ?_⟩
    obtain ⟨-, g1, hg1⟩ := hg
    obtain ⟨-, g2, hh2⟩ := hh
    have e : g + h = (fun x => g1 x.1) + fun x => g2 x.2 := by
      funext x
      simp only [Pi.add_apply, hg1 x, hh2 x]
    rw [e]
    exact ip_H0sub_sep μ hξ g1 g2

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 1: a function lies in `H₀` if and only if
`E_μ[ξ | u] = 0` and `E_μ[ξ | v] = 0`. -/
theorem contrast_iff_cond (hμ1 : ∑ x, μ x = 1) (hpos : ∀ x, 0 < μ x) (ξ : U × V → ℝ) :
    InH0 μ ξ ↔ (∀ u, condU μ ξ u = 0) ∧ ∀ v, condV μ ξ v = 0 := by
  rw [inH0_iff μ hμ1, mem_H0sub]
  have cu : ∀ u, condU μ ξ u = 0 ↔ ∑ v, μ (u, v) * ξ (u, v) = 0 := by
    intro u
    unfold condU
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact h
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => (hpos (u, v)).le)).mp h
        exact Finset.sum_eq_zero (fun v hv => by rw [h0 v hv, zero_mul])
    · exact Or.inl
  have cv : ∀ v, condV μ ξ v = 0 ↔ ∑ u, μ (u, v) * ξ (u, v) = 0 := by
    intro v
    unfold condV
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact h
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => (hpos (u, v)).le)).mp h
        exact Finset.sum_eq_zero (fun u hu => by rw [h0 u hu, zero_mul])
    · exact Or.inl
  simp only [cu, cv]

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 3: `‖ξ − g₁ − g₂‖² = ‖ξ‖² + ‖g₁ + g₂‖²` for all `g₁(u)`, `g₂(v)`. -/
theorem contrast_pythagoras {ξ : U × V → ℝ} (hξ : ξ ∈ H0sub μ) (g1 : U → ℝ) (g2 : V → ℝ) :
    ip μ (ξ - ((fun x => g1 x.1) + fun x => g2 x.2))
        (ξ - ((fun x => g1 x.1) + fun x => g2 x.2)) =
      ip μ ξ ξ + ip μ ((fun x => g1 x.1) + fun x => g2 x.2)
        ((fun x => g1 x.1) + fun x => g2 x.2) := by
  have h0 := ip_H0sub_sep μ hξ g1 g2
  generalize ((fun x => g1 x.1) + fun x => g2 x.2 : U × V → ℝ) = G at h0 ⊢
  unfold ip at h0 ⊢
  have e : ∀ x : U × V, μ x * (ξ - G) x * (ξ - G) x =
      μ x * ξ x * ξ x + μ x * G x * G x - 2 * (μ x * ξ x * G x) := fun x => by
    simp only [Pi.sub_apply]
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, mul_zero, sub_zero]

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 3: the best additive approximation of a joint contrast by functions
of the individual roles is zero. -/
theorem contrast_best_additive (hμ : ∀ x, 0 ≤ μ x) {ξ : U × V → ℝ} (hξ : ξ ∈ H0sub μ)
    (g1 : U → ℝ) (g2 : V → ℝ) :
    ip μ ξ ξ ≤ ip μ (ξ - ((fun x => g1 x.1) + fun x => g2 x.2))
      (ξ - ((fun x => g1 x.1) + fun x => g2 x.2)) := by
  rw [contrast_pythagoras μ hξ g1 g2]
  have : 0 ≤ ip μ ((fun x => g1 x.1) + fun x => g2 x.2) ((fun x => g1 x.1) + fun x => g2 x.2) :=
    Finset.sum_nonneg (fun x _ => by rw [mul_assoc]; exact mul_nonneg (hμ x) (mul_self_nonneg _))
  linarith

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 2: for positive masses the sum `V_U + V_V + H₀` is direct.
The product measure is not needed for this. -/
theorem decomp_independent (hpos : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) {g1 g2 ξ : U × V → ℝ}
    (h1 : InVU μ g1) (h2 : InVV μ g2) (hξ : ξ ∈ H0sub μ) (h0 : g1 + g2 + ξ = 0) :
    g1 = 0 ∧ g2 = 0 ∧ ξ = 0 := by
  obtain ⟨hc1, f1, hf1⟩ := h1
  obtain ⟨-, f2, hf2⟩ := h2
  have hs : ∀ x, g1 x + g2 x = -ξ x := fun x => by
    have := congrFun h0 x
    simp only [Pi.add_apply, Pi.zero_apply] at this
    linarith
  have hss : ∑ x, μ x * (g1 x + g2 x) * (g1 x + g2 x) = 0 := by
    have e : g1 + g2 = (fun x => f1 x.1) + fun x => f2 x.2 := by
      funext x
      simp only [Pi.add_apply, hf1 x, hf2 x]
    have h3 := ip_H0sub_sep μ hξ f1 f2
    rw [← e] at h3
    unfold ip at h3
    have e2 : ∀ x, μ x * (g1 x + g2 x) * (g1 x + g2 x) = -(μ x * ξ x * (g1 + g2) x) :=
      fun x => by
        rw [Pi.add_apply, hs x]
        ring
    rw [Finset.sum_congr rfl (fun x _ => e2 x), Finset.sum_neg_distrib, h3, neg_zero]
  have hzero : ∀ x, g1 x + g2 x = 0 := by
    have hnn : ∀ x ∈ (univ : Finset (U × V)), 0 ≤ μ x * (g1 x + g2 x) * (g1 x + g2 x) :=
      fun x _ => by
        rw [mul_assoc]
        exact mul_nonneg (hpos x).le (mul_self_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hss
    intro x
    have hx := hall x (mem_univ x)
    rw [mul_assoc] at hx
    have := (mul_eq_zero.mp hx).resolve_left (hpos x).ne'
    exact mul_self_eq_zero.mp this
  have hconst : ∀ x x', g1 x = g1 x' := by
    intro x x'
    have e1 := hzero x
    have e2 := hzero (x'.1, x.2)
    rw [hf1 x, hf2 x] at e1
    rw [hf1 (x'.1, x.2), hf2 (x'.1, x.2)] at e2
    rw [hf1 x, hf1 x']
    linarith
  have hg1 : g1 = 0 := by
    funext x
    unfold Centered at hc1
    have : ∑ y, μ y * g1 y = g1 x * ∑ y, μ y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by rw [hconst y x]; ring)
    rw [this, hμ1, mul_one] at hc1
    simpa using hc1
  have hg2 : g2 = 0 := by
    funext x
    have := hzero x
    rw [hg1] at this
    simpa using this
  refine ⟨hg1, hg2, ?_⟩
  funext x
  have := congrFun h0 x
  simp only [hg1, hg2, Pi.add_apply, Pi.zero_apply, zero_add] at this
  simpa using this

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 2: `dim H₀ = (|U| − 1)(|V| − 1)`. The formula holds for any nonzero
masses; the product measure is not needed for it. -/
theorem finrank_H0 [Nonempty U] [Nonempty V] (hne : ∀ x, μ x ≠ 0) :
    Module.finrank ℝ (H0sub μ) = (Fintype.card U - 1) * (Fintype.card V - 1) := by
  classical
  let e : (U × V → ℝ) ≃ₗ[ℝ] (U × V → ℝ) :=
    { mulW μ with
      invFun := fun η x => η x / μ x
      left_inv := fun ξ => by
        funext x
        simp [mulW, hne x]
      right_inv := fun η => by
        funext x
        show μ x * (η x / μ x) = η x
        field_simp [hne x] }
  have he : (e : (U × V → ℝ) →ₗ[ℝ] (U × V → ℝ)) = mulW μ := rfl
  have h1 : Module.finrank ℝ (H0sub μ) =
      Module.finrank ℝ (LinearMap.ker (margins (U := U) (V := V))) := by
    rw [H0sub, LinearMap.ker_comp, ← he, Submodule.comap_equiv_eq_map_symm,
      LinearEquiv.finrank_map_eq]
  let ψ : (U → ℝ) × (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∑ u, p.1 u - ∑ v, p.2 v
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }
  obtain ⟨u0⟩ := ‹Nonempty U›
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hrange : LinearMap.range (margins (U := U) (V := V)) = LinearMap.ker ψ := by
    ext ⟨r, c⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨η, hη⟩
      have hr : r = fun u => ∑ v, η (u, v) := (congrArg Prod.fst hη).symm
      have hc : c = fun v => ∑ u, η (u, v) := (congrArg Prod.snd hη).symm
      show ∑ u, r u - ∑ v, c v = 0
      rw [hr, hc]
      simp only
      rw [Finset.sum_comm, sub_self]
    · intro h
      have hsum : ∑ u, r u = ∑ v, c v := by
        have h' : ∑ u, r u - ∑ v, c v = 0 := h
        linarith
      refine ⟨fun x => (if x.2 = v0 then r x.1 else 0) + (if x.1 = u0 then c x.2 else 0) -
        (if x.1 = u0 ∧ x.2 = v0 then ∑ u, r u else 0), ?_⟩
      simp only [margins, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      constructor
      · funext u
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        by_cases hu : u = u0
        · subst hu
          simp only [true_and, if_true, Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ]
          rw [hsum]
          ring
        · simp [hu, Finset.sum_ite_eq', Finset.sum_ite_eq]
      · funext v
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        by_cases hv : v = v0
        · subst hv
          simp only [and_true, if_true, Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ]
          ring
        · simp [hv, Finset.sum_ite_eq', Finset.sum_ite_eq]
  have hψsurj : LinearMap.range ψ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨(fun u => if u = u0 then t else 0, 0), ?_⟩
    show ∑ u, (if u = u0 then t else 0) - ∑ v, (0 : V → ℝ) v = t
    simp
  have hψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hψsurj, finrank_top, Module.finrank_self, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hψ
  have hΦ := LinearMap.finrank_range_add_finrank_ker (margins (U := U) (V := V))
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at hΦ
  rw [h1]
  have hU : 1 ≤ Fintype.card U := Fintype.card_pos
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card U = n + 1 := ⟨Fintype.card U - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [hn, hm] at hψ hΦ ⊢
  simp only [Nat.add_sub_cancel]
  have hk : Module.finrank ℝ (LinearMap.ker ψ) = n + m + 1 := by omega
  rw [hk] at hΦ
  nlinarith [hΦ]

section Product
variable (a : U → ℝ) (b : V → ℝ)

theorem sum_prod_sep (f : U → ℝ) (k : V → ℝ) :
    ∑ x : U × V, a x.1 * b x.2 * (f x.1 * k x.2) = (∑ u, a u * f u) * ∑ v, b v * k v := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

theorem sum_prod_fst (f : U → ℝ) :
    ∑ x : U × V, a x.1 * b x.2 * f x.1 = (∑ u, a u * f u) * ∑ v, b v := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

theorem sum_prod_snd (k : V → ℝ) :
    ∑ x : U × V, a x.1 * b x.2 * k x.2 = (∑ u, a u) * ∑ v, b v * k v := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 2: for a product measure, `V_U ⊥ V_V`. -/
theorem VU_orth_VV (hb1 : ∑ v, b v = 1) {g h : U × V → ℝ}
    (hg : InVU (fun x => a x.1 * b x.2) g) (hh : InVV (fun x => a x.1 * b x.2) h) :
    ip (fun x => a x.1 * b x.2) g h = 0 := by
  obtain ⟨hgc, g1, hg1⟩ := hg
  obtain ⟨-, g2, hh2⟩ := hh
  have hA : ∑ u, a u * g1 u = 0 := by
    have hc : ∑ x : U × V, a x.1 * b x.2 * g x = 0 := hgc
    have e : ∀ x : U × V, a x.1 * b x.2 * g x = a x.1 * b x.2 * g1 x.1 := fun x => by
      rw [hg1 x]
    rw [Finset.sum_congr rfl (fun x _ => e x), sum_prod_fst, hb1, mul_one] at hc
    exact hc
  unfold ip
  have e : ∀ x : U × V, a x.1 * b x.2 * g x * h x = a x.1 * b x.2 * (g1 x.1 * g2 x.2) :=
    fun x => by
      rw [hg1 x, hh2 x]
      ring
  rw [Finset.sum_congr rfl (fun x _ => e x), sum_prod_sep, hA, zero_mul]

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 2: for a product measure, every centered function is a sum of
functions from `V_U`, `V_V` and `H₀`; the summands are the conditional means `E[g|u]`, `E[g|v]` and the remainder. -/
theorem decomp_exists (ha1 : ∑ u, a u = 1) (hb1 : ∑ v, b v = 1) {g : U × V → ℝ}
    (hg : Centered (fun x => a x.1 * b x.2) g) :
    ∃ g1 g2 ξ, InVU (fun x => a x.1 * b x.2) g1 ∧ InVV (fun x => a x.1 * b x.2) g2 ∧
      ξ ∈ H0sub (fun x => a x.1 * b x.2) ∧ g = g1 + g2 + ξ := by
  obtain ⟨m1, hm1⟩ : ∃ m : U → ℝ, ∀ u, m u = ∑ v, b v * g (u, v) := ⟨_, fun _ => rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : V → ℝ, ∀ v, m v = ∑ u, a u * g (u, v) := ⟨_, fun _ => rfl⟩
  have hG : ∑ u, ∑ v, a u * b v * g (u, v) = 0 := by
    unfold Centered at hg
    rw [Fintype.sum_prod_type] at hg
    exact hg
  have hA : ∑ u, a u * m1 u = 0 := by
    simp only [hm1, Finset.mul_sum]
    rw [← hG]
    exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
  have hB : ∑ v, b v * m2 v = 0 := by
    simp only [hm2, Finset.mul_sum]
    rw [Finset.sum_comm, ← hG]
    exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
  refine ⟨fun x => m1 x.1, fun x => m2 x.2, fun x => g x - m1 x.1 - m2 x.2, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, m1, fun x => rfl⟩
    show ∑ x : U × V, a x.1 * b x.2 * m1 x.1 = 0
    rw [sum_prod_fst, hA, zero_mul]
  · refine ⟨?_, m2, fun x => rfl⟩
    show ∑ x : U × V, a x.1 * b x.2 * m2 x.2 = 0
    rw [sum_prod_snd, hB, mul_zero]
  · rw [mem_H0sub]
    constructor
    · intro u
      have e : ∀ v, a (u, v).1 * b (u, v).2 * (g (u, v) - m1 (u, v).1 - m2 (u, v).2) =
          a u * (b v * g (u, v)) - a u * m1 u * b v - a u * (b v * m2 v) := fun v => by
        simp only
        ring
      rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hb1, hB, ← hm1]
      ring
    · intro v
      have e : ∀ u, a (u, v).1 * b (u, v).2 * (g (u, v) - m1 (u, v).1 - m2 (u, v).2) =
          b v * (a u * g (u, v)) - b v * (a u * m1 u) - b v * m2 v * a u := fun u => by
        simp only
        ring
      rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ha1, hA, ← hm2]
      ring
  · funext x
    simp only [Pi.add_apply]
    ring

end Product

end Contrasts

/-! ## The Hoeffding–Efron–Stein decomposition and the interaction degree -/

section HES
variable {Ω Z T : Type*} [Fintype Ω] [DecidableEq Z]

theorem condE_sub (μ f f' : Ω → ℝ) (obs : T → Ω → Z) (t : T) (ω : Ω) :
    condE μ (fun ω => f ω - f' ω) obs t ω = condE μ f obs t ω - condE μ f' obs t ω := by
  unfold condE
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun ω' _ => by ring)

theorem condE_zero (μ : Ω → ℝ) (obs : T → Ω → Z) (t : T) (ω : Ω) :
    condE μ (fun _ => 0) obs t ω = 0 := by
  unfold condE
  simp

/-- Property of the conditional mean: if `h` is constant on the cells of the partition `obs t`, then
`E[f h] = E[E[f | obs t] h]`. -/
theorem tower (μ f h : Ω → ℝ) (obs : T → Ω → Z) (hμ : ∀ ω, 0 ≤ μ ω) (t : T)
    (hh : ∀ ω ω', obs t ω = obs t ω' → h ω = h ω') :
    ∑ ω, μ ω * f ω * h ω = ∑ ω, μ ω * condE μ f obs t ω * h ω := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := obs t) (t := univ.image (obs t))
      (fun ω _ => mem_image_of_mem (obs t) (mem_univ ω)) (fun ω => μ ω * f ω * h ω),
    ← Finset.sum_fiberwise_of_maps_to (g := obs t) (t := univ.image (obs t))
      (fun ω _ => mem_image_of_mem (obs t) (mem_univ ω))
      (fun ω => μ ω * condE μ f obs t ω * h ω)]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  obtain ⟨ω0, -, rfl⟩ := mem_image.mp hz
  have hcell : univ.filter (fun ω => obs t ω = obs t ω0) = cellOf obs t ω0 := rfl
  rw [hcell]
  have e1 : ∀ ω ∈ cellOf obs t ω0, μ ω * f ω * h ω = μ ω * f ω * h ω0 := fun ω hω => by
    simp only [cellOf, mem_filter, mem_univ, true_and] at hω
    rw [hh ω ω0 hω]
  have e2 : ∀ ω ∈ cellOf obs t ω0,
      μ ω * condE μ f obs t ω * h ω = μ ω * condE μ f obs t ω * h ω0 := fun ω hω => by
    simp only [cellOf, mem_filter, mem_univ, true_and] at hω
    rw [hh ω ω0 hω]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  exact (cell_sum μ f obs hμ t _ (fun ω hω ω' h' => by
    simp only [cellOf, mem_filter, mem_univ, true_and] at hω ⊢
    rw [h', hω])).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The function `g` depends only on the roles indexed by `I`. -/
def DependsOnRoles (obs : Finset ι → Ω → Z) (I : Finset ι) (g : Ω → ℝ) : Prop :=
  ∀ ω ω', obs I ω = obs I ω' → g ω = g ω'

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- Hoeffding–Efron–Stein decomposition: `g = Σ_I g_I`, where `g_I` depends only on the roles
in `I`, and `E[g_I | x_J] = 0` for every set `J` not containing `I`. -/
structure IsHES (μ : Ω → ℝ) (obs : Finset ι → Ω → Z) (g : Ω → ℝ) (G : Finset ι → Ω → ℝ) :
    Prop where
  sum_eq : ∀ ω, ∑ I, G I ω = g ω
  dep : ∀ I, DependsOnRoles obs I (G I)
  cond : ∀ I J, ¬ I ⊆ J → ∀ ω, condE μ (G I) obs J ω = 0

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- Uniqueness of the Hoeffding–Efron–Stein decomposition for positive masses. The
product measure is not needed for uniqueness. -/
theorem hes_unique (μ : Ω → ℝ) (obs : Finset ι → Ω → Z) (hμ : ∀ ω, 0 < μ ω) {g : Ω → ℝ}
    {G G' : Finset ι → Ω → ℝ} (hG : IsHES μ obs g G) (hG' : IsHES μ obs g G') :
    ∀ I ω, G I ω = G' I ω := by
  obtain ⟨D, hD⟩ : ∃ D : Finset ι → Ω → ℝ, ∀ I ω, D I ω = G I ω - G' I ω :=
    ⟨fun I ω => G I ω - G' I ω, fun _ _ => rfl⟩
  have hsum : ∀ ω, ∑ I, D I ω = 0 := fun ω => by
    simp only [hD, Finset.sum_sub_distrib, hG.sum_eq, hG'.sum_eq, sub_self]
  have hdep : ∀ I, DependsOnRoles obs I (D I) := fun I ω ω' h => by
    rw [hD, hD, hG.dep I ω ω' h, hG'.dep I ω ω' h]
  have hcond : ∀ I J, ¬ I ⊆ J → ∀ ω, condE μ (D I) obs J ω = 0 := fun I J h ω => by
    have e : D I = fun ω => G I ω - G' I ω := funext (hD I)
    rw [e, condE_sub, hG.cond I J h ω, hG'.cond I J h ω, sub_self]
  have hμ0 : ∀ ω, 0 ≤ μ ω := fun ω => (hμ ω).le
  have horth : ∀ I J, I ≠ J → ∑ ω, μ ω * D I ω * D J ω = 0 := by
    intro I J hIJ
    by_cases hsub : I ⊆ J
    · have hJI : ¬ J ⊆ I := fun h => hIJ (Finset.Subset.antisymm hsub h)
      have e : ∑ ω, μ ω * D I ω * D J ω = ∑ ω, μ ω * D J ω * D I ω :=
        Finset.sum_congr rfl (fun ω _ => by ring)
      rw [e, tower μ (D J) (D I) obs hμ0 I (hdep I)]
      simp [hcond J I hJI]
    · rw [tower μ (D I) (D J) obs hμ0 J (hdep J)]
      simp [hcond I J hsub]
  have hexp : ∀ ω, μ ω * (∑ I, D I ω) * (∑ J, D J ω) = ∑ I, ∑ J, μ ω * D I ω * D J ω :=
    fun ω => by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      ring
  have htot : ∑ I, ∑ ω, μ ω * D I ω * D I ω = 0 := by
    have h0 : ∑ ω, μ ω * (∑ I, D I ω) * (∑ J, D J ω) = 0 := by simp [hsum]
    rw [Finset.sum_congr rfl (fun ω _ => hexp ω), Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.sum_comm, Finset.sum_eq_single I]
    · intro J _ hJ
      exact horth I J (Ne.symm hJ)
    · intro h
      exact absurd (mem_univ I) h
  have hnn : ∀ I ∈ (univ : Finset (Finset ι)), 0 ≤ ∑ ω, μ ω * D I ω * D I ω := fun I _ =>
    Finset.sum_nonneg (fun ω _ => by rw [mul_assoc]; exact mul_nonneg (hμ0 ω) (mul_self_nonneg _))
  intro I ω
  have hI := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htot I (mem_univ I)
  have hω := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by
    rw [mul_assoc]; exact mul_nonneg (hμ0 ω) (mul_self_nonneg (D I ω)))).mp hI ω (mem_univ ω)
  rw [mul_assoc] at hω
  have h2 := mul_self_eq_zero.mp ((mul_eq_zero.mp hω).resolve_left (hμ ω).ne')
  rw [hD] at h2
  linarith

/- Paper: Definition 204 "Factor of the first constructor and the space of joint contrasts" (Section 2.15). -/
/-- Interaction degree of a function: the largest `|I|` with `g_I ≠ 0`. -/
def IsDegree (μ : Ω → ℝ) (obs : Finset ι → Ω → Z) (g : Ω → ℝ) (d : ℕ) : Prop :=
  ∃ G, IsHES μ obs g G ∧ (∃ I : Finset ι, I.card = d ∧ ∃ ω, G I ω ≠ 0) ∧
    ∀ I : Finset ι, (∃ ω, G I ω ≠ 0) → I.card ≤ d

/-- The interaction degree is uniquely determined. -/
theorem degree_unique (μ : Ω → ℝ) (obs : Finset ι → Ω → Z) (hμ : ∀ ω, 0 < μ ω) {g : Ω → ℝ}
    {d d' : ℕ} (h : IsDegree μ obs g d) (h' : IsDegree μ obs g d') : d = d' := by
  obtain ⟨G, hG, ⟨I, hI, ω, hω⟩, hmax⟩ := h
  obtain ⟨G', hG', ⟨I', hI', ω', hω'⟩, hmax'⟩ := h'
  have e := hes_unique μ obs hμ hG hG'
  have h1 : d ≤ d' := by
    rw [← hI]
    exact hmax' I ⟨ω, by rw [← e I ω]; exact hω⟩
  have h2 : d' ≤ d := by
    rw [← hI']
    exact hmax I' ⟨ω', by rw [e I' ω']; exact hω'⟩
  omega

end HES

/-! ## Formation order and interaction degree are independent (item 4) -/

section Independence

/-- The sign `±1` of a Boolean value. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_not (b : Bool) : sg (!b) = - sg b := by
  cases b <;> simp [sg]

/-- Observation of the roles in the set `I`; the remaining roles are hidden. -/
def maskObs (I : Finset (Fin 3)) (ω : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i => if i ∈ I then ω i else false

/-- Sign flip of the role `k`. -/
def flipAt (k : Fin 3) (ω : Fin 3 → Bool) : Fin 3 → Bool := Function.update ω k (!ω k)

theorem maskObs_flipAt {I : Finset (Fin 3)} {k : Fin 3} (hk : k ∉ I) (ω : Fin 3 → Bool) :
    maskObs I (flipAt k ω) = maskObs I ω := by
  funext i
  unfold maskObs flipAt
  by_cases hi : i ∈ I
  · have hik : i ≠ k := fun h => hk (h ▸ hi)
    simp [hi, Function.update_apply, hik]
  · simp [hi]

theorem flipAt_flipAt (k : Fin 3) (ω : Fin 3 → Bool) : flipAt k (flipAt k ω) = ω := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [flipAt]
  · simp [flipAt, Function.update_apply, hi]

theorem flipAt_ne (k : Fin 3) (ω : Fin 3 → Bool) : flipAt k ω ≠ ω := by
  intro h
  have := congrFun h k
  cases hb : ω k <;> simp [flipAt, hb] at this

/-- Uniform measure on `{±1}³` (up to a normalization, which does not affect the conditional
means). -/
def unifW : (Fin 3 → Bool) → ℝ := fun _ => 1

/-- If flipping the sign of the role `k ∉ J` flips the sign of the function, its conditional mean given the roles in `J`
is zero. -/
theorem condE_flip_zero (f : (Fin 3 → Bool) → ℝ) (J : Finset (Fin 3)) (k : Fin 3) (hk : k ∉ J)
    (hf : ∀ ω, f (flipAt k ω) = - f ω) (ω : Fin 3 → Bool) :
    condE unifW f maskObs J ω = 0 := by
  unfold condE
  have hnum : ∑ ω' ∈ cellOf maskObs J ω, unifW ω' * f ω' = 0 := by
    refine Finset.sum_involution (fun ω' _ => flipAt k ω') ?_ ?_ ?_ ?_
    · intro ω' _
      simp only [unifW, hf]
      ring
    · intro ω' _ _
      exact flipAt_ne k ω'
    · intro ω' h
      simp only [cellOf, mem_filter, mem_univ, true_and] at h ⊢
      rw [maskObs_flipAt hk]
      exact h
    · intro ω' _
      exact flipAt_flipAt k ω'
  rw [hnum, zero_div]

/-- The function `uvw` of the signs of the three roles. -/
def f3 (ω : Fin 3 → Bool) : ℝ := sg (ω 0) * sg (ω 1) * sg (ω 2)

/-- The function `u` of the first role. -/
def f1 (ω : Fin 3 → Bool) : ℝ := sg (ω 0)

theorem f3_flipAt (k : Fin 3) (ω : Fin 3 → Bool) : f3 (flipAt k ω) = - f3 ω := by
  fin_cases k <;> simp [f3, flipAt, Function.update_apply, sg_not]

theorem f1_flipAt (ω : Fin 3 → Bool) : f1 (flipAt 0 ω) = - f1 ω := by
  simp [f1, flipAt, sg_not]

/-- Components of the decomposition of `uvw`: all the content lies in the component of all three roles. -/
def G3 (I : Finset (Fin 3)) : (Fin 3 → Bool) → ℝ := if I = univ then f3 else fun _ => 0

/-- Components of the decomposition of `u`: all the content lies in the component of the first role. -/
def G1 (I : Finset (Fin 3)) : (Fin 3 → Bool) → ℝ := if I = {0} then f1 else fun _ => 0

theorem hes_f3 : IsHES unifW maskObs f3 G3 := by
  refine ⟨fun ω => ?_, fun I ω ω' h => ?_, fun I J hIJ ω => ?_⟩
  · rw [Finset.sum_eq_single univ]
    · simp [G3]
    · intro I _ hI
      simp [G3, hI]
    · intro h
      exact absurd (mem_univ _) h
  · by_cases hI : I = univ
    · subst hI
      have : ω = ω' := by
        funext i
        have := congrFun h i
        simpa [maskObs] using this
      rw [this]
    · simp [G3, hI]
  · by_cases hI : I = univ
    · subst hI
      obtain ⟨k, hk⟩ : ∃ k, k ∉ J := by
        by_contra hcon
        push_neg at hcon
        exact hIJ (fun i _ => hcon i)
      have e : G3 univ = f3 := if_pos rfl
      rw [e]
      exact condE_flip_zero f3 J k hk (f3_flipAt k) ω
    · have e : G3 I = fun _ => 0 := if_neg hI
      rw [e]
      exact condE_zero unifW maskObs J ω

theorem hes_f1 : IsHES unifW maskObs f1 G1 := by
  refine ⟨fun ω => ?_, fun I ω ω' h => ?_, fun I J hIJ ω => ?_⟩
  · rw [Finset.sum_eq_single {0}]
    · simp [G1]
    · intro I _ hI
      simp [G1, hI]
    · intro h
      exact absurd (mem_univ _) h
  · by_cases hI : I = {0}
    · subst hI
      have h0 : ω 0 = ω' 0 := by
        have := congrFun h 0
        simpa [maskObs] using this
      have e : G1 {0} = f1 := if_pos rfl
      rw [e]
      simp only [f1, h0]
    · simp [G1, hI]
  · by_cases hI : I = {0}
    · subst hI
      have hk : (0 : Fin 3) ∉ J := fun h0 => hIJ (Finset.singleton_subset_iff.mpr h0)
      have e : G1 {0} = f1 := if_pos rfl
      rw [e]
      exact condE_flip_zero f1 J 0 hk f1_flipAt ω
    · have e : G1 I = fun _ => 0 := if_neg hI
      rw [e]
      exact condE_zero unifW maskObs J ω

/-- The function `uvw` has interaction degree 3. -/
theorem degree_f3 : IsDegree unifW maskObs f3 3 := by
  refine ⟨G3, hes_f3, ⟨univ, by simp, fun _ => true, ?_⟩, fun I _ => ?_⟩
  · simp [G3, f3, sg]
  · exact (Finset.card_le_univ I).trans (by simp)

/-- The function `u` has interaction degree 1. -/
theorem degree_f1 : IsDegree unifW maskObs f1 1 := by
  refine ⟨G1, hes_f1, ⟨{0}, by simp, fun _ => true, by simp [G1, f1, sg]⟩, fun I hI => ?_⟩
  obtain ⟨ω, hω⟩ := hI
  by_cases h : I = {0}
  · simp [h]
  · exact absurd (show G1 I ω = 0 by simp [G1, h]) hω

/-- A history of two binary constructors: vertices 0, 1, 2 are arguments, 3 is the result of the first
constructor, 4 is the result of the second. -/
def histTwo (a b : Fin 5) : Prop :=
  (a.val = 0 ∧ b.val = 3) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 4) ∨
    (a.val = 2 ∧ b.val = 4)

/-- A history of one ternary constructor: vertices 0, 1, 2 are arguments, 3 is the result. -/
def histOne (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ b.val = 3) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 3)

def rankTwo (v : Fin 5) : ℕ := if v.val = 3 then 1 else if v.val = 4 then 2 else 0

def rankOne (v : Fin 4) : ℕ := if v.val = 3 then 1 else 0

theorem rankTwo_spec : P01.RankSpec histTwo rankTwo := by
  unfold P01.RankSpec histTwo rankTwo
  decide

theorem rankOne_spec : P01.RankSpec histOne rankOne := by
  unfold P01.RankSpec histOne rankOne
  decide

/- Paper: Proposition 206 "Joint contrasts" (Section 2.15). -/
/-- Item 4: formation order and interaction degree are independent.
`(uv)w`, formed by two constructors, has order 2 and degree 3; `uvw`, formed by
one ternary constructor, has order 1 and degree 3; `S(u,v) = u` followed by
`F(S,c) = S` has order 2 and degree 1. The order is the rank of the root of the history, unique by
`rank_unique`; the degree is unique by `degree_unique`. -/
theorem order_degree_independent :
    ((fun ω : Fin 3 → Bool =>
        (fun m w : ℝ => m * w) ((fun u v : ℝ => u * v) (sg (ω 0)) (sg (ω 1))) (sg (ω 2))) = f3 ∧
      (∀ d, P01.RankSpec histTwo d → d 4 = 2) ∧ IsDegree unifW maskObs f3 3) ∧
    ((fun ω : Fin 3 → Bool => (fun u v w : ℝ => u * v * w) (sg (ω 0)) (sg (ω 1)) (sg (ω 2))) =
        f3 ∧
      (∀ d, P01.RankSpec histOne d → d 3 = 1) ∧ IsDegree unifW maskObs f3 3) ∧
    ((fun ω : Fin 3 → Bool =>
        (fun s _ : ℝ => s) ((fun u _ : ℝ => u) (sg (ω 0)) (sg (ω 1))) (sg (ω 2))) = f1 ∧
      (∀ d, P01.RankSpec histTwo d → d 4 = 2) ∧ IsDegree unifW maskObs f1 1) := by
  refine ⟨⟨rfl, fun d hd => ?_, degree_f3⟩, ⟨rfl, fun d hd => ?_, degree_f3⟩,
    ⟨rfl, fun d hd => ?_, degree_f1⟩⟩
  · rw [P01.rank_unique hd rankTwo_spec]
    decide
  · rw [P01.rank_unique hd rankOne_spec]
    decide
  · rw [P01.rank_unique hd rankTwo_spec]
    decide

end Independence

end

end LTIntRelease.LTInt.P01R
