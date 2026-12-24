/- Definition 529 and helper lemmas of Theorem 530: stationarity of the logarithmic risk and accuracy at the
levels of a hierarchy of observations as orthogonality to two subspaces of `L²(μ q)`. -/
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

section Tangent
variable {X Y B : Type*} [Fintype X] [Fintype Y]

/-- A positive law `p(y | x)` at every input. -/
def IsPositiveLaw (p : X → Y → ℝ) : Prop := (∀ x y, 0 < p x y) ∧ ∀ x, ∑ y, p x y = 1

/-- The measure `μ q` on the pairs of an input and an outcome. -/
def jointWeight (μ : FinWeight X) (q : X → Y → ℝ) (hq : IsPositiveLaw q) : FinWeight (X × Y) where
  mass p := μ.mass p.1 * q p.1 p.2
  pos p := mul_pos (μ.pos _) (hq.1 _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hq.2, mul_one, μ.sum_one]

open Classical in
/-- `p(C = C(y) | x)`: the mass of the class of the outcome `y` under the observation `C`. -/
def obsMass (C : Y → B) (p : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ y', if C y' = C y then p x y' else 0

/-- Definition 529: the accuracy `𝒫_j` of the conditional prediction of `C_j` given `X, C_{j-1}`. -/
def AccurateAt (C : ℕ → Y → B) (p q : X → Y → ℝ) (j : ℕ) : Prop :=
  ∀ x y, obsMass (C j) q x y / obsMass (C (j - 1)) q x y =
    obsMass (C j) p x y / obsMass (C (j - 1)) p x y

variable (μ : FinWeight X) (q : X → Y → ℝ) (hq : IsPositiveLaw q)

open Classical in
/-- Theorem 530: `Π_j f = E_q[f | X, C_j]`. -/
def obsMean (C : Y → B) : WL2 (jointWeight μ q hq) ℝ →ₗ[ℝ] WL2 (jointWeight μ q hq) ℝ where
  toFun f := WL2.mk _ fun p =>
    (∑ y', if C y' = C p.2 then q p.1 y' * f (p.1, y') else 0) / obsMass C q p.1 p.2
  map_add' f g := by
    funext p
    simp only [WL2.mk_apply, WL2.add_apply]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    split_ifs <;> ring
  map_smul' a f := by
    funext p
    simp only [WL2.mk_apply, WL2.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    split_ifs <;> ring

/-- Theorem 530: `𝒰`, the functions with zero conditional mean at every input. -/
def zeroCondMean : Submodule ℝ (WL2 (jointWeight μ q hq) ℝ) where
  carrier := {f | ∀ x, ∑ y, q x y * f (x, y) = 0}
  add_mem' := by
    intro f g hf hg x
    simp only [WL2.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hf x, hg x, add_zero]
  zero_mem' := fun x => by simp
  smul_mem' := by
    intro a f hf x
    simp only [WL2.smul_apply, smul_eq_mul, mul_left_comm _ a]
    rw [← Finset.mul_sum, hf x, mul_zero]

/-- Theorem 530: `W_J`, the sum of the contributions `im(Π_j - Π_{j-1})` of the levels `j ∈ J`. -/
def levelSpace (C : ℕ → Y → B) (J : Set ℕ) : Submodule ℝ (WL2 (jointWeight μ q hq) ℝ) :=
  ⨆ j ∈ J, LinearMap.range (obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1)))

variable {μ q hq}

theorem obsMass_pos (C : Y → B) {p : X → Y → ℝ} (hp : IsPositiveLaw p) (x : X) (y : Y) :
    0 < obsMass C p x y := by
  classical
  unfold obsMass
  refine Finset.sum_pos' (fun y' _ => ?_) ⟨y, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hp.1 x y').le
    · exact le_rfl
  · rw [if_pos rfl]
    exact hp.1 x y

theorem obsMass_congr (C : Y → B) (p : X → Y → ℝ) (x : X) {y y' : Y} (h : C y = C y') :
    obsMass C p x y = obsMass C p x y' := by
  unfold obsMass
  rw [h]

theorem obsMean_symm (C : Y → B) (f g : WL2 (jointWeight μ q hq) ℝ) :
    ⟪obsMean μ q hq C f, g⟫_ℝ = ⟪f, obsMean μ q hq C g⟫_ℝ := by
  classical
  have key : ∀ f g : WL2 (jointWeight μ q hq) ℝ, ⟪obsMean μ q hq C f, g⟫_ℝ =
      ∑ x, ∑ y, ∑ y', if C y' = C y then
        μ.mass x * (q x y * q x y' * f (x, y') * g (x, y) / obsMass C q x y) else 0 := by
    intro f g
    rw [WL2.inner_real, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    show μ.mass x * q x y * ((∑ y', if C y' = C y then q x y' * f (x, y') else 0) /
      obsMass C q x y * g (x, y)) = _
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    split_ifs
    · ring
    · ring
  rw [key f g, real_inner_comm, key g f]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  by_cases h : C y = C y'
  · rw [if_pos h, if_pos h.symm, obsMass_congr C q x h]
    ring
  · rw [if_neg h, if_neg fun h' => h h'.symm]

theorem obsMean_mean (C : Y → B) (f : WL2 (jointWeight μ q hq) ℝ) (x : X) :
    ∑ y, q x y * obsMean μ q hq C f (x, y) = ∑ y, q x y * f (x, y) := by
  classical
  have h1 : ∀ y, q x y * obsMean μ q hq C f (x, y) =
      ∑ y', if C y' = C y then q x y * (q x y' * f (x, y')) / obsMass C q x y' else 0 := by
    intro y
    show q x y * ((∑ y', if C y' = C y then q x y' * f (x, y') else 0) / obsMass C q x y) = _
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    split_ifs with h
    · rw [obsMass_congr C q x h]
      ring
    · ring
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have hpos := obsMass_pos C hq x y'
  have h2 : ∀ y, (if C y' = C y then q x y * (q x y' * f (x, y')) / obsMass C q x y' else 0) =
      (if C y = C y' then q x y else 0) * (q x y' * f (x, y') / obsMass C q x y') := by
    intro y
    by_cases h : C y = C y'
    · rw [if_pos h, if_pos h.symm]
      ring
    · rw [if_neg h, if_neg fun h' => h h'.symm, zero_mul]
  rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.sum_mul]
  show obsMass C q x y' * _ = _
  field_simp

theorem levelSpace_le (C : ℕ → Y → B) (J : Set ℕ) :
    levelSpace μ q hq C J ≤ zeroCondMean μ q hq := by
  refine iSup₂_le fun j _ => ?_
  rintro _ ⟨f, rfl⟩ x
  simp only [LinearMap.sub_apply, WL2.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [obsMean_mean, obsMean_mean, sub_self]

/-- The relative deviation `r = p / q - 1` of the true law. -/
def relDev (p : X → Y → ℝ) : WL2 (jointWeight μ q hq) ℝ := WL2.mk _ fun z => p z.1 z.2 / q z.1 z.2 - 1

theorem obsMean_relDev (C : Y → B) (p : X → Y → ℝ) (x : X) (y : Y) :
    obsMean μ q hq C (relDev p) (x, y) = obsMass C p x y / obsMass C q x y - 1 := by
  classical
  have hpos := obsMass_pos C hq x y
  show (∑ y', if C y' = C y then q x y' * (p x y' / q x y' - 1) else 0) / obsMass C q x y = _
  have h1 : ∀ y', (if C y' = C y then q x y' * (p x y' / q x y' - 1) else 0) =
      (if C y' = C y then p x y' else 0) - if C y' = C y then q x y' else 0 := by
    intro y'
    have := (hq.1 x y').ne'
    split_ifs
    · field_simp
    · ring
  rw [Finset.sum_congr rfl fun y' _ => h1 y', Finset.sum_sub_distrib]
  show (obsMass C p x y - obsMass C q x y) / obsMass C q x y = _
  rw [sub_div, div_self hpos.ne']

theorem accurate_iff {C : ℕ → Y → B} {p : X → Y → ℝ} (hp : IsPositiveLaw p) (j : ℕ) :
    AccurateAt C p q j ↔
      (obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1))) (relDev p) = 0 := by
  have h1 : ∀ x y, (obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1))) (relDev p) (x, y) =
      obsMass (C j) p x y / obsMass (C j) q x y -
        obsMass (C (j - 1)) p x y / obsMass (C (j - 1)) q x y := by
    intro x y
    show obsMean μ q hq (C j) (relDev p) (x, y) - obsMean μ q hq (C (j - 1)) (relDev p) (x, y) = _
    rw [obsMean_relDev, obsMean_relDev]
    ring
  have h2 : ∀ x y, (obsMass (C j) q x y / obsMass (C (j - 1)) q x y =
      obsMass (C j) p x y / obsMass (C (j - 1)) p x y) ↔
      obsMass (C j) p x y / obsMass (C j) q x y -
        obsMass (C (j - 1)) p x y / obsMass (C (j - 1)) q x y = 0 := by
    intro x y
    have a := (obsMass_pos (C j) hp x y).ne'
    have b := (obsMass_pos (C j) hq x y).ne'
    have c := (obsMass_pos (C (j - 1)) hp x y).ne'
    have d := (obsMass_pos (C (j - 1)) hq x y).ne'
    rw [sub_eq_zero, div_eq_div_iff d c, div_eq_div_iff b d]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine WL2.ext fun z => ?_
    rw [show z = (z.1, z.2) from rfl, h1]
    exact (h2 _ _).1 (h _ _)
  · intro h x y
    rw [h2, ← h1, h]
    rfl

theorem accurate_all_iff {C : ℕ → Y → B} {p : X → Y → ℝ} (hp : IsPositiveLaw p) (J : Set ℕ) :
    (∀ j ∈ J, AccurateAt C p q j) ↔ relDev p ∈ (levelSpace μ q hq C J)ᗮ := by
  have hT : ∀ j f g, ⟪(obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1))) f, g⟫_ℝ =
      ⟪f, (obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1))) g⟫_ℝ := by
    intro j f g
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, obsMean_symm,
      obsMean_symm]
  constructor
  · intro h
    have h1 : levelSpace μ q hq C J ≤ (Submodule.span ℝ {relDev p})ᗮ := by
      refine iSup₂_le fun j hj => ?_
      rintro _ ⟨f, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hT, (accurate_iff hp j).1 (h j hj),
        inner_zero_right]
    rw [Submodule.mem_orthogonal]
    intro w hw
    have h2 := h1 hw
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left] at h2
  · intro h j hj
    rw [accurate_iff (μ := μ) (hq := hq) hp j]
    have h1 : ∀ f, ⟪(obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1))) f, relDev p⟫_ℝ = 0 :=
      fun f => (Submodule.mem_orthogonal _ _).1 h _
        ((le_iSup₂ (f := fun j (_ : j ∈ J) =>
          LinearMap.range (obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1)))) j hj) ⟨f, rfl⟩)
    have h2 := h1 ((obsMean μ q hq (C j) - obsMean μ q hq (C (j - 1))) (relDev p))
    rw [hT] at h2
    exact inner_self_eq_zero.1 h2

/-- The comparison of two subspaces of `𝒰` on the relative deviations of all positive laws. -/
theorem cover_iff (S W : Submodule ℝ (WL2 (jointWeight μ q hq) ℝ)) (hS : S ≤ zeroCondMean μ q hq)
    (hW : W ≤ zeroCondMean μ q hq) :
    (∀ p : X → Y → ℝ, IsPositiveLaw p → relDev p ∈ Sᗮ → relDev p ∈ Wᗮ) ↔ W ≤ S := by
  constructor
  · intro h w hw
    obtain ⟨s, hs, u, hu, he⟩ := S.exists_add_mem_mem_orthogonal w
    have huU : u ∈ zeroCondMean μ q hq := by
      have : u = w - s := by rw [he]; abel
      rw [this]
      exact Submodule.sub_mem _ (hW hw) (hS hs)
    obtain ⟨b, hb⟩ := (Set.finite_range fun z : X × Y => -u z).bddAbove
    obtain ⟨M, hM, hub⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x y, -M < u (x, y) := by
      refine ⟨max b 0 + 1, by linarith [le_max_right b 0], fun x y => ?_⟩
      have h1 : -u (x, y) ≤ b := hb ⟨(x, y), rfl⟩
      linarith [le_max_left b 0]
    have hp : IsPositiveLaw fun x y => q x y * (1 + M⁻¹ * u (x, y)) := by
      refine ⟨fun x y => mul_pos (hq.1 x y) ?_, fun x => ?_⟩
      · have h1 : 1 + M⁻¹ * u (x, y) = (M + u (x, y)) * M⁻¹ := by
          rw [add_mul, mul_inv_cancel₀ hM.ne', mul_comm]
        rw [h1]
        exact mul_pos (by linarith [hub x y]) (inv_pos.2 hM)
      · simp only [mul_add, mul_one, mul_left_comm (q x _) M⁻¹]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, huU x, hq.2, mul_zero, add_zero]
    have hr : relDev (μ := μ) (hq := hq) (fun x y => q x y * (1 + M⁻¹ * u (x, y))) = M⁻¹ • u := by
      refine WL2.ext fun z => ?_
      show q z.1 z.2 * (1 + M⁻¹ * u (z.1, z.2)) / q z.1 z.2 - 1 = M⁻¹ * u z
      rw [mul_div_cancel_left₀ _ (hq.1 _ _).ne']
      ring
    have h2 := h _ hp (by rw [hr]; exact Submodule.smul_mem _ _ hu)
    rw [hr, Submodule.smul_mem_iff _ (inv_ne_zero hM.ne')] at h2
    have h3 : ⟪u, u⟫_ℝ = 0 := by
      have h4 : ⟪w, u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 h2 w hw
      have h5 : ⟪s, u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hu s hs
      rw [he, inner_add_left, h5, zero_add] at h4
      exact h4
    rw [he, inner_self_eq_zero.1 h3, add_zero]
    exact hs
  · intro h p _ hr
    exact Submodule.orthogonal_le h hr

/-! ### The logarithmic risk along the admissible variations -/

section Score
variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (μ : FinWeight X)

/-- The logarithmic risk `E[-log q_θ(Y | X)]` of a family of predictions under the true law `p`. -/
def logRisk (p : X → Y → ℝ) (q : Θ → X → Y → ℝ) (θ : Θ) : ℝ :=
  ∑ x, μ.mass x * ∑ y, p x y * -Real.log (q θ x y)

/-- The risk is stationary along the two-sided variations `v ∈ V` of the parameters. -/
def IsStationaryAlong (p : X → Y → ℝ) (q : Θ → X → Y → ℝ) (V : Set Θ) (θ : Θ) : Prop :=
  ∀ v ∈ V, lineDeriv ℝ (logRisk μ p q) θ v = 0

/-- The direction `D_v log q` of the prediction. -/
def scoreDir (q : Θ → X → Y → ℝ) (hq : ∀ θ, IsPositiveLaw (q θ)) (θ v : Θ) :
    WL2 (jointWeight μ (q θ) (hq θ)) ℝ :=
  WL2.mk _ fun z => lineDeriv ℝ (fun θ' => Real.log (q θ' z.1 z.2)) θ v

/-- Theorem 530: `𝒮 = span {D_v log q}`, the tangent directions of the prediction. -/
def scoreSpace (q : Θ → X → Y → ℝ) (hq : ∀ θ, IsPositiveLaw (q θ)) (V : Set Θ) (θ : Θ) :
    Submodule ℝ (WL2 (jointWeight μ (q θ) (hq θ)) ℝ) :=
  Submodule.span ℝ (scoreDir μ q hq θ '' V)

variable {μ} {q : Θ → X → Y → ℝ} {hq : ∀ θ, IsPositiveLaw (q θ)} {V : Set Θ} {θ : Θ}

theorem scoreDir_apply (hq : ∀ θ, IsPositiveLaw (q θ)) {v : Θ}
    (hv : ∀ x y, LineDifferentiableAt ℝ (fun θ' => q θ' x y) θ v) (x : X) (y : Y) :
    HasLineDerivAt ℝ (fun θ' => Real.log (q θ' x y))
      (lineDeriv ℝ (fun θ' => q θ' x y) θ v / q θ x y) θ v := by
  have h : HasDerivAt (fun t : ℝ => q (θ + t • v) x y) (lineDeriv ℝ (fun θ' => q θ' x y) θ v) 0 :=
    (hv x y).hasLineDerivAt
  have h0 : q (θ + (0 : ℝ) • v) x y = q θ x y := by rw [zero_smul, add_zero]
  have h1 := h.log (by rw [h0]; exact ((hq θ).1 x y).ne')
  rw [h0] at h1
  exact h1

theorem sum_lineDeriv (hq : ∀ θ, IsPositiveLaw (q θ)) {v : Θ}
    (hv : ∀ x y, LineDifferentiableAt ℝ (fun θ' => q θ' x y) θ v) (x : X) :
    ∑ y, lineDeriv ℝ (fun θ' => q θ' x y) θ v = 0 := by
  have h : HasDerivAt (fun t : ℝ => ∑ y, q (θ + t • v) x y)
      (∑ y, lineDeriv ℝ (fun θ' => q θ' x y) θ v) 0 :=
    HasDerivAt.sum fun y _ => (hv x y).hasLineDerivAt
  have e : (fun t : ℝ => ∑ y, q (θ + t • v) x y) = fun _ => 1 := funext fun t => (hq _).2 x
  rw [e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem scoreSpace_le (hV : ∀ v ∈ V, ∀ x y, LineDifferentiableAt ℝ (fun θ' => q θ' x y) θ v) :
    scoreSpace μ q hq V θ ≤ zeroCondMean μ (q θ) (hq θ) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩ x
  show ∑ y, q θ x y * lineDeriv ℝ (fun θ' => Real.log (q θ' x y)) θ v = 0
  rw [← sum_lineDeriv hq (hV v hv) x]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(scoreDir_apply hq (hV v hv) x y).lineDeriv]
  exact mul_div_cancel₀ _ ((hq θ).1 x y).ne'

theorem stationary_iff {p : X → Y → ℝ}
    (hV : ∀ v ∈ V, ∀ x y, LineDifferentiableAt ℝ (fun θ' => q θ' x y) θ v) :
    IsStationaryAlong μ p q V θ ↔
      relDev (μ := μ) (q := q θ) (hq := hq θ) p ∈ (scoreSpace μ q hq V θ)ᗮ := by
  have h1 : ∀ v ∈ V, lineDeriv ℝ (logRisk μ p q) θ v =
      -⟪scoreDir μ q hq θ v, relDev (μ := μ) (q := q θ) (hq := hq θ) p⟫_ℝ := by
    intro v hv
    have h2 : HasDerivAt (fun t : ℝ => logRisk μ p q (θ + t • v))
        (∑ x, μ.mass x * ∑ y, p x y * -(lineDeriv ℝ (fun θ' => q θ' x y) θ v / q θ x y)) 0 :=
      HasDerivAt.sum fun x _ => (HasDerivAt.sum fun y _ =>
        ((scoreDir_apply hq (hV v hv) x y).neg.const_mul (p x y))).const_mul (μ.mass x)
    have h3 : lineDeriv ℝ (logRisk μ p q) θ v = _ := h2.deriv
    rw [h3, WL2.inner_real, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h4 : ∀ y, (jointWeight μ (q θ) (hq θ)).mass (x, y) * (scoreDir μ q hq θ v (x, y) *
        relDev (μ := μ) (q := q θ) (hq := hq θ) p (x, y)) =
        μ.mass x * (p x y * (lineDeriv ℝ (fun θ' => q θ' x y) θ v / q θ x y)) -
          μ.mass x * lineDeriv ℝ (fun θ' => q θ' x y) θ v := by
      intro y
      show μ.mass x * q θ x y * (lineDeriv ℝ (fun θ' => Real.log (q θ' x y)) θ v *
        (p x y / q θ x y - 1)) = _
      rw [(scoreDir_apply hq (hV v hv) x y).lineDeriv]
      have := ((hq θ).1 x y).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun y _ => h4 y, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_lineDeriv hq (hV v hv) x, mul_zero, sub_zero, ← mul_neg,
      ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have h5 : IsStationaryAlong μ p q V θ ↔ scoreSpace μ q hq V θ ≤
      (Submodule.span ℝ {relDev (μ := μ) (q := q θ) (hq := hq θ) p})ᗮ := by
    unfold scoreSpace
    rw [Submodule.span_le]
    constructor
    · rintro h _ ⟨v, hv, rfl⟩
      have h6 := h v hv
      rw [h1 v hv, neg_eq_zero] at h6
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 h6
    · intro h v hv
      rw [h1 v hv, neg_eq_zero]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h ⟨v, hv, rfl⟩)
  rw [h5, Submodule.mem_orthogonal]
  constructor
  · intro h w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h hw)
  · intro h w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h w hw)

end Score

end Tangent

end
end LTIntRelease.LTInt.Ch5
