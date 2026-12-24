/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Lemma 403: decomposition of the Fisher
form). They are not statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Definitions

namespace LTIntRelease.LTInt.Ch4
open Finset
open scoped Classical
noncomputable section

/-! ### The weighted inner product and conditional expectations -/

section Weights

variable {Y : Type*} [Fintype Y] {α : Type*}

/-- The weighted inner product `Σ_y q(y) a(y) b(y)`. -/
def ipw (q a b : Y → ℝ) : ℝ := ∑ y, q y * a y * b y

/-- The class of `y` for the observation `C`. -/
def cls (C : Y → α) (y : Y) : Finset Y := univ.filter (fun y' => C y' = C y)

theorem ipw_comm (q a b : Y → ℝ) : ipw q a b = ipw q b a := by
  unfold ipw
  exact sum_congr rfl fun y _ => by ring

theorem ipw_add_left (q a a' b : Y → ℝ) : ipw q (a + a') b = ipw q a b + ipw q a' b := by
  unfold ipw
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by simp only [Pi.add_apply]; ring

theorem ipw_add_right (q a b b' : Y → ℝ) : ipw q a (b + b') = ipw q a b + ipw q a b' := by
  rw [ipw_comm, ipw_add_left, ipw_comm q b, ipw_comm q b']

theorem ipw_sub_right (q a b b' : Y → ℝ) : ipw q a (b - b') = ipw q a b - ipw q a b' := by
  unfold ipw
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by simp only [Pi.sub_apply]; ring

theorem ipw_zero_left (q b : Y → ℝ) : ipw q 0 b = 0 := by
  simp [ipw]

theorem ipw_self_nonneg {q : Y → ℝ} (hq : ∀ y, 0 < q y) (a : Y → ℝ) : 0 ≤ ipw q a a :=
  sum_nonneg fun y _ => by rw [mul_assoc]; exact mul_nonneg (hq y).le (mul_self_nonneg _)

theorem ipw_self_eq_zero {q : Y → ℝ} (hq : ∀ y, 0 < q y) {a : Y → ℝ} (h : ipw q a a = 0) :
    ∀ y, a y = 0 := by
  have hnn : ∀ y ∈ univ, 0 ≤ q y * a y * a y := fun y _ => by
    rw [mul_assoc]; exact mul_nonneg (hq y).le (mul_self_nonneg _)
  intro y
  have := (sum_eq_zero_iff_of_nonneg hnn).1 h y (mem_univ y)
  rw [mul_assoc] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (hq y).ne'
  · exact mul_self_eq_zero.1 h1

theorem mem_cls {C : Y → α} {y y' : Y} : y' ∈ cls C y ↔ C y' = C y := by
  simp [cls]

theorem cls_eq {C : Y → α} {y y' : Y} (h : C y = C y') : cls C y = cls C y' := by
  ext x
  simp [cls, h]

theorem condExp_eq (q : Y → ℝ) (C : Y → α) (g : Y → ℝ) (y : Y) :
    condExp q C g y = (∑ y' ∈ cls C y, q y' * g y') / ∑ y' ∈ cls C y, q y' := rfl

theorem classSum_pos {q : Y → ℝ} (hq : ∀ y, 0 < q y) (C : Y → α) (y : Y) :
    0 < ∑ y' ∈ cls C y, q y' :=
  sum_pos (fun y' _ => hq y') ⟨y, by simp [cls]⟩

theorem condExp_meas (q : Y → ℝ) (C : Y → α) (g : Y → ℝ) {y y' : Y} (h : C y = C y') :
    condExp q C g y = condExp q C g y' := by
  rw [condExp_eq, condExp_eq, cls_eq h]

/-- Projecting onto an observation does not change the inner product with a function that is
constant on the classes of that observation. -/
theorem ipw_condExp {q : Y → ℝ} (hq : ∀ y, 0 < q y) (C : Y → α) (g u : Y → ℝ)
    (hu : ∀ y y', C y = C y' → u y = u y') : ipw q (condExp q C g) u = ipw q g u := by
  have step1 : ∀ y, q y * condExp q C g y * u y =
      ∑ y' ∈ cls C y, (q y * u y / ∑ x ∈ cls C y, q x) * (q y' * g y') := by
    intro y
    rw [← mul_sum, condExp_eq]
    ring
  unfold ipw
  calc ∑ y, q y * condExp q C g y * u y
      = ∑ y, ∑ y' ∈ cls C y, (q y * u y / ∑ x ∈ cls C y, q x) * (q y' * g y') :=
        sum_congr rfl fun y _ => step1 y
    _ = ∑ y', ∑ y ∈ cls C y', (q y * u y / ∑ x ∈ cls C y, q x) * (q y' * g y') := by
        refine sum_comm' fun y y' => ?_
        simp only [mem_cls, mem_univ, true_and, and_true]
        exact eq_comm
    _ = ∑ y', q y' * g y' * u y' := by
        refine sum_congr rfl fun y' _ => ?_
        have h1 : ∀ y ∈ cls C y', (q y * u y / ∑ x ∈ cls C y, q x) * (q y' * g y') =
            (q y * (u y' / ∑ x ∈ cls C y', q x)) * (q y' * g y') := by
          intro y hy
          have hyy : C y = C y' := mem_cls.1 hy
          rw [hu y y' hyy, cls_eq hyy]
          ring
        rw [sum_congr rfl h1, ← sum_mul, ← sum_mul]
        have hne := (classSum_pos hq C y').ne'
        field_simp <;> ring

theorem ipw_condExp' {q : Y → ℝ} (hq : ∀ y, 0 < q y) (C : Y → α) (g u : Y → ℝ)
    (hu : ∀ y y', C y = C y' → u y = u y') : ipw q u (condExp q C g) = ipw q u g := by
  rw [ipw_comm, ipw_condExp hq C g u hu, ipw_comm]

theorem ipw_pyth (q a A a' A' : Y → ℝ) (hc1 : ipw q a (A' - a') = 0)
    (hc2 : ipw q a' (A - a) = 0) :
    ipw q A A' = ipw q a a' + ipw q (A - a) (A' - a') := by
  have e1 : a + (A - a) = A := by abel
  have e2 : a' + (A' - a') = A' := by abel
  calc ipw q A A' = ipw q (a + (A - a)) (a' + (A' - a')) := by rw [e1, e2]
    _ = ipw q a a' + ipw q (A - a) (A' - a') := by
        rw [ipw_add_left, ipw_add_right, ipw_add_right, hc1, ipw_comm q (A - a) a', hc2]
        ring

theorem ipw_level {q : Y → ℝ} (hq : ∀ y, 0 < q y) {m : ℕ} (O : NestedObservations Y α m) {j : ℕ}
    (hj : j < m) (g h : Y → ℝ) :
    ipw q (condExp q (O.obs (j + 1)) g) (condExp q (O.obs (j + 1)) h) =
      ipw q (condExp q (O.obs j) g) (condExp q (O.obs j) h) +
      ipw q (condExp q (O.obs (j + 1)) g - condExp q (O.obs j) g)
        (condExp q (O.obs (j + 1)) h - condExp q (O.obs j) h) := by
  have cross : ∀ g h : Y → ℝ, ipw q (condExp q (O.obs j) g)
      (condExp q (O.obs (j + 1)) h - condExp q (O.obs j) h) = 0 := by
    intro g h
    rw [ipw_sub_right,
      ipw_condExp' hq (O.obs (j + 1)) h _
        (fun y y' hyy => condExp_meas q _ g (O.nested j hj y y' hyy)),
      ipw_condExp' hq (O.obs j) h _ (fun y y' hyy => condExp_meas q _ g hyy)]
    exact sub_self _
  exact ipw_pyth q _ _ _ _ (cross g h) (cross h g)

end Weights

/-! ### Scores, kernels and the telescoping identity -/

section Score

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [Fintype Y]
  {α : Type*} {m : ℕ}

theorem prob_diff (Q : PositiveLaw E Y) (z : E) (y : Y) :
    DifferentiableAt ℝ (fun z' => Q.prob z' y) z :=
  ((Q.contDiff y).differentiable le_rfl).differentiableAt

theorem prob_mul_score (Q : PositiveLaw E Y) (z v : E) (y : Y) :
    Q.prob z y * scoreFn Q z v y = fderiv ℝ (fun z' => Q.prob z' y) z v := by
  unfold scoreFn
  have h := (prob_diff Q z y).hasFDerivAt.log (Q.pos z y).ne'
  rw [h.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Q.pos z y).ne', one_mul]

theorem sum_prob_score (Q : PositiveLaw E Y) (z v : E) :
    ∑ y, Q.prob z y * scoreFn Q z v y = 0 := by
  have h1 : HasFDerivAt (fun z' => ∑ y, Q.prob z' y)
      (∑ y, fderiv ℝ (fun z' => Q.prob z' y) z) z :=
    HasFDerivAt.sum fun y _ => (prob_diff Q z y).hasFDerivAt
  have h2 : HasFDerivAt (fun z' => ∑ y, Q.prob z' y) (0 : E →L[ℝ] ℝ) z := by
    have : (fun z' => ∑ y, Q.prob z' y) = fun _ => 1 := funext Q.sum_eq_one
    rw [this]
    exact hasFDerivAt_const 1 z
  have h3 := congrArg (fun L => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.zero_apply] at h3
  simp_rw [prob_mul_score]
  exact h3

theorem condExp_zero_level (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (z v : E)
    (y : Y) : condExp (Q.prob z) (O.obs 0) (scoreFn Q z v) y = 0 := by
  have h : cls (O.obs 0) y = univ := by
    ext y'
    simp [cls, O.first_const y' y]
  rw [condExp_eq, h, sum_prob_score, zero_div]

theorem condExp_last (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (z : E) (g : Y → ℝ)
    (y : Y) : condExp (Q.prob z) (O.obs m) g y = g y := by
  have h : cls (O.obs m) y = {y} := by
    ext y'
    simp only [cls, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h => O.last_complete _ _ h
    · rintro rfl
      rfl
  rw [condExp_eq, h, sum_singleton, sum_singleton]
  exact mul_div_cancel_left₀ _ (Q.pos z y).ne'

theorem mem_obsKernel_iff (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (j : ℕ) (z v : E) :
    v ∈ obsKernel Q O j z ↔ ∀ y, condExp (Q.prob z) (O.obs j) (scoreFn Q z v) y = 0 := by
  unfold obsKernel
  rw [Submodule.mem_iInf]
  have hd : ∀ a, fderiv ℝ (fun z' => obsLaw (Q.prob z') (O.obs j) a) z v =
      ∑ y ∈ univ.filter (fun y => O.obs j y = a), Q.prob z y * scoreFn Q z v y := by
    intro a
    have h1 : HasFDerivAt (fun z' => obsLaw (Q.prob z') (O.obs j) a)
        (∑ y ∈ univ.filter (fun y => O.obs j y = a), fderiv ℝ (fun z' => Q.prob z' y) z) z :=
      HasFDerivAt.sum fun y _ => (prob_diff Q z y).hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.sum_apply]
    exact sum_congr rfl fun y _ => (prob_mul_score Q z v y).symm
  constructor
  · intro h y
    have h2 : fderiv ℝ (fun z' => obsLaw (Q.prob z') (O.obs j) (O.obs j y)) z v = 0 :=
      LinearMap.mem_ker.1 (h (O.obs j y))
    rw [hd] at h2
    rw [condExp_eq, show (∑ y' ∈ cls (O.obs j) y, Q.prob z y' * scoreFn Q z v y') = 0 from h2,
      zero_div]
  · intro h a
    rw [LinearMap.mem_ker]
    show fderiv ℝ (fun z' => obsLaw (Q.prob z') (O.obs j) a) z v = 0
    rw [hd]
    by_cases hex : ∃ y, O.obs j y = a
    · obtain ⟨y, rfl⟩ := hex
      have h3 := h y
      rw [condExp_eq] at h3
      exact (div_eq_zero_iff.1 h3).resolve_right (classSum_pos (Q.pos z) _ y).ne'
    · exact sum_eq_zero fun y hy => absurd ⟨y, (mem_filter.1 hy).2⟩ hex

theorem obsKernel_zero (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (z : E) :
    obsKernel Q O 0 z = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [mem_obsKernel_iff]
  exact condExp_zero_level Q O z v

/-- The telescoping identity of the decomposition of the Fisher form. -/
theorem tele (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (z v w : E) :
    ∀ j ≤ m, ∑ i ∈ Icc 1 j, levelFisher Q O i z v w =
      ipw (Q.prob z) (condExp (Q.prob z) (O.obs j) (scoreFn Q z v))
        (condExp (Q.prob z) (O.obs j) (scoreFn Q z w)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : ∀ u : E, condExp (Q.prob z) (O.obs 0) (scoreFn Q z u) = 0 :=
      fun u => funext (condExp_zero_level Q O z u)
    rw [h0 v, h0 w, ipw_zero_left]
    simp
  | succ j ih =>
    intro hj
    rw [sum_Icc_succ_top (by omega), ih (by omega),
      ipw_level (Q.pos z) O (by omega : j < m)]
    rfl

theorem fisherForm_eq_sum (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (z v w : E) :
    fisherForm Q z v w = ∑ j ∈ Icc 1 m, levelFisher Q O j z v w := by
  rw [tele Q O z v w m le_rfl]
  have h : ∀ u : E, condExp (Q.prob z) (O.obs m) (scoreFn Q z u) = scoreFn Q z u :=
    fun u => funext (condExp_last Q O z _)
  rw [h v, h w]
  unfold fisherForm ipw
  exact sum_congr rfl fun y _ => rfl

end Score

/-! ### Transport along a map of states -/

section Transport

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {Y : Type*} [Fintype Y] {α : Type*} {m : ℕ}

theorem scoreFn_comp (Q : PositiveLaw E Y) (Q' : PositiveLaw E' Y) (F : E → E')
    (h : ∀ z', Q.prob z' = Q'.prob (F z')) (z : E) (hF : DifferentiableAt ℝ F z) (v : E)
    (y : Y) : scoreFn Q z v y = scoreFn Q' (F z) (fderiv ℝ F z v) y := by
  unfold scoreFn
  have e : (fun z' => Real.log (Q.prob z' y)) = (fun u => Real.log (Q'.prob u y)) ∘ F := by
    funext z'
    simp only [Function.comp, h z']
  have hg : DifferentiableAt ℝ (fun u => Real.log (Q'.prob u y)) (F z) :=
    (prob_diff Q' (F z) y).log (Q'.pos _ y).ne'
  rw [e, fderiv_comp z hg hF]
  rfl

theorem levelFisher_comp (Q : PositiveLaw E Y) (Q' : PositiveLaw E' Y)
    (O : NestedObservations Y α m) (F : E → E') (h : ∀ z', Q.prob z' = Q'.prob (F z')) (z : E)
    (hF : DifferentiableAt ℝ F z) (j : ℕ) (v w : E) :
    levelFisher Q O j z v w = levelFisher Q' O j (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) := by
  have hs : ∀ u : E, scoreFn Q z u = scoreFn Q' (F z) (fderiv ℝ F z u) :=
    fun u => funext (scoreFn_comp Q Q' F h z hF u)
  unfold levelFisher levelScore
  rw [h z, hs v, hs w]

theorem obsKernel_comap (Q : PositiveLaw E Y) (Q' : PositiveLaw E' Y)
    (O : NestedObservations Y α m) (F : E → E') (h : ∀ z', Q.prob z' = Q'.prob (F z')) (z : E)
    (hF : DifferentiableAt ℝ F z) (j : ℕ) :
    obsKernel Q O j z = (obsKernel Q' O j (F z)).comap (fderiv ℝ F z : E →ₗ[ℝ] E') := by
  ext v
  show v ∈ obsKernel Q O j z ↔ fderiv ℝ F z v ∈ obsKernel Q' O j (F z)
  have e : condExp (Q.prob z) (O.obs j) (scoreFn Q z v) =
      condExp (Q'.prob (F z)) (O.obs j) (scoreFn Q' (F z) (fderiv ℝ F z v)) := by
    rw [h z, funext (scoreFn_comp Q Q' F h z hF v)]
  rw [mem_obsKernel_iff, mem_obsKernel_iff, e]

end Transport

/-! ### The induced map of the quotients -/

section Quotient

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']

theorem inducedQuotMap_mk (T : E →ₗ[ℝ] E') (p q : Submodule ℝ E) (p' q' : Submodule ℝ E')
    (hp : ∀ v ∈ p, T v ∈ p') (hq : ∀ v ∈ q, T v ∈ q') (v : E) (hv : v ∈ p) (hv' : T v ∈ p') :
    inducedQuotMap T p q p' q' (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨T v, hv'⟩ := by
  unfold inducedQuotMap
  rw [dif_pos ⟨hp, hq⟩]
  rfl

theorem inducedQuotMap_injective (T : E →ₗ[ℝ] E') (p q : Submodule ℝ E) (p' q' : Submodule ℝ E')
    (hp : ∀ v ∈ p, T v ∈ p') (hq : ∀ v ∈ q, T v ∈ q') (hinj : ∀ v ∈ p, T v ∈ q' → v ∈ q) :
    Function.Injective (inducedQuotMap T p q p' q') := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨v, hv⟩ := x
    rw [inducedQuotMap_mk T p q p' q' hp hq v hv (hp v hv)] at hx
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (hinj v hv h1)

theorem inducedQuotMap_comp (T₁ : E →ₗ[ℝ] E') (T₂ : E' →ₗ[ℝ] E'') (p q : Submodule ℝ E)
    (p' q' : Submodule ℝ E') (p'' q'' : Submodule ℝ E'') (h1p : ∀ v ∈ p, T₁ v ∈ p')
    (h1q : ∀ v ∈ q, T₁ v ∈ q') (h2p : ∀ v ∈ p', T₂ v ∈ p'') (h2q : ∀ v ∈ q', T₂ v ∈ q'') :
    inducedQuotMap (T₂ ∘ₗ T₁) p q p'' q'' =
      (inducedQuotMap T₂ p' q' p'' q'') ∘ₗ (inducedQuotMap T₁ p q p' q') := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨v, hv⟩ := x
    simp only [LinearMap.comp_apply]
    rw [inducedQuotMap_mk T₁ p q p' q' h1p h1q v hv (h1p v hv),
      inducedQuotMap_mk T₂ p' q' p'' q'' h2p h2q (T₁ v) (h1p v hv) (h2p _ (h1p v hv)),
      inducedQuotMap_mk (T₂ ∘ₗ T₁) p q p'' q''
        (fun v hv => h2p _ (h1p v hv)) (fun v hv => h2q _ (h1q v hv)) v hv
        (h2p _ (h1p v hv))]
    rfl

theorem inducedQuotMap_zero (p q : Submodule ℝ E) (p' q' : Submodule ℝ E') :
    inducedQuotMap (0 : E →ₗ[ℝ] E') p q p' q' = 0 := by
  by_cases h : (∀ v ∈ p, (0 : E →ₗ[ℝ] E') v ∈ p') ∧ (∀ v ∈ q, (0 : E →ₗ[ℝ] E') v ∈ q')
  · refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨v, hv⟩ := x
      rw [inducedQuotMap_mk 0 p q p' q' h.1 h.2 v hv (h.1 v hv)]
      simp only [LinearMap.zero_apply]
      rfl
  · unfold inducedQuotMap
    rw [dif_neg h]

end Quotient

/-! ### Non-surjectivity of the induced map -/

section Counterexample

/-- The law with `Q(true) = (2 + sin z) / 4`. -/
def sineLaw : PositiveLaw ℝ Bool where
  prob z y := cond y ((2 + Real.sin z) / 4) ((2 - Real.sin z) / 4)
  pos z y := by
    cases y <;> simp only [cond_true, cond_false] <;>
      linarith [Real.neg_one_le_sin z, Real.sin_le_one z]
  sum_eq_one z := by
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false]
    ring
  contDiff y := by
    cases y
    · exact (contDiff_const.sub Real.contDiff_sin).div_const 4
    · exact (contDiff_const.add Real.contDiff_sin).div_const 4

/-- The uniform law, constant in the state. -/
def uniformLaw : PositiveLaw ℝ Bool where
  prob _ _ := 1 / 2
  pos _ _ := by norm_num
  sum_eq_one _ := by
    rw [Fintype.sum_bool]
    norm_num
  contDiff _ := contDiff_const

/-- The observations `C_0` constant and `C_1` the identity. -/
def twoLevels : NestedObservations Bool Bool 1 where
  obs j y := if j = 0 then false else y
  first_const y y' := by simp
  nested j hj y y' _ := by
    have : j = 0 := by omega
    subst this
    simp
  last_complete y y' h := by simpa using h

theorem fisher_counterexample :
    ∃ (Q₁ Q₂ : PositiveLaw ℝ Bool) (O₁ : NestedObservations Bool Bool 1) (F : ℝ → ℝ) (z₁ : ℝ),
      (∀ z', Q₁.prob z' = Q₂.prob (F z')) ∧ DifferentiableAt ℝ F z₁ ∧
      ¬ Function.Surjective (inducedQuotMap (fderiv ℝ F z₁ : ℝ →ₗ[ℝ] ℝ) (obsKernel Q₁ O₁ 0 z₁)
        (obsKernel Q₁ O₁ 1 z₁) (obsKernel Q₂ O₁ 0 (F z₁)) (obsKernel Q₂ O₁ 1 (F z₁))) := by
  refine ⟨uniformLaw, sineLaw, twoLevels, fun _ => 0, 0, ?_, differentiableAt_const _, ?_⟩
  · intro z'
    funext y
    cases y <;> simp [uniformLaw, sineLaw] <;> norm_num
  · have h1 : (1 : ℝ) ∈ obsKernel sineLaw twoLevels 0 0 := by
      rw [obsKernel_zero]
      trivial
    have hnot : (1 : ℝ) ∉ obsKernel sineLaw twoLevels 1 0 := by
      intro h
      rw [mem_obsKernel_iff] at h
      have h2 := h true
      rw [condExp_last sineLaw twoLevels 0 _ true] at h2
      have h3 := prob_mul_score sineLaw 0 1 true
      rw [h2, mul_zero] at h3
      have hd : HasDerivAt (fun z' : ℝ => (2 + Real.sin z') / 4) (1 / 4) 0 := by
        simpa using ((Real.hasDerivAt_sin 0).const_add 2).div_const 4
      have h4 : fderiv ℝ (fun z' => sineLaw.prob z' true) 0 1 = 1 / 4 := by
        have : (fun z' => sineLaw.prob z' true) = fun z' : ℝ => (2 + Real.sin z') / 4 := rfl
        rw [this, fderiv_deriv, hd.deriv]
      rw [h4] at h3
      norm_num at h3
    have hF0 : (fderiv ℝ (fun _ : ℝ => (0 : ℝ)) 0 : ℝ →ₗ[ℝ] ℝ) = 0 := by
      rw [fderiv_const_apply]
      rfl
    intro hs
    obtain ⟨u, hu⟩ := hs (Submodule.Quotient.mk ⟨(1 : ℝ), h1⟩)
    rw [hF0, inducedQuotMap_zero, LinearMap.zero_apply] at hu
    have h2 := (Submodule.Quotient.mk_eq_zero _).1 hu.symm
    exact hnot h2

end Counterexample

end
end LTIntRelease.LTInt.Ch4
