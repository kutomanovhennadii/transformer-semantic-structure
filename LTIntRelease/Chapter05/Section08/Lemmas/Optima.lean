/- Helper lemmas of Theorems 538 and 539: the excess risk of the transformer on a finite set of prefixes as a
nondegenerate loss of the centered logits, and the surjectivity of their differential at the exact solutions. -/
import LTIntRelease.Chapter05.Section06.Lemmas
import LTIntRelease.Chapter05.Section08.Lemmas.LocalOptima
import LTIntRelease.Chapter05.Section08.Lemmas.Realization
import LTIntRelease.Chapter05.Section08.Lemmas.Smoothness

namespace LTIntRelease.LTInt.Ch5
open Finset P04
open scoped InnerProductSpace Topology
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### The loss of the logits counted from one response -/

section Reduced
variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq O]

/-- The logits counted from the logit of the response `o₀`: the coordinates of the centered logits. -/
abbrev RedSpace (I : Type) {O : Type} (o₀ : O) := EuclideanSpace ℝ (I × {o : O // o ≠ o₀})

variable (o₀ : O)

/-- The row of logits with the coordinates `y` and the zero logit of `o₀`. -/
def fillRow (y : RedSpace I o₀) (i : I) (o : O) : ℝ := if h : o = o₀ then 0 else y (i, ⟨o, h⟩)

/-- The loss as a function of the deviation of the logits from the logarithms of the target law. -/
def redLoss (ω : I → ℝ) (q : I → O → ℝ) (y : RedSpace I o₀) : ℝ :=
  ∑ i, ω i * finiteKL (q i) (softmax fun o => Real.log (q i o) + fillRow o₀ y i o)

/-- The deviation of a table of logits from the logarithms of the target law. -/
def redCoord (q T : I → O → ℝ) : RedSpace I o₀ :=
  (WithLp.equiv 2 (I × {o : O // o ≠ o₀} → ℝ)).symm fun z =>
    T z.1 z.2.1 - T z.1 o₀ - (Real.log (q z.1 z.2.1) - Real.log (q z.1 o₀))

omit [Fintype I] [Fintype O] [DecidableEq O] in
theorem redCoord_apply (q T : I → O → ℝ) (z : I × {o : O // o ≠ o₀}) : redCoord o₀ q T z =
    T z.1 z.2.1 - T z.1 o₀ - (Real.log (q z.1 z.2.1) - Real.log (q z.1 o₀)) := rfl

omit [DecidableEq O] in
theorem softmax_shift (l : O → ℝ) (c : ℝ) : softmax (fun o => l o + c) = softmax l := by
  funext o
  unfold softmax
  simp only [Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos c).ne']

omit [DecidableEq O] in
theorem softmax_log {p : O → ℝ} (hp : ∀ o, 0 < p o) (h1 : ∑ o, p o = 1) :
    softmax (fun o => Real.log (p o)) = p := by
  funext o
  unfold softmax
  simp only [Real.exp_log (hp _)]
  rw [h1, div_one]

omit [Fintype I] in
theorem softmax_redCoord (q T : I → O → ℝ) (i : I) :
    softmax (fun o => Real.log (q i o) + fillRow o₀ (redCoord o₀ q T) i o) = softmax (T i) := by
  rw [← softmax_shift (T i) (Real.log (q i o₀) - T i o₀)]
  refine congrArg softmax (funext fun o => ?_)
  show Real.log (q i o) + fillRow o₀ (redCoord o₀ q T) i o = T i o + (Real.log (q i o₀) - T i o₀)
  by_cases h : o = o₀
  · have e : fillRow o₀ (redCoord o₀ q T) i o = 0 := dif_pos h
    rw [e, h]
    ring
  · have e : fillRow o₀ (redCoord o₀ q T) i o = redCoord o₀ q T (i, ⟨o, h⟩) := dif_neg h
    rw [e, redCoord_apply]
    ring

theorem redLoss_redCoord (ω : I → ℝ) (q T : I → O → ℝ) :
    redLoss o₀ ω q (redCoord o₀ q T) = ∑ i, ω i * finiteKL (q i) (softmax (T i)) :=
  Finset.sum_congr rfl fun i _ => by rw [softmax_redCoord]

omit [Fintype I] in
/-- The coordinates vanish exactly when the predictions are the target law. -/
theorem redCoord_eq_zero {q T : I → O → ℝ} (hq : ∀ i o, 0 < q i o) (h1 : ∀ i, ∑ o, q i o = 1) :
    redCoord o₀ q T = 0 ↔ ∀ i, softmax (T i) = q i := by
  haveI : Nonempty O := ⟨o₀⟩
  constructor
  · intro h i
    rw [← softmax_redCoord o₀ q T i, h]
    have h2 : ∀ o, fillRow o₀ (0 : RedSpace I o₀) i o = 0 := fun o => by
      unfold fillRow
      split_ifs <;> rfl
    simp only [h2, add_zero]
    exact softmax_log (hq i) (h1 i)
  · intro h
    ext z
    rw [redCoord_apply, ← h z.1, natcanc_log_softmax, natcanc_log_softmax]
    show _ = (0 : ℝ)
    ring

variable {o₀} {ω : I → ℝ} {q : I → O → ℝ}

theorem redLoss_nonneg (hω : ∀ i, 0 < ω i) (hq : ∀ i o, 0 < q i o) (y : RedSpace I o₀) :
    0 ≤ redLoss o₀ ω q y := by
  haveI : Nonempty O := ⟨o₀⟩
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hω i).le (Finset.sum_nonneg fun o _ => ?_)
  exact mul_nonneg (natcanc_softmax_pos _ o).le
    (InformationTheory.klFun_nonneg (div_nonneg (hq i o).le (natcanc_softmax_pos _ o).le))

theorem fillRow_line (v : RedSpace I o₀) (s : ℝ) (i : I) (o : O) :
    fillRow o₀ (0 + s • v) i o = s * fillRow o₀ v i o := by
  rw [zero_add]
  unfold fillRow
  split_ifs
  · rw [mul_zero]
  · rfl

theorem redLoss_eq (h1 : ∀ i, ∑ o, q i o = 1) (y : RedSpace I o₀) : redLoss o₀ ω q y =
    ∑ i, ω i * (∑ o, q i o * Real.log (q i o) - ∑ o, q i o * (Real.log (q i o) + fillRow o₀ y i o) +
      Real.log (∑ o, Real.exp (Real.log (q i o) + fillRow o₀ y i o))) := by
  haveI : Nonempty O := ⟨o₀⟩
  exact Finset.sum_congr rfl fun i _ => by rw [natcanc_kl_form _ _ (h1 i)]

theorem redLoss_zero (hq : ∀ i o, 0 < q i o) (h1 : ∀ i, ∑ o, q i o = 1) : redLoss o₀ ω q 0 = 0 := by
  rw [redLoss_eq h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ∀ o, fillRow o₀ (0 : RedSpace I o₀) i o = 0 := fun o => by
    unfold fillRow
    split_ifs <;> rfl
  simp only [h2, add_zero, Real.exp_log (hq i _), h1 i, Real.log_one, sub_self, mul_zero]

theorem redLoss_contDiff (h1 : ∀ i, ∑ o, q i o = 1) {n : WithTop ℕ∞} : ContDiff ℝ n (redLoss o₀ ω q) := by
  haveI : Nonempty O := ⟨o₀⟩
  have hf : ∀ i o, ContDiff ℝ n fun y : RedSpace I o₀ => Real.log (q i o) + fillRow o₀ y i o := by
    intro i o
    refine contDiff_const.add ?_
    by_cases h : o = o₀
    · simp only [fillRow, dif_pos h]
      exact contDiff_const
    · simp only [fillRow, dif_neg h]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (⟨o, h⟩ : {o : O // o ≠ o₀}))).contDiff
  rw [show redLoss o₀ ω q = _ from funext (redLoss_eq h1)]
  refine ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_const.sub
    (ContDiff.sum fun o _ => contDiff_const.mul (hf i o))).add
      (ContDiff.log (ContDiff.sum fun o _ => (hf i o).exp) fun y => ?_))
  exact (natcanc_Z_pos _).ne'

omit [DecidableEq O] in
/-- The variance of a row that is zero at one outcome. -/
theorem var_row {p : O → ℝ} (hp : ∀ o, 0 < p o) (h1 : ∑ o, p o = 1) (v : O → ℝ) (h0 : v o₀ = 0) :
    0 ≤ ∑ o, p o * v o ^ 2 - (∑ o, p o * v o) ^ 2 ∧
      ((∃ o, v o ≠ 0) → 0 < ∑ o, p o * v o ^ 2 - (∑ o, p o * v o) ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ o, p o * v o := ⟨_, rfl⟩
  have e : ∑ o, p o * v o ^ 2 - (∑ o, p o * v o) ^ 2 = ∑ o, p o * (v o - m) ^ 2 := by
    have e1 : ∀ o, p o * (v o - m) ^ 2 = p o * v o ^ 2 - 2 * m * (p o * v o) + m ^ 2 * p o := fun o => by ring
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, ← hm]
    ring
  have hnn : ∀ o ∈ (univ : Finset O), 0 ≤ p o * (v o - m) ^ 2 := fun o _ =>
    mul_nonneg (hp o).le (sq_nonneg _)
  rw [e]
  refine ⟨Finset.sum_nonneg hnn, fun ⟨o, ho⟩ => ?_⟩
  refine Finset.sum_pos' hnn ?_
  by_cases hm0 : m = 0
  · exact ⟨o, Finset.mem_univ _, mul_pos (hp o) (pow_pos_of_ne (by rw [hm0, sub_zero]; exact ho))⟩
  · exact ⟨o₀, Finset.mem_univ _, mul_pos (hp o₀) (pow_pos_of_ne (by rw [h0, zero_sub]; exact neg_ne_zero.2 hm0))⟩
where
  pow_pos_of_ne {x : ℝ} (hx : x ≠ 0) : 0 < x ^ 2 := by positivity

/-- The Hessian of the loss at the target law is positive definite. -/
theorem redLoss_hess_pos (hω : ∀ i, 0 < ω i) (hq : ∀ i o, 0 < q i o) (h1 : ∀ i, ∑ o, q i o = 1)
    (v : RedSpace I o₀) (hv : v ≠ 0) : 0 < ⟪hessOp (redLoss o₀ ω q) 0 v, v⟫_ℝ := by
  haveI : Nonempty O := ⟨o₀⟩
  have hC : ContDiff ℝ 2 (redLoss o₀ ω q) := redLoss_contDiff h1
  obtain ⟨V, hV⟩ : ∃ V : I → O → ℝ, V = fillRow o₀ v := ⟨_, rfl⟩
  have hA : ∀ t, HasDerivAt (fun s : ℝ => redLoss o₀ ω q (0 + s • v)) (∑ i, ω i * ((0 - ∑ o, q i o * V i o) +
      ∑ o, softmax (fun o => Real.log (q i o) + t * V i o) o * V i o)) t := by
    intro t
    have e : (fun s : ℝ => redLoss o₀ ω q (0 + s • v)) = fun s => ∑ i, ω i * (∑ o, q i o * Real.log (q i o) -
        ∑ o, q i o * (Real.log (q i o) + s * V i o) +
          Real.log (∑ o, Real.exp (Real.log (q i o) + s * V i o))) := by
      funext s
      rw [redLoss_eq h1, hV]
      simp only [fillRow_line]
    rw [e]
    have ha : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b t := fun a b => by
      simpa using ((hasDerivAt_id' t).mul_const b).const_add a
    exact HasDerivAt.sum fun i _ => (((hasDerivAt_const t _).sub
      (HasDerivAt.sum fun o _ => (ha _ _).const_mul _)).add
        (natcanc_hasDerivAt_lse (fun o => Real.log (q i o)) (V i) t)).const_mul _
  have hB : HasDerivAt (fun t : ℝ => ∑ i, ω i * ((0 - ∑ o, q i o * V i o) +
      ∑ o, softmax (fun o => Real.log (q i o) + t * V i o) o * V i o))
      (∑ i, ω i * logsumexpHessian (fun o => Real.log (q i o) + 0 * V i o) (V i)) 0 :=
    HasDerivAt.sum fun i _ => ((natcanc_hasDerivAt_grad (fun o => Real.log (q i o)) (V i) 0).const_add _).const_mul _
  have h2 := line_second hC 0 v v
  have e2 : (fun t : ℝ => ⟪gradient (redLoss o₀ ω q) (0 + t • v), v⟫_ℝ) = fun t : ℝ =>
      ∑ i, ω i * ((0 - ∑ o, q i o * V i o) + ∑ o, softmax (fun o => Real.log (q i o) + t * V i o) o * V i o) :=
    funext fun t => (line_first (hC.differentiable (by norm_num)) 0 v t).unique (hA t)
  rw [e2] at h2
  rw [h2.unique hB]
  have hH : ∀ i, logsumexpHessian (fun o => Real.log (q i o) + 0 * V i o) (V i) =
      ∑ o, q i o * V i o ^ 2 - (∑ o, q i o * V i o) ^ 2 := by
    intro i
    simp only [zero_mul, add_zero]
    unfold logsumexpHessian
    rw [softmax_log (hq i) (h1 i)]
  have h0 : ∀ i, V i o₀ = 0 := fun i => by
    rw [hV]
    exact dif_pos rfl
  simp only [hH]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hω i).le (var_row (hq i) (h1 i) (V i) (h0 i)).1) ?_
  obtain ⟨z, hz⟩ : ∃ z, v z ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv (by ext z; exact hcon z)
  refine ⟨z.1, Finset.mem_univ _, mul_pos (hω _) ((var_row (hq _) (h1 _) (V z.1) (h0 _)).2 ⟨z.2.1, ?_⟩)⟩
  rw [hV, fillRow, dif_neg z.2.2]
  exact hz

end Reduced

/-! ### The excess risk of the transformer -/

section Risk
variable {A O : Type} [Fintype A] [Fintype O] {d L : ℕ} {w : Fin L → ℕ}

/-- The Euclidean space of all parameters of the transformer. -/
abbrev ParSpace (A O : Type) [Fintype A] [Fintype O] (d L : ℕ) (w : Fin L → ℕ) :=
  EuclideanSpace ℝ (Slot A O d L w)

/-- The parameters given by a point of the parameter space. -/
def asTheta (θ : ParSpace A O d L w) : Theta A O d L w := fun s => θ s

/-- The point of the parameter space with the given parameters. -/
def toPar (θ : Theta A O d L w) : ParSpace A O d L w := (WithLp.equiv 2 (Slot A O d L w → ℝ)).symm θ

/-- Theorem 538: the excess risk `L(θ) = ∑ ω_p KL(q_p ‖ softmax ℓ_θ(p))` on the complete law. -/
def excessRisk (ε : ℝ) (P : Finset (List A)) (ω : List A → ℝ) (q : List A → O → ℝ)
    (θ : ParSpace A O d L w) : ℝ :=
  ∑ p ∈ P, ω p * finiteKL (q p) (softmax ((transformer ε (asTheta θ)).response p))

/-- The prediction of the parameters `θ` is exact on `P`. -/
def IsExact (ε : ℝ) (P : Finset (List A)) (q : List A → O → ℝ) (θ : ParSpace A O d L w) : Prop :=
  ∀ p ∈ P, softmax ((transformer ε (asTheta θ)).response p) = q p

variable [DecidableEq O] (o₀ : O)

/-- The deviation of the natural logits from the logarithms of the target law. -/
def logitDev (ε : ℝ) (P : Finset (List A)) (q : List A → O → ℝ) (θ : ParSpace A O d L w) : RedSpace P o₀ :=
  redCoord o₀ (fun p : P => q p) fun p : P => (transformer ε (asTheta θ)).response p

theorem excessRisk_eq (ε : ℝ) (P : Finset (List A)) (ω : List A → ℝ) (q : List A → O → ℝ)
    (θ : ParSpace A O d L w) :
    excessRisk ε P ω q θ = redLoss o₀ (fun p : P => ω p) (fun p : P => q p) (logitDev o₀ ε P q θ) := by
  rw [logitDev, redLoss_redCoord]
  exact (Finset.sum_coe_sort P fun p =>
    ω p * finiteKL (q p) (softmax ((transformer ε (asTheta θ)).response p))).symm

theorem coord_contDiff {n : WithTop ℕ∞} (s : Slot A O d L w) :
    ContDiff ℝ n fun θ : ParSpace A O d L w => asTheta θ s :=
  (EuclideanSpace.proj (𝕜 := ℝ) s).contDiff

theorem logitDev_contDiff {ε : ℝ} (hε : 0 < ε) (P : Finset (List A)) (q : List A → O → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (logitDev (d := d) (w := w) o₀ ε P q) := by
  refine contDiff_euclidean.2 fun z => ?_
  exact ((response_contDiff hε coord_contDiff z.1.1 z.2.1).sub
    (response_contDiff hε coord_contDiff z.1.1 o₀)).sub contDiff_const

theorem logitDev_eq_zero {ε : ℝ} {P : Finset (List A)} {q : List A → O → ℝ} (hq : ∀ p ∈ P, ∀ o, 0 < q p o)
    (h1 : ∀ p ∈ P, ∑ o, q p o = 1) (θ : ParSpace A O d L w) :
    logitDev o₀ ε P q θ = 0 ↔ IsExact ε P q θ := by
  exact (redCoord_eq_zero o₀ (q := fun p : P => q p) (fun p => hq p.1 p.2) fun p => h1 p.1 p.2).trans
    ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.1 p.2⟩

omit [Fintype A] [DecidableEq O] [Fintype O] in
/-- The logits are linear in the output matrix. -/
theorem response_withOutput (ε : ℝ) (θ₀ : Theta A O d L w) (U : O → Fin (d + 1) → ℝ) (p : List A) (o : O) :
    (transformer ε (withOutput θ₀ U)).response p o =
      ∑ j, U o j * Ch1.rmsNorm ε (finalGain θ₀) 0 ((transformer ε (withOutput θ₀ 0)).state L p) j := by
  show ∑ j, U o j * Ch1.rmsNorm ε (finalGain θ₀) 0 ((transformer ε (withOutput θ₀ U)).state L p) j = _
  rw [state_withOutput ε θ₀ U 0]

omit [DecidableEq O] in
/-- The internal weights of `exists_realization` give any natural logits by the output matrix alone. -/
theorem Realizes.natural {ε : ℝ} {ℒ : TwoPrefixes A} {P : Finset (List A)} {θ₀ : Theta A O d L w}
    (hθ : Realizes ℒ P ε θ₀) (T : List A → O → ℝ) :
    ∃ U, ∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p := by
  obtain ⟨U, h, -⟩ := hθ.table T fun _ _ => 0
  exact ⟨U, h⟩

/-- If the output matrix alone gives any natural logits, the differential of the centered logits is surjective. -/
theorem logitDev_surjective {ε : ℝ} (hε : 0 < ε) {P : Finset (List A)} {θ₀ : Theta A O d L w}
    (hθ : ∀ T : List A → O → ℝ, ∃ U, ∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p) (q : List A → O → ℝ) (U : O → Fin (d + 1) → ℝ) :
    Function.Surjective (fderiv ℝ (logitDev o₀ ε P q) (toPar (withOutput θ₀ U))) := by
  classical
  intro y
  obtain ⟨V, hV⟩ := hθ fun p o => if h : p ∈ P then fillRow o₀ y ⟨p, h⟩ o else 0
  obtain ⟨v, hv⟩ : ∃ v : ParSpace A O d L w, v = toPar (withOutput 0 V) := ⟨_, rfl⟩
  have e1 : ∀ s : ℝ, asTheta (toPar (withOutput θ₀ U) + s • v) = withOutput θ₀ (U + s • V) := by
    intro s
    rw [hv]
    funext z
    rcases z with z | z | z
    · show θ₀ (.inl z) + s * 0 = θ₀ (.inl z)
      ring
    · rfl
    · show θ₀ (.inr (.inr z)) + s * 0 = θ₀ (.inr (.inr z))
      ring
  have e2 : ∀ (s : ℝ) p o, (transformer ε (withOutput θ₀ (U + s • V))).response p o =
      (transformer ε (withOutput θ₀ U)).response p o + s * (transformer ε (withOutput θ₀ V)).response p o := by
    intro s p o
    rw [response_withOutput, response_withOutput, response_withOutput, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (U o j + s * V o j) * _ = _
    ring
  have e3 : (fun s : ℝ => logitDev o₀ ε P q (toPar (withOutput θ₀ U) + s • v)) =
      fun s => logitDev o₀ ε P q (toPar (withOutput θ₀ U)) + s • y := by
    funext s
    ext z
    have h1 : ∀ o, (transformer ε (withOutput θ₀ V)).response z.1.1 o = fillRow o₀ y z.1 o := fun o => by
      rw [hV _ z.1.2]
      exact dif_pos z.1.2
    show (transformer ε (asTheta (toPar (withOutput θ₀ U) + s • v))).response z.1.1 z.2.1 -
        (transformer ε (asTheta (toPar (withOutput θ₀ U) + s • v))).response z.1.1 o₀ - _ =
      ((transformer ε (withOutput θ₀ U)).response z.1.1 z.2.1 -
        (transformer ε (withOutput θ₀ U)).response z.1.1 o₀ - _) + s * y z
    rw [e1, e2, e2, h1, h1, fillRow, fillRow, dif_pos rfl, dif_neg z.2.2]
    ring
  have hd := ((logitDev_contDiff (n := 1) o₀ hε P q).differentiable le_rfl
    (toPar (withOutput θ₀ U) + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (line_hasDerivAt (toPar (withOutput θ₀ U)) v 0)
  have hd' : HasDerivAt (fun s : ℝ => logitDev o₀ ε P q (toPar (withOutput θ₀ U) + s • v)) y 0 := by
    rw [e3]
    exact line_hasDerivAt _ y 0
  refine ⟨v, ?_⟩
  have h2 := hd.unique hd'
  rwa [zero_smul, add_zero] at h2

/-- The contrasts are continuous functions of the parameters. -/
theorem contrasts_continuous {ε : ℝ} (hε : 0 < ε) (ℒ : TwoPrefixes A) (a b : O) (c : ℝ) :
    Continuous fun θ : ParSpace A O d L w =>
      (transformer ε (asTheta θ)).alpha ℒ a b c / 2 - (transformer ε (asTheta θ)).beta ℒ a b c := by
  have h1 : ∀ p o, Continuous fun θ : ParSpace A O d L w => (transformer ε (asTheta θ)).response p o :=
    fun p o => (response_contDiff (n := 0) hε coord_contDiff p o).continuous
  have h2 : ∀ s o, Continuous fun θ : ParSpace A O d L w => (transformer ε (asTheta θ)).responseRem ℒ s o :=
    fun s o => (responseRem_contDiff (n := 0) hε coord_contDiff ℒ s o).continuous
  refine Continuous.sub (Continuous.div_const ?_ _) ?_
  · exact (continuous_finset_sum _ fun s _ => continuous_const.mul
      (((h1 (ℒ.x₂ s) a).sub (h1 (ℒ.x₂ s) b)).div_const c)).div_const 8
  · exact (continuous_finset_sum _ fun s _ => continuous_const.mul
      (((h2 s a).sub (h2 s b)).div_const c)).div_const 8

omit [DecidableEq O] in
theorem redSpace_finrank [DecidableEq O] (P : Finset (List A)) :
    Module.finrank ℝ (RedSpace P o₀) = P.card * (Fintype.card O - 1) := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_coe]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The local structure of the optima near an exact solution, for the risk itself. -/
theorem risk_local {ε : ℝ} (hε : 0 < ε) {P : Finset (List A)} {θ₀ : Theta A O d L w}
    (hθ : ∀ T : List A → O → ℝ, ∃ U, ∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p)
    {ω : List A → ℝ} {q : List A → O → ℝ} (hω : ∀ p ∈ P, 0 < ω p)
    (hq : ∀ p ∈ P, ∀ o, 0 < q p o) (h1 : ∀ p ∈ P, ∑ o, q p o = 1) {U : O → Fin (d + 1) → ℝ}
    (hU : IsExact ε P q (toPar (withOutput θ₀ U))) :
    ContDiff ℝ 2 (excessRisk (d := d) (w := w) ε P ω q) ∧ (∀ θ, 0 ≤ excessRisk (d := d) (w := w) ε P ω q θ) ∧
    ∃ W, IsOpen W ∧ toPar (withOutput θ₀ U) ∈ W ∧ ∃ c > 0, ∀ θ ∈ W,
      Function.Surjective (fderiv ℝ (logitDev o₀ ε P q) θ) ∧
      (gradient (excessRisk ε P ω q) θ = 0 → logitDev o₀ ε P q θ = 0) ∧
      (excessRisk ε P ω q θ = 0 ↔ logitDev o₀ ε P q θ = 0) ∧
      c * Real.sqrt (excessRisk ε P ω q θ) ≤ ‖gradient (excessRisk ε P ω q) θ‖ ∧
      (logitDev o₀ ε P q θ = 0 → LinearMap.ker (hessOp (excessRisk ε P ω q) θ) =
        LinearMap.ker (fderiv ℝ (logitDev o₀ ε P q) θ : ParSpace A O d L w →ₗ[ℝ] RedSpace P o₀)) := by
  have hω' : ∀ p : P, 0 < ω p := fun p => hω p.1 p.2
  have hq' : ∀ (p : P) o, 0 < q p o := fun p => hq p.1 p.2
  have h1' : ∀ p : P, ∑ o, q p o = 1 := fun p => h1 p.1 p.2
  have e : excessRisk (d := d) (w := w) ε P ω q = fun θ =>
      redLoss o₀ (fun p : P => ω p) (fun p : P => q p) (logitDev o₀ ε P q θ) :=
    funext fun θ => excessRisk_eq o₀ ε P ω q θ
  have hG := logitDev_contDiff (d := d) (w := w) (n := 2) o₀ hε P q
  have hℓ := redLoss_contDiff (o₀ := o₀) (ω := fun p : P => ω p) (n := 2) h1'
  rw [e]
  exact ⟨hℓ.comp hG, fun θ => redLoss_nonneg hω' hq' _, composite_optima hG hℓ (redLoss_zero hq' h1')
    (redLoss_nonneg hω' hq') (redLoss_hess_pos hω' hq' h1') ((logitDev_eq_zero o₀ hq h1 _).2 hU)
    (logitDev_surjective o₀ hε hθ q U)⟩

/-- The basin of an exact solution at which the continuous function `ψ` is positive: an open set of starts with a
positive excess risk that comes arbitrarily close to this solution. -/
theorem risk_basin {ε : ℝ} (hε : 0 < ε) {P : Finset (List A)} {θ₀ : Theta A O d L w}
    (hθ : ∀ T : List A → O → ℝ, ∃ U, ∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p)
    {ω : List A → ℝ} {q : List A → O → ℝ} (hω : ∀ p ∈ P, 0 < ω p)
    (hq : ∀ p ∈ P, ∀ o, 0 < q p o) (h1 : ∀ p ∈ P, ∑ o, q p o = 1) {U : O → Fin (d + 1) → ℝ}
    (hU : IsExact ε P q (toPar (withOutput θ₀ U))) {p₀ : List A} (hp₀ : p₀ ∈ P) {o₁ : O} (ho : o₁ ≠ o₀)
    {ψ : ParSpace A O d L w → ℝ} (hψ : Continuous ψ) (hψ0 : 0 < ψ (toPar (withOutput θ₀ U))) :
    ∃ V : Set (ParSpace A O d L w), IsOpen V ∧ toPar (withOutput θ₀ U) ∈ closure V ∧ (∀ θ ∈ V, 0 < excessRisk ε P ω q θ) ∧
      ∃ η₀ > 0, ∀ θ ∈ V, Attains (excessRisk ε P ω q) η₀ {θ | IsExact ε P q θ ∧ 0 < ψ θ} θ := by
  obtain ⟨hC, hnn, W, hWo, hxW, c, hc, hW⟩ := risk_local o₀ hε hθ hω hq h1 hU
  obtain ⟨x, hx⟩ : ∃ x, x = toPar (withOutput θ₀ U) := ⟨_, rfl⟩
  rw [← hx] at hxW hψ0 hU
  have hWn : W ∈ 𝓝 x := hWo.mem_nhds hxW
  have hx0 : excessRisk ε P ω q x = 0 := (hW x hxW).2.2.1.2 ((logitDev_eq_zero o₀ hq h1 x).2 hU)
  obtain ⟨V, hVo, hxV, η₀, hη₀, hV⟩ := basin hC hnn hx0 hc
    (Filter.mem_of_superset hWn fun θ hθ => (hW θ hθ).2.2.2.1)
    (Filter.inter_mem hWn ((isOpen_lt continuous_const hψ).mem_nhds hψ0))
  refine ⟨V ∩ {θ | 0 < excessRisk ε P ω q θ}, hVo.inter (isOpen_lt continuous_const hC.continuous), ?_,
    fun θ hθ => hθ.2, η₀, hη₀, fun θ hθ => ?_⟩
  · classical
    rw [← hx]
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    by_contra hne
    have h2 : ∀ᶠ θ in 𝓝 x, logitDev o₀ ε P q θ = 0 := by
      filter_upwards [hWn, hVo.mem_nhds hxV, hN] with θ hθW hθV hθN
      refine (hW θ hθW).2.2.1.1 (le_antisymm (not_lt.1 fun h => hne ⟨θ, hθN, hθV, h⟩) (hnn θ))
    have h3 : fderiv ℝ (logitDev o₀ ε P q) x = 0 := by
      have e : logitDev o₀ ε P q =ᶠ[𝓝 x] fun _ => 0 := h2
      rw [e.fderiv_eq, fderiv_const]
      rfl
    obtain ⟨v, hv⟩ := (hW x hxW).1 (EuclideanSpace.single (⟨p₀, hp₀⟩, ⟨o₁, ho⟩) (1 : ℝ))
    rw [h3] at hv
    have h4 := congrFun hv (⟨p₀, hp₀⟩, ⟨o₁, ho⟩)
    rw [EuclideanSpace.single_apply, if_pos rfl] at h4
    have h5 : (0 : ℝ) = 1 := h4
    exact zero_ne_one h5
  · have hS : {θ | θ ∈ W ∩ {θ | 0 < ψ θ} ∧ excessRisk ε P ω q θ = 0} ⊆ {θ | IsExact ε P q θ ∧ 0 < ψ θ} :=
      fun θ hθ => ⟨(logitDev_eq_zero o₀ hq h1 θ).1 ((hW θ hθ.1.1).2.2.1.1 hθ.2), hθ.1.2⟩
    obtain ⟨h2, h3, h4⟩ := hV θ hθ.1
    refine ⟨h2, fun γ hγ0 hγ => ?_, fun η hη hη0 => ?_⟩
    · obtain ⟨z, hz, hT⟩ := h3 γ hγ0 hγ
      exact ⟨z, hS hz, hT⟩
    · obtain ⟨z, hz, hT⟩ := h4 η hη hη0
      exact ⟨z, hS hz, hT⟩

end Risk

end
end LTIntRelease.LTInt.Ch5
