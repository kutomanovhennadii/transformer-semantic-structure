/- Auxiliary lemmas for the proofs of Section 5.1 of the paper. They are not statements of the paper;
the statements are in `Section01.lean`. -/
import LTIntRelease.Chapter05.Section01.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04 Filter Topology
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Lemma 449. Decomposition of the risk over prefixes -/

/-- A prefix belongs to `Ξ` exactly when it has positive probability and no end symbol. -/
theorem risk_mem_Xi (L : PredictionSetting Ω A E) (x : List A) :
    x ∈ L.Ξ ↔ 0 < L.P x ∧ L.eos ∉ x := by
  unfold PredictionSetting.Ξ
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_inits]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨ω, hω, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ ω ∈ cyl L.Y x, L.μ ω ≠ 0 from h.1.ne')
    exact ⟨ω, (Finset.mem_filter.mp hω).2⟩

/-- The prefix of a prediction edge contains no end symbol. -/
theorem risk_edge_eos (L : PredictionSetting Ω A E) {x : List A} {a : A} {ω : Ω}
    (h : x ++ [a] <+: L.Y ω) : L.eos ∉ x := by
  intro he
  have hx : x <+: L.Y ω := (List.prefix_append x [a]).trans h
  have hxy := terminal_prefix_eq L.eos L.N (L.text_end ω) (L.text_length ω) hx (Or.inl he)
  have hl := h.length_le
  rw [← hxy] at hl
  simp at hl

/-- The prediction edges of the language can be replaced by `Ξ × Σ`. -/
theorem risk_edges_regroup (L : PredictionSetting Ω A E) (loss : List A × A → ℝ) :
    ∑ z ∈ allPrefixEdges L.Y, cylP L.μ L.Y (z.1 ++ [z.2]) * loss z =
      ∑ x ∈ L.Ξ, ∑ a, L.P (x ++ [a]) * loss (x, a) := by
  have hT : ∑ x ∈ L.Ξ, ∑ a, L.P (x ++ [a]) * loss (x, a) =
      ∑ z ∈ L.Ξ ×ˢ (univ : Finset A), cylP L.μ L.Y (z.1 ++ [z.2]) * loss z :=
    (Finset.sum_product L.Ξ (univ : Finset A)
      (fun z => cylP L.μ L.Y (z.1 ++ [z.2]) * loss z)).symm
  rw [hT]
  have hA : ∀ z ∈ allPrefixEdges L.Y, z ∉ L.Ξ ×ˢ (univ : Finset A) →
      cylP L.μ L.Y (z.1 ++ [z.2]) * loss z = 0 := by
    intro z hz hzT
    obtain ⟨ω, _, hω⟩ := Finset.mem_biUnion.mp hz
    have hp : z.1 ++ [z.2] <+: L.Y ω := (prefixEdges_mem_iff _ z.1 z.2).mp hω
    have he := risk_edge_eos L hp
    have hnot : ¬ 0 < L.P z.1 := fun h =>
      hzT (Finset.mem_product.mpr ⟨(risk_mem_Xi L z.1).mpr ⟨h, he⟩, mem_univ _⟩)
    have h0 : cylP L.μ L.Y z.1 = 0 :=
      le_antisymm (not_lt.mp hnot) (cylP_nonneg L.Y L.μ_nonneg _)
    have hm := cylP_mono L.Y L.μ_nonneg z.1 [z.2]
    have hn := cylP_nonneg L.Y L.μ_nonneg (z.1 ++ [z.2])
    have : cylP L.μ L.Y (z.1 ++ [z.2]) = 0 := by linarith
    rw [this, zero_mul]
  have hB : ∀ z ∈ L.Ξ ×ˢ (univ : Finset A), z ∉ allPrefixEdges L.Y →
      cylP L.μ L.Y (z.1 ++ [z.2]) * loss z = 0 := by
    intro z _ hzS
    by_contra hne
    have hc : cylP L.μ L.Y (z.1 ++ [z.2]) ≠ 0 := fun h => hne (by rw [h, zero_mul])
    obtain ⟨ω, hω, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    apply hzS
    exact Finset.mem_biUnion.mpr ⟨ω, mem_univ _,
      (prefixEdges_mem_iff _ z.1 z.2).mpr (Finset.mem_filter.mp hω).2⟩
  calc ∑ z ∈ allPrefixEdges L.Y, cylP L.μ L.Y (z.1 ++ [z.2]) * loss z
      = ∑ z ∈ allPrefixEdges L.Y ∩ (L.Ξ ×ˢ (univ : Finset A)),
          cylP L.μ L.Y (z.1 ++ [z.2]) * loss z :=
        (Finset.sum_subset Finset.inter_subset_left (fun z hz hzn =>
          hA z hz (fun hT => hzn (Finset.mem_inter.mpr ⟨hz, hT⟩)))).symm
    _ = ∑ z ∈ L.Ξ ×ˢ (univ : Finset A), cylP L.μ L.Y (z.1 ++ [z.2]) * loss z :=
        Finset.sum_subset Finset.inter_subset_right (fun z hz hzn =>
          hB z hz (fun hS => hzn (Finset.mem_inter.mpr ⟨hS, hz⟩)))

/-- The loss of a text is the sum over its prediction edges. -/
theorem risk_textLoss_edges (L : PredictionSetting Ω A E) (θ : E) (y : List A) :
    L.textLoss θ y = ∑ z ∈ prefixEdges y, -Real.log (L.q θ z.1 z.2) := by
  have hinj : ∀ i ∈ (univ : Finset (Fin y.length)), ∀ j ∈ (univ : Finset (Fin y.length)),
      (y.take i.val, y.get i) = (y.take j.val, y.get j) → i = j := by
    intro i _ j _ h
    apply Fin.ext
    have he := congrArg (fun z : List A × A => z.1.length) h
    simpa only [List.length_take, min_eq_left (Nat.le_of_lt i.isLt),
      min_eq_left (Nat.le_of_lt j.isLt)] using he
  unfold PredictionSetting.textLoss prefixEdges
  rw [Finset.sum_image hinj]

/-- The probabilities of the next symbol after `x ∈ Ξ` sum to one. -/
theorem risk_p_sum (L : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L.Ξ) :
    ∑ a, L.p x a = 1 := by
  classical
  obtain ⟨hpos, he⟩ := (risk_mem_Xi L x).mp hx
  have hs := cylP_sum_next L.μ L.Y L.eos
    (fun ω => by obtain ⟨w, hw, _⟩ := L.text_end ω; exact ⟨w, hw⟩) x he
  unfold PredictionSetting.p
  rw [← Finset.sum_div]
  show (∑ a, cylP L.μ L.Y (x ++ [a])) / cylP L.μ L.Y x = 1
  rw [← hs]
  exact div_self hpos.ne'

/-- The risk in terms of prefixes. -/
theorem risk_R_eq (L : PredictionSetting Ω A E) (θ : E) :
    L.R θ = ∑ x ∈ L.Ξ, L.P x * ∑ a, L.p x a * -Real.log (L.q θ x a) := by
  have h1 : L.R θ = ∑ ω, L.μ ω * ∑ z ∈ prefixEdges (L.Y ω), -Real.log (L.q θ z.1 z.2) := by
    unfold PredictionSetting.R
    exact Finset.sum_congr rfl (fun ω _ => by rw [risk_textLoss_edges])
  have h2 := textRisk_by_prefix L.μ L.Y (fun z => -Real.log (L.q θ z.1 z.2))
  have h3 := risk_edges_regroup L (fun z => -Real.log (L.q θ z.1 z.2))
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' := ((risk_mem_Xi L x).mp hx).1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hpa : L.P x * L.p x a = L.P (x ++ [a]) := by
    unfold PredictionSetting.p
    field_simp [hx'.ne']
  rw [← mul_assoc, hpa]

/-- The excess risk in terms of prefixes. -/
theorem risk_excess_eq (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    L.excess θ = ∑ x ∈ L.Ξ, L.P x * finiteKL (L.p x) (L.q θ x) := by
  unfold PredictionSetting.excess PredictionSetting.RB
  rw [risk_R_eq L θ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [← mul_sub]
  congr 1
  exact excess_eq_KL (L.p x) (L.q θ x) (L.q_pos θ hθ x)
    (by rw [risk_p_sum L hx, L.q_sum θ hθ x])

/-! ### Lemma 451. Gradient as a sum over repetitions -/

/-- The gradient of a weighted finite sum of differentiable functions is the weighted sum of
the gradients. -/
theorem gradrep_gradient_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → E → ℝ) (θ : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ) :
    gradient (fun z => ∑ i ∈ s, w i * f i z) θ = ∑ i ∈ s, w i • gradient (f i) θ := by
  have h : HasFDerivAt (fun z => ∑ i ∈ s, w i * f i z) (∑ i ∈ s, w i • fderiv ℝ (f i) θ) θ :=
    HasFDerivAt.sum (fun i hi => ((hf i hi).hasFDerivAt).const_mul (w i))
  unfold gradient
  rw [h.fderiv, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

/-- The logarithmic loss of one prediction is differentiable inside `Θ`. -/
theorem gradrep_loss_diff (L : PredictionSetting Ω A E) {θ : E} (hθ : θ ∈ L.Θ)
    (x : List A) (a : A) : DifferentiableAt ℝ (fun z => -Real.log (L.q z x a)) θ := by
  have hq : DifferentiableAt ℝ (fun z => L.q z x a) θ :=
    ((L.q_smooth x a).contDiffAt (L.Θ_open.mem_nhds hθ)).differentiableAt le_rfl
  exact (hq.log (L.q_pos θ hθ x a).ne').neg

/-- The loss of a text is differentiable inside `Θ`. -/
theorem gradrep_textLoss_diff (L : PredictionSetting Ω A E) {θ : E} (hθ : θ ∈ L.Θ)
    (y : List A) : DifferentiableAt ℝ (fun z => L.textLoss z y) θ := by
  unfold PredictionSetting.textLoss
  exact DifferentiableAt.sum (fun i _ => gradrep_loss_diff L hθ _ _)

/-- The mean of a function of one coordinate under the product weight. -/
theorem gradrep_pi_mean (μ : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) (M : ℕ) (j : Fin M) (g : Ω → ℝ) :
    ∑ c : Fin M → Ω, (∏ i, μ (c i)) * g (c j) = ∑ ω, μ ω * g ω := by
  have hL : ∏ i : Fin M, ∑ ω, μ ω * (if i = j then g ω else 1) = ∑ ω, μ ω * g ω := by
    have h : ∀ i : Fin M, ∑ ω, μ ω * (if i = j then g ω else 1) =
        if i = j then ∑ ω, μ ω * g ω else 1 := by
      intro i
      by_cases hi : i = j <;> simp [hi, hμ]
    simp_rw [h]
    simp
  have hR : ∀ c : Fin M → Ω, ∏ i, μ (c i) * (if i = j then g (c i) else 1) =
      (∏ i, μ (c i)) * g (c j) := by
    intro c
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  calc ∑ c : Fin M → Ω, (∏ i, μ (c i)) * g (c j)
      = ∑ c : Fin M → Ω, ∏ i, μ (c i) * (if i = j then g (c i) else 1) :=
        Finset.sum_congr rfl (fun c _ => (hR c).symm)
    _ = ∏ i : Fin M, ∑ ω, μ ω * (if i = j then g ω else 1) :=
        (Fintype.prod_sum (fun (i : Fin M) (ω : Ω) => μ ω * (if i = j then g ω else 1))).symm
    _ = ∑ ω, μ ω * g ω := hL

omit [FiniteDimensional ℝ E] in
/-- The mean of a vector function of one coordinate under the product weight. -/
theorem gradrep_pi_mean_vec (μ : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) (M : ℕ) (j : Fin M)
    (g : Ω → E) :
    ∑ c : Fin M → Ω, (∏ i, μ (c i)) • g (c j) = ∑ ω, μ ω • g ω := by
  apply ext_inner_right ℝ
  intro v
  simp only [sum_inner, real_inner_smul_left]
  exact gradrep_pi_mean μ hμ M j (fun ω => @inner ℝ E _ (g ω) v)

/-! ### Lemma 452. Decrease of the risk under gradient descent -/

/-- The excess risk is nonnegative inside `Θ`. -/
theorem excess_nonneg (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    0 ≤ L.excess θ := by
  rw [risk_excess_eq L θ hθ]
  refine Finset.sum_nonneg (fun x _ => mul_nonneg (cylP_nonneg L.Y L.μ_nonneg x) ?_)
  unfold finiteKL
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (L.q_pos θ hθ x a).le
    (InformationTheory.klFun_nonneg (div_nonneg (show 0 ≤ L.p x a from
      div_nonneg (cylP_nonneg L.Y L.μ_nonneg _) (cylP_nonneg L.Y L.μ_nonneg _))
      (L.q_pos θ hθ x a).le)))

/-- The expected risk is continuously differentiable on `Θ`. -/
theorem risk_contDiffOn (L : PredictionSetting Ω A E) : ContDiffOn ℝ 1 L.R L.Θ := by
  show ContDiffOn ℝ 1 (fun θ => ∑ ω, L.μ ω * L.textLoss θ (L.Y ω)) L.Θ
  refine ContDiffOn.sum (fun ω _ => ?_)
  refine contDiffOn_const.mul ?_
  show ContDiffOn ℝ 1 (fun θ => ∑ i : Fin (L.Y ω).length,
    -Real.log (L.q θ ((L.Y ω).take i) ((L.Y ω).get i))) L.Θ
  exact ContDiffOn.sum (fun i _ =>
    ((L.q_smooth _ _).log (fun z hz => (L.q_pos z hz _ _).ne')).neg)

/-- The expected risk has a gradient at each point of `Θ`. -/
theorem risk_hasGradientAt (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    HasGradientAt L.R (gradient L.R θ) θ :=
  (((risk_contDiffOn L).contDiffAt (L.Θ_open.mem_nhds hθ)).differentiableAt le_rfl).hasGradientAt

/-- The gradient of the expected risk is continuous at each point of `Θ`. -/
theorem risk_gradient_continuousAt (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    ContinuousAt (gradient L.R) θ := by
  have hc : ContinuousOn (fderiv ℝ L.R) L.Θ :=
    (risk_contDiffOn L).continuousOn_fderiv_of_isOpen L.Θ_open le_rfl
  have h : ContinuousAt (fderiv ℝ L.R) θ := hc.continuousAt (L.Θ_open.mem_nhds hθ)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp h

end
end LTIntRelease.LTInt.Ch5
