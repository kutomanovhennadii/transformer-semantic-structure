/- Auxiliary lemmas for the proofs of Section 8.8 of the paper. They are not statements of the paper;
the statements are in `Section08.lean`. -/
import LTIntRelease.Chapter08.Section08.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Definition 773. Natural and residual parts of the vector of trials -/

namespace NaturalReading
variable {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω} {C : TrialCatalog.{u}}
  {X : CatalogExecution C E} (N : NaturalReading L U X)

/-! ### Lemma 774. Natural part of the defect -/

end NaturalReading

/-- A prefix belongs to `Ξ` exactly when it has positive probability and no end symbol. -/
theorem natural_mem_Xi (L : PredictionSetting Ω A E) (x : List A) :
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
      (show ∑ ω ∈ P01R.cyl L.Y x, L.μ ω ≠ 0 from h.1.ne')
    exact ⟨ω, (Finset.mem_filter.mp hω).2⟩

/-- A prefix of `Ξ` is shorter than the horizon `N`. -/
theorem natural_Xi_length_lt (L : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L.Ξ) :
    x.length < L.N := by
  obtain ⟨hpos, he⟩ := (natural_mem_Xi L x).mp hx
  obtain ⟨ω, hω, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ ω ∈ P01R.cyl L.Y x, L.μ ω ≠ 0 from hpos.ne')
  have hp : x <+: L.Y ω := (Finset.mem_filter.mp hω).2
  have hne : x ≠ L.Y ω := by
    intro h
    obtain ⟨w, hw, _⟩ := L.text_end ω
    exact he (by rw [h, hw]; simp)
  have hlt : x.length < (L.Y ω).length :=
    lt_of_le_of_ne hp.length_le (fun h => hne (hp.eq_of_length h))
  exact lt_of_lt_of_le hlt (L.text_length ω)

/-- The law of the next symbol after a prefix of `Ξ` is a law. -/
theorem natural_p_laws (L : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L.Ξ) :
    (∀ a, 0 ≤ L.p x a) ∧ ∑ a, L.p x a = 1 := by
  classical
  obtain ⟨hpos, he⟩ := (natural_mem_Xi L x).mp hx
  refine ⟨fun a => div_nonneg (P01R.cylP_nonneg L.Y L.μ_nonneg _) hpos.le, ?_⟩
  have hs := P01R.cylP_sum_next L.μ L.Y L.eos
    (fun ω => by obtain ⟨w, hw, _⟩ := L.text_end ω; exact ⟨w, hw⟩) x he
  unfold PredictionSetting.p
  rw [← Finset.sum_div]
  show (∑ a, P01R.cylP L.μ L.Y (x ++ [a])) / P01R.cylP L.μ L.Y x = 1
  rw [← hs]
  exact div_self hpos.ne'

omit [Fintype A] [DecidableEq A] in
/-- The product along a word with a first letter splits off the first factor. -/
theorem natural_prod_cons (q : List A → A → ℝ) (x : List A) (a : A) (w : List A) :
    ∏ i : Fin (a :: w).length, q (x ++ (a :: w).take i) ((a :: w).get i) =
      q x a * ∏ i : Fin w.length, q ((x ++ [a]) ++ w.take i) (w.get i) := by
  refine (Fin.prod_univ_succ (n := w.length)
    (fun i : Fin (w.length + 1) => q (x ++ (a :: w).take i) ((a :: w).get i))).trans ?_
  simp [List.append_assoc]

omit [Fintype A] in
/-- The model probability of a leaf of the tree is the product of the predictions along its word. -/
theorem continuation_leafQ_eq (eos : A) (p q : List A → A → ℝ) (n : ℕ) (x : List A)
    (l : ContinuationTree.Leaf (continuationTree eos p q n x)) :
    ContinuationTree.leafQ _ l = ∏ i : Fin (ContinuationTree.leafWord _ l).length,
      q (x ++ (ContinuationTree.leafWord _ l).take i) ((ContinuationTree.leafWord _ l).get i) := by
  induction n generalizing x with
  | zero => simp [continuationTree, ContinuationTree.leafQ, ContinuationTree.leafWord]
  | succ n ih =>
    by_cases he : eos ∈ x
    · revert l
      have ht : continuationTree eos p q (n + 1) x =
          (ContinuationTree.stop : ContinuationTree A) := by
        simp [continuationTree, he]
      exact (congrArg (fun t : ContinuationTree A => ∀ l : ContinuationTree.Leaf t,
        ContinuationTree.leafQ t l = ∏ i : Fin (ContinuationTree.leafWord t l).length,
          q (x ++ (ContinuationTree.leafWord t l).take i)
            ((ContinuationTree.leafWord t l).get i)) ht).mpr (by
        intro l
        simp [ContinuationTree.leafQ, ContinuationTree.leafWord])
    · revert l
      have ht : continuationTree eos p q (n + 1) x =
          ContinuationTree.step (p x) (q x)
            (fun a => continuationTree eos p q n (x ++ [a])) := by
        simp [continuationTree, he]
      apply (congrArg (fun t : ContinuationTree A => ∀ l : ContinuationTree.Leaf t,
        ContinuationTree.leafQ t l = ∏ i : Fin (ContinuationTree.leafWord t l).length,
          q (x ++ (ContinuationTree.leafWord t l).take i)
            ((ContinuationTree.leafWord t l).get i)) ht).mpr
      rintro ⟨a, l⟩
      change q x a * ContinuationTree.leafQ _ l =
        ∏ i : Fin (a :: ContinuationTree.leafWord _ l).length,
          q (x ++ (a :: ContinuationTree.leafWord _ l).take i)
            ((a :: ContinuationTree.leafWord _ l).get i)
      rw [natural_prod_cons, ← ih (x ++ [a]) l]

/-- The leaves of the tree of continuations of `x` are the complete continuations, and the
probabilities of the leaves are the language and model laws. -/
theorem continuation_leaf_bijection (L : PredictionSetting Ω A E) {θ : E} {x : List A}
    (hx : 0 < L.P x) :
    ∃ f : ContinuationTree.Leaf (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ)
        (L.N - x.length) x) → L.Terminal x,
      Function.Bijective f ∧
        ∀ l, L.languageLaw x (f l) = ContinuationTree.leafP _ l ∧
          L.modelLaw θ x (f l) = ContinuationTree.leafQ _ l := by
  refine ⟨fun l => ⟨ContinuationTree.leafWord _ l,
    (continuationTree_words L.eos _ _ _ x _).1 ⟨l, rfl⟩⟩, ⟨?_, ?_⟩, fun l => ⟨?_, ?_⟩⟩
  · intro l l' h
    exact ContinuationTree.leafWord_injective _ (congrArg Subtype.val h)
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl⟩ := (continuationTree_words L.eos
      (naturalNext L.μ L.Y (L.q θ)) (L.q θ) _ x w).2 hw
    exact ⟨l, Subtype.ext hl⟩
  · show P01R.cylP L.μ L.Y (x ++ ContinuationTree.leafWord _ l) / P01R.cylP L.μ L.Y x = _
    have hx' : P01R.cylP L.μ L.Y x ≠ 0 := hx.ne'
    rw [← continuationTree_leaf_mass L.μ L.Y (L.q θ) L.eos L.μ_nonneg _ x l,
      mul_div_cancel_left₀ _ hx']
  · exact (continuation_leafQ_eq L.eos _ (L.q θ) _ x l).symm

/-- The language law and the model law on the complete continuations of a prefix of `Ξ`. -/
theorem continuation_laws (L : PredictionSetting Ω A E) {θ : E} (hθ : θ ∈ L.Θ) {x : List A}
    (hx : x ∈ L.Ξ) :
    (∀ w, 0 ≤ L.languageLaw x w) ∧ (∀ w, 0 < L.modelLaw θ x w) ∧
      ∑ w, L.languageLaw x w = 1 ∧ ∑ w, L.modelLaw θ x w = 1 := by
  obtain ⟨f, hf, hv⟩ := continuation_leaf_bijection L (θ := θ) ((natural_mem_Xi L x).mp hx).1
  have hvalid := continuationTree_valid L.μ L.Y (L.q θ) L.eos L.μ_nonneg
    (fun ω => (L.text_end ω).imp fun w h => h.1) (L.q_pos θ hθ) (L.q_sum θ hθ)
    (L.N - x.length) x
  refine ⟨fun w => ?_, fun w => ?_, ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := hf.2 w
    rw [(hv l).1]
    exact ContinuationTree.leafP_nonneg _ hvalid l
  · obtain ⟨l, rfl⟩ := hf.2 w
    rw [(hv l).2]
    exact ContinuationTree.leafQ_pos _ hvalid l
  · exact (Fintype.sum_bijective f hf (fun l => ContinuationTree.leafP _ l) (L.languageLaw x)
      fun l => (hv l).1.symm).symm.trans (ContinuationTree.leafP_sum _ hvalid)
  · exact (Fintype.sum_bijective f hf (fun l => ContinuationTree.leafQ _ l) (L.modelLaw θ x)
      fun l => (hv l).2.symm).symm.trans (ContinuationTree.leafQ_sum _ hvalid)

/-- One step of the decomposition of the set of prefixes below a prefix `x`: `x` itself and the
prefixes below `x ++ [a]`, `a ∈ A`. -/
theorem continuation_indicator_step (x x' : List A) (n : ℕ) (t : ℝ) :
    ((if x' = x then t else 0) +
      ∑ a : A, if x ++ [a] <+: x' ∧ x'.length < (x ++ [a]).length + n then t else 0) =
      if x <+: x' ∧ x'.length < x.length + (n + 1) then t else 0 := by
  by_cases hxx : x' = x
  · subst hxx
    rw [if_pos rfl, Finset.sum_eq_zero, if_pos ⟨List.prefix_refl _, by omega⟩, add_zero]
    intro a _
    rw [if_neg]
    rintro ⟨h, _⟩
    have := h.length_le
    simp at this
  · rw [if_neg hxx, zero_add]
    by_cases hpre : x <+: x'
    · obtain ⟨c, rfl⟩ := hpre
      rcases c with _ | ⟨a, r⟩
      · exact absurd (by simp) hxx
      · rw [Finset.sum_eq_single a]
        · have h1 : x ++ [a] <+: x ++ a :: r := ⟨r, by simp⟩
          have h2 : x <+: x ++ a :: r := List.prefix_append _ _
          by_cases hl : (x ++ a :: r).length < x.length + (n + 1)
          · rw [if_pos ⟨h1, by simp at hl ⊢; omega⟩, if_pos ⟨h2, hl⟩]
          · rw [if_neg (fun h => hl (by have := h.2; simp at this ⊢; omega)),
              if_neg (fun h => hl h.2)]
        · intro b _ hba
          rw [if_neg]
          rintro ⟨h, _⟩
          have h' : [b] <+: a :: r := (List.prefix_append_right_inj x).mp h
          exact hba (List.cons_prefix_cons.mp h').1
        · intro h
          exact absurd (Finset.mem_univ a) h
    · rw [if_neg (fun h => hpre h.1), Finset.sum_eq_zero]
      intro a _
      rw [if_neg]
      rintro ⟨h, _⟩
      exact hpre ((List.prefix_append x [a]).trans h)

/-- The excess risk of the finite tree of continuations of `x` with `n` further steps is the risk
over the prefixes of `Ξ` that extend `x` and are shorter than `|x| + n`. -/
theorem continuation_prefixExcess (L : PredictionSetting Ω A E) (θ : E) (n : ℕ) (x : List A) :
    prefixExcess L.μ L.Y (L.q θ) L.eos n x =
      ∑ x' ∈ L.Ξ, if x <+: x' ∧ x'.length < x.length + n then
        L.P x' * finiteKL (L.p x') (L.q θ x') else 0 := by
  induction n generalizing x with
  | zero =>
    rw [Finset.sum_eq_zero]
    · rfl
    intro x' _
    rw [if_neg]
    rintro ⟨h, h'⟩
    have := h.length_le
    omega
  | succ n ih =>
    by_cases he : L.eos ∈ x
    · rw [Finset.sum_eq_zero]
      · simp [prefixExcess, he]
      intro x' hx'
      rw [if_neg]
      rintro ⟨h, _⟩
      exact ((natural_mem_Xi L x').mp hx').2 (h.subset he)
    · simp only [prefixExcess, he, if_false]
      simp_rw [ih]
      rw [Finset.sum_comm]
      have hx0 : P01R.cylP L.μ L.Y x * finiteKL (naturalNext L.μ L.Y (L.q θ) x) (L.q θ x) =
          ∑ x' ∈ L.Ξ, if x' = x then L.P x' * finiteKL (L.p x') (L.q θ x') else 0 := by
        rw [Finset.sum_ite_eq']
        by_cases hx : x ∈ L.Ξ
        · rw [if_pos hx]
          obtain ⟨hpos, _⟩ := (natural_mem_Xi L x).mp hx
          have : naturalNext L.μ L.Y (L.q θ) x = L.p x := by
            funext a
            have hne : P01R.cylP L.μ L.Y x ≠ 0 := hpos.ne'
            simp only [naturalNext, hne, if_false, P01R.contP]
            rfl
          rw [this]
          rfl
        · rw [if_neg hx]
          have : P01R.cylP L.μ L.Y x = 0 := by
            apply le_antisymm _ (P01R.cylP_nonneg L.Y L.μ_nonneg x)
            by_contra hlt
            exact hx ((natural_mem_Xi L x).mpr ⟨not_le.mp hlt, he⟩)
          rw [this, zero_mul]
      rw [hx0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' _ => ?_
      exact continuation_indicator_step x x' n _

/-- The excess risk of the tree of continuations of `x` with the horizon `N` is `Δ_x`. -/
theorem continuation_prefixExcess_eq (L : PredictionSetting Ω A E) (θ : E) {x : List A}
    (hx : x ∈ L.Ξ) :
    prefixExcess L.μ L.Y (L.q θ) L.eos (L.N - x.length) x = L.excessOver θ x := by
  have hxN := natural_Xi_length_lt L hx
  rw [continuation_prefixExcess L θ, PredictionSetting.excessOver, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  have h2 := natural_Xi_length_lt L hx'
  by_cases hp : x <+: x'
  · rw [if_pos ⟨hp, by omega⟩, if_pos hp]
  · rw [if_neg (fun h => hp h.1), if_neg hp]

omit [DecidableEq A] in
/-- The divergence is invariant under a bijection of the outcomes. -/
theorem continuation_KL_transfer {t : ContinuationTree A} {T : Type*} [Fintype T]
    (f : ContinuationTree.Leaf t → T) (hf : Function.Bijective f) (pL qL : T → ℝ)
    (hP : ∀ l, pL (f l) = ContinuationTree.leafP t l)
    (hQ : ∀ l, qL (f l) = ContinuationTree.leafQ t l) :
    finiteKL pL qL = finiteKL (ContinuationTree.leafP t) (ContinuationTree.leafQ t) := by
  unfold finiteKL
  exact (Fintype.sum_bijective f hf
    (fun l => ContinuationTree.leafQ t l *
      InformationTheory.klFun (ContinuationTree.leafP t l / ContinuationTree.leafQ t l))
    (fun w => qL w * InformationTheory.klFun (pL w / qL w)) fun l => by simp only [hP, hQ]).symm

/-- The chain rule for the law of complete continuations: the Kullback-Leibler divergence of the
model law from the language law on the complete continuations of `x` is the sum, over the
prefixes `x'` of `Ξ` that extend `x`, of `P(x')/P(x)` times the divergence of the next-symbol
laws after `x'`. -/
theorem continuation_KL_chain (L : PredictionSetting Ω A E) {θ : E} (hθ : θ ∈ L.Θ) {x : List A}
    (hx : x ∈ L.Ξ) :
    finiteKL (L.languageLaw x) (L.modelLaw θ x) = L.excessOver θ x / L.P x := by
  obtain ⟨hpos, _⟩ := (natural_mem_Xi L x).mp hx
  obtain ⟨f, hf, hv⟩ := continuation_leaf_bijection L (θ := θ) hpos
  have hvalid := continuationTree_valid L.μ L.Y (L.q θ) L.eos L.μ_nonneg
    (fun ω => (L.text_end ω).imp fun w h => h.1) (L.q_pos θ hθ) (L.q_sum θ hθ)
    (L.N - x.length) x
  rw [continuation_KL_transfer f hf _ _ (fun l => (hv l).1) (fun l => (hv l).2),
    ContinuationTree.terminal_KL_chain _ hvalid]
  have h2 := prefixExcess_bridge L.μ L.Y (L.q θ) L.eos L.μ_nonneg (L.N - x.length) x
  have h3 := ContinuationTree.weightedExcess_eq
    (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ) (L.N - x.length) x)
    (P01R.cylP L.μ L.Y x)
  have h4 := continuation_prefixExcess_eq L θ hx
  rw [eq_div_iff hpos.ne', mul_comm]
  exact h3.symm.trans (h2.trans h4)

/-- The weight of a trial is positive. -/
theorem natural_weight_pos (C : TrialCatalog.{u}) (i : C.Index) : 0 < C.weight i :=
  mul_pos (C.μ_pos _) (C.lam_pos _ _)

/-- The squared norm of the normalized difference of two laws. -/
theorem natural_lawVector_norm_sq {W : Type u} [Fintype W] {F : Type v} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (q p : W → ℝ) :
    ‖(lawVector q p : DiscrepancySpace W F)‖ ^ 2 = (∑ a, (q a - p a) ^ 2) / 2 := by
  unfold lawVector
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs, div_pow, Finset.sum_div]

/-- The Pinsker bound for the squared distance of two laws. -/
theorem natural_sq_le_KL {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hq : ∀ w, 0 < q w) (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) :
    (∑ w, (q w - p w) ^ 2) / 2 ≤ finiteKL p q := by
  have h := finite_pinsker p q hp hq hp1 hq1
  have h2 : ∑ w, (q w - p w) ^ 2 ≤ (∑ w, |q w - p w|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun w => |q w - p w|)
      (fun w _ => abs_nonneg _)
    simpa [sq_abs] using this
  have h3 : ∑ w, |p w - q w| = ∑ w, |q w - p w| :=
    Finset.sum_congr rfl fun w _ => abs_sub_comm _ _
  unfold totalVariation at h
  rw [h3] at h
  nlinarith

/-- The divergence of two laws is nonnegative. -/
theorem natural_KL_nonneg {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hq : ∀ w, 0 < q w) (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) : 0 ≤ finiteKL p q :=
  le_trans (by positivity) (finite_pinsker p q hp hq hp1 hq1)

/-- The squared prediction error on a natural row is at most twice its divergence: Pinsker's
inequality and, for the variants of a level, the contraction of the total variation by the
interpretation. -/
theorem natural_row_sq_le (L : PredictionSetting Ω A E) (U : SemanticHierarchy Ω) {θ : E}
    (hθ : θ ∈ L.Θ) (r : NaturalRow L U) :
    (∑ b, (r.modelLaw θ b - r.languageLaw b) ^ 2) / 2 ≤ r.divergence θ := by
  cases r with
  | nextSymbol x =>
    exact natural_sq_le_KL _ _ (natural_p_laws L x.2).1 (L.q_pos θ hθ x.1)
      (natural_p_laws L x.2).2 (L.q_sum θ hθ x.1)
  | continuation x =>
    obtain ⟨hp, hq, hp1, hq1⟩ := continuation_laws L hθ x.2
    exact natural_sq_le_KL _ _ hp hq hp1 hq1
  | variant k x =>
    obtain ⟨hp, hq, hp1, hq1⟩ := continuation_laws L hθ x.2
    have h1 := finite_pinsker _ _ hp hq hp1 hq1
    have h2 := interpreted_tv_contract (L.interpretationAt U k x.1) (L.languageLaw x.1)
      (L.modelLaw θ x.1) (fun w s => interpretation_nonneg L.μ L.Y (U.unit k) L.μ_nonneg _ s)
      (fun w => interpretation_normalized L.μ L.Y (U.unit k) _)
    have h3 := totalVariation_nonneg (P01R.interpreted (L.interpretationAt U k x.1) (L.languageLaw x.1))
      (P01R.interpreted (L.interpretationAt U k x.1) (L.modelLaw θ x.1))
    have h4 : ∑ τ : Option (U.Unit k),
        (L.modelVariant U θ k x.1 τ - L.languageVariant U k x.1 τ) ^ 2 ≤
        (∑ τ : Option (U.Unit k),
          |L.modelVariant U θ k x.1 τ - L.languageVariant U k x.1 τ|) ^ 2 := by
      have := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun τ : Option (U.Unit k) =>
        |L.modelVariant U θ k x.1 τ - L.languageVariant U k x.1 τ|) (fun τ _ => abs_nonneg _)
      simpa [sq_abs] using this
    have h5 : ∑ τ : Option (U.Unit k),
        |L.modelVariant U θ k x.1 τ - L.languageVariant U k x.1 τ| =
        2 * totalVariation (P01R.interpreted (L.interpretationAt U k x.1) (L.languageLaw x.1))
          (P01R.interpreted (L.interpretationAt U k x.1) (L.modelLaw θ x.1)) := by
      unfold totalVariation
      rw [mul_div_cancel₀ _ (two_ne_zero)]
      exact Finset.sum_congr rfl fun τ _ => abs_sub_comm _ _
    rw [h5] at h4
    show (∑ τ : Option (U.Unit k),
      (L.modelVariant U θ k x.1 τ - L.languageVariant U k x.1 τ) ^ 2) / 2 ≤
        finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1)
    nlinarith

namespace NaturalReading
variable {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω} {C : TrialCatalog.{u}}
  {X : CatalogExecution C E} (N : NaturalReading L U X)

/-- On a trial with a natural row the block of the natural part is the weighted normalized
prediction error on the row. -/
theorem natural_part_block_some (θ : E) (i : C.Index) (r : NaturalRow L U) (h : N.row i = some r) :
    N.naturalBlock θ i = Real.sqrt (C.weight i) •
      lawVector (fun a => r.modelLaw θ (N.outcome i r h a))
        (fun a => r.languageLaw (N.outcome i r h a)) := by
  unfold naturalBlock
  split
  · rename_i hn
    rw [h] at hn
    cases hn
  · rename_i r' hr'
    have : r' = r := by
      rw [h] at hr'
      exact (Option.some.inj hr').symm
    subst this
    rfl

/-- On a trial without a natural row the block of the natural part vanishes. -/
theorem natural_part_block_none (θ : E) (i : C.Index) (h : N.row i = none) :
    N.naturalBlock θ i = 0 := by
  unfold naturalBlock
  split
  · rfl
  · rename_i r hr
    rw [h] at hr
    cases hr

/-- The squared norm of the block of the natural part is at most the weight times the divergence
of the natural row. -/
theorem natural_part_block_le_row {θ : E} (hθ : θ ∈ L.Θ) (i : C.Index) (r : NaturalRow L U)
    (h : N.row i = some r) :
    ‖N.naturalBlock θ i‖ ^ 2 ≤ C.weight i * r.divergence θ := by
  rw [N.natural_part_block_some θ i r h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (natural_weight_pos C i).le, natural_lawVector_norm_sq]
  refine mul_le_mul_of_nonneg_left ?_ (natural_weight_pos C i).le
  have e : (∑ a, (r.modelLaw θ (N.outcome i r h a) - r.languageLaw (N.outcome i r h a)) ^ 2) =
      ∑ b, (r.modelLaw θ b - r.languageLaw b) ^ 2 :=
    Equiv.sum_comp (N.outcome i r h) (fun b => (r.modelLaw θ b - r.languageLaw b) ^ 2)
  rw [e]
  exact natural_row_sq_le L U hθ r

open Classical in
/-- The squared norm of the block of the natural part, bounded through the rows of the prefixes
of `Ξ`. -/
theorem natural_part_block_le {θ : E} (hθ : θ ∈ L.Θ) (i : C.Index) :
    ‖N.naturalBlock θ i‖ ^ 2 ≤ C.weight i *
      ((∑ x : L.Ξ, if N.row i = some (.nextSymbol x) then
          finiteKL (L.p x.1) (L.q θ x.1) else 0) +
        ∑ x : L.Ξ, if ∃ r, N.row i = some r ∧ r.OverContinuations x then
          finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1) else 0) := by
  rcases hrow : N.row i with _ | r
  · rw [N.natural_part_block_none θ i hrow]
    simp
  · have hb := N.natural_part_block_le_row hθ i r hrow
    cases r with
    | nextSymbol y => simpa [NaturalRow.OverContinuations, NaturalRow.divergence] using hb
    | continuation y => simpa [NaturalRow.OverContinuations, NaturalRow.divergence] using hb
    | variant k y => simpa [NaturalRow.OverContinuations, NaturalRow.divergence] using hb

open Classical in
/-- Regrouping of the sum over the trials by their rows. -/
theorem natural_part_regroup (fN fC : L.Ξ → ℝ) :
    ∑ i, C.weight i * ((∑ x : L.Ξ, if N.row i = some (.nextSymbol x) then fN x else 0) +
      ∑ x : L.Ξ, if ∃ r, N.row i = some r ∧ r.OverContinuations x then fC x else 0) =
    ∑ x : L.Ξ, N.nextWeight x * fN x + ∑ x : L.Ξ, N.continuationWeight x * fC x := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold nextWeight
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold continuationWeight
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- The total weights of rows are nonnegative. -/
theorem natural_part_weights_nonneg (x : L.Ξ) :
    0 ≤ N.nextWeight x ∧ 0 ≤ N.continuationWeight x := by
  constructor
  · unfold nextWeight
    exact Finset.sum_nonneg fun i _ => (natural_weight_pos C i).le
  · unfold continuationWeight
    exact Finset.sum_nonneg fun i _ => (natural_weight_pos C i).le

/-- The constant `κ` is nonnegative. -/
theorem natural_part_kappa_nonneg : 0 ≤ N.kappa := by
  unfold kappa
  refine Real.iSup_nonneg fun x' => add_nonneg
    (div_nonneg (N.natural_part_weights_nonneg x').1
      ((natural_mem_Xi L x'.1).mp x'.2).1.le)
    (Finset.sum_nonneg fun x _ => div_nonneg (N.natural_part_weights_nonneg x).2
      ((natural_mem_Xi L x.1).mp x.2).1.le)

open Classical in
/-- If only next-symbol rows are present, `κ = max_x w_x / P(x)`. -/
theorem natural_part_kappa_next (h : ∀ i r, N.row i = some r → ∃ x, r = .nextSymbol x) :
    N.kappa = ⨆ x : L.Ξ, N.nextWeight x / L.P x.1 := by
  have hc : ∀ x : L.Ξ, N.continuationWeight x = 0 := by
    intro x
    unfold continuationWeight
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨r, hr, hx⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y, rfl⟩ := h i r hr
    rcases hx with hx | ⟨k, hx⟩ <;> cases hx
  unfold kappa
  congr 1
  funext x'
  rw [Finset.sum_eq_zero fun x _ => by rw [hc x, zero_div], add_zero]

open Classical in
/-- If the natural component is absent, `κ = 0`. -/
theorem natural_part_kappa_none (h : ∀ i, N.row i = none) : N.kappa = 0 := by
  have hn : ∀ x : L.Ξ, N.nextWeight x = 0 := by
    intro x
    unfold nextWeight
    apply Finset.sum_eq_zero
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    rw [h i] at this
    cases this
  have hc : ∀ x : L.Ξ, N.continuationWeight x = 0 := by
    intro x
    unfold continuationWeight
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨r, hr, -⟩ := (Finset.mem_filter.mp hi).2
    rw [h i] at hr
    cases hr
  unfold kappa
  simp [hn, hc]

open Classical in
/-- The main estimate: `‖X‖² ≤ κ Δ`. -/
theorem natural_part_sq_le {θ : E} (hθ : θ ∈ L.Θ) :
    ‖N.naturalPart θ‖ ^ 2 ≤ N.kappa * L.excess θ := by
  have hP : ∀ x : L.Ξ, 0 < L.P x.1 := fun x => ((natural_mem_Xi L x.1).mp x.2).1
  have hkN0 : ∀ x : L.Ξ, 0 ≤ finiteKL (L.p x.1) (L.q θ x.1) := fun x => by
    obtain ⟨h1, h2⟩ := natural_p_laws L x.2
    exact natural_KL_nonneg _ _ h1 (L.q_pos θ hθ x.1) h2 (L.q_sum θ hθ x.1)
  have h1 : ‖N.naturalPart θ‖ ^ 2 = ∑ i, ‖N.naturalBlock θ i‖ ^ 2 := by
    rw [naturalPart, PiLp.norm_sq_eq_of_L2]
    rfl
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset C.Index)) =>
    N.natural_part_block_le hθ i
  rw [natural_part_regroup N (fun x => finiteKL (L.p x.1) (L.q θ x.1))
    (fun x => finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1))] at h2
  have h3 : ∀ x : L.Ξ, finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1) =
      (∑ x' : L.Ξ, if x.1 <+: x'.1 then L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) else 0) /
        L.P x.1 := by
    intro x
    rw [continuation_KL_chain L hθ x.2, PredictionSetting.excessOver, Finset.sum_filter]
    congr 1
    exact (Finset.sum_coe_sort L.Ξ (fun x' => if x.1 <+: x' then
      L.P x' * finiteKL (L.p x') (L.q θ x') else 0)).symm
  have h4 : ∑ x : L.Ξ, N.continuationWeight x *
      finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1) =
      ∑ x' : L.Ξ, L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) *
        ∑ x ∈ univ.filter (fun x : L.Ξ => x.1 <+: x'.1), N.continuationWeight x / L.P x.1 := by
    have e : ∀ x : L.Ξ, N.continuationWeight x *
        finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1) =
        ∑ x' : L.Ξ, if x.1 <+: x'.1 then L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) *
          (N.continuationWeight x / L.P x.1) else 0 := by
      intro x
      rw [h3 x, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      split_ifs
      · ring
      · simp
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [h4] at h2
  have h5 : ∀ x' : L.Ξ, N.nextWeight x' * finiteKL (L.p x'.1) (L.q θ x'.1) +
      L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) *
        ∑ x ∈ univ.filter (fun x : L.Ξ => x.1 <+: x'.1), N.continuationWeight x / L.P x.1 ≤
      L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) * N.kappa := by
    intro x'
    have e : N.nextWeight x' * finiteKL (L.p x'.1) (L.q θ x'.1) =
        L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) * (N.nextWeight x' / L.P x'.1) := by
      field_simp [(hP x').ne']
      ring
    rw [e, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hP x').le (hkN0 x'))
    exact le_ciSup (f := fun x' : L.Ξ => N.nextWeight x' / L.P x'.1 +
      ∑ x ∈ univ.filter (fun x : L.Ξ => x.1 <+: x'.1), N.continuationWeight x / L.P x.1)
      (Set.finite_range _).bddAbove x'
  have h6 : L.excess θ = ∑ x' : L.Ξ, L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) := by
    rw [(risk_over_prefixes L θ hθ).2.1]
    exact (Finset.sum_coe_sort L.Ξ (fun x => L.P x * finiteKL (L.p x) (L.q θ x))).symm
  rw [h1, h6, Finset.mul_sum]
  calc ∑ i, ‖N.naturalBlock θ i‖ ^ 2 ≤ _ := h2
    _ = ∑ x' : L.Ξ, (N.nextWeight x' * finiteKL (L.p x'.1) (L.q θ x'.1) +
          L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) *
            ∑ x ∈ univ.filter (fun x : L.Ξ => x.1 <+: x'.1),
              N.continuationWeight x / L.P x.1) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ x' : L.Ξ, L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1) * N.kappa :=
        Finset.sum_le_sum fun x' _ => h5 x'
    _ = ∑ x' : L.Ξ, N.kappa * (L.P x'.1 * finiteKL (L.p x'.1) (L.q θ x'.1)) :=
        Finset.sum_congr rfl fun x' _ => mul_comm _ _

end NaturalReading

/-! ### Proposition 775. Estimate of the defect along the trajectory -/

/-- The mean value inequality on a closed interval when the derivative is given on the open
interval only. -/
theorem trajectory_interval_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {a b C : ℝ} (hab : a < b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ r ∈ Set.Ioo a b, HasDerivAt f (f' r) r) (hb : ∀ r ∈ Set.Ioo a b, ‖f' r‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  have key : ∀ a' ∈ Set.Ioo a b, ‖f b - f a'‖ ≤ C * (b - a') := by
    intro a' ha'
    have hsub : Set.Icc a' b ⊆ Set.Icc a b := Set.Icc_subset_Icc ha'.1.le le_rfl
    exact norm_image_sub_le_of_norm_deriv_right_le_segment (hc.mono hsub)
      (fun x hx => (hd x ⟨ha'.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hb x ⟨ha'.1.trans_le hx.1, hx.2⟩) b ⟨ha'.2.le, le_rfl⟩
  have hcont : ContinuousWithinAt f (Set.Ioi a) a :=
    (hc a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
  have h1 : Filter.Tendsto (fun a' => ‖f b - f a'‖) (nhdsWithin a (Set.Ioi a))
      (nhds ‖f b - f a‖) := (hcont.tendsto.const_sub (f b)).norm
  have h2 : Filter.Tendsto (fun a' => C * (b - a')) (nhdsWithin a (Set.Ioi a))
      (nhds (C * (b - a))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) key)

omit [FiniteDimensional ℝ E] in
/-- The change of a piecewise smooth function on a segment is at most `b ‖z' - z‖ + j`. -/
theorem trajectory_piecewise_bound {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : E → F} {z z' : E} {b j : ℝ} (P : PiecewiseSmoothChange V z z' b j) :
    ‖V z' - V z‖ ≤ b * ‖z' - z‖ + j := by
  obtain ⟨m, m_pos, s, s_zero, s_last, s_mono, piece, derivative, on_segment, continuous,
    smooth, bound, jumps⟩ := P
  have hpiece : ∀ k < m, ‖piece k (s (k + 1)) - piece k (s k)‖ ≤
      b * ‖z' - z‖ * (s (k + 1) - s k) := fun k hk =>
    trajectory_interval_bound (s_mono k hk) (continuous k hk) (smooth k hk) (bound k hk)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at jumps
  have e3 : ∑ k ∈ range (m' + 1), piece k (s (k + 1)) =
      ∑ k ∈ range m', piece k (s (k + 1)) + piece m' (s (m' + 1)) := Finset.sum_range_succ _ _
  have e4 : ∑ k ∈ range (m' + 1), piece k (s k) =
      ∑ k ∈ range m', piece (k + 1) (s (k + 1)) + piece 0 (s 0) :=
    Finset.sum_range_succ' (fun k => piece k (s k)) m'
  have ident : V z' - V z = (V z' - piece m' (s (m' + 1))) +
      ∑ k ∈ range (m' + 1), (piece k (s (k + 1)) - piece k (s k)) +
      ∑ k ∈ range m', (piece (k + 1) (s (k + 1)) - piece k (s (k + 1))) +
      (piece 0 (s 0) - V z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e3, e4]
    abel
  have hsum1 : ‖∑ k ∈ range (m' + 1), (piece k (s (k + 1)) - piece k (s k))‖ ≤
      b * ‖z' - z‖ := by
    calc _ ≤ ∑ k ∈ range (m' + 1), ‖piece k (s (k + 1)) - piece k (s k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range (m' + 1), b * ‖z' - z‖ * (s (k + 1) - s k) :=
          Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.mp hk)
      _ = b * ‖z' - z‖ := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => s k) (m' + 1), s_zero, s_last]
          ring
  have hsum2 : ‖∑ k ∈ range m', (piece (k + 1) (s (k + 1)) - piece k (s (k + 1)))‖ ≤
      ∑ k ∈ range m', ‖piece (k + 1) (s (k + 1)) - piece k (s (k + 1))‖ := norm_sum_le _ _
  rw [s_zero] at ident
  rw [s_last] at ident
  have n1 := norm_add_le ((V z' - piece m' 1) +
    ∑ k ∈ range (m' + 1), (piece k (s (k + 1)) - piece k (s k)) +
    ∑ k ∈ range m', (piece (k + 1) (s (k + 1)) - piece k (s (k + 1)))) (piece 0 0 - V z)
  have n2 := norm_add_le ((V z' - piece m' 1) +
    ∑ k ∈ range (m' + 1), (piece k (s (k + 1)) - piece k (s k)))
    (∑ k ∈ range m', (piece (k + 1) (s (k + 1)) - piece k (s (k + 1))))
  have n3 := norm_add_le (V z' - piece m' 1)
    (∑ k ∈ range (m' + 1), (piece k (s (k + 1)) - piece k (s k)))
  rw [ident]
  linarith

/-- A telescoping sum over an interval of naturals. -/
theorem trajectory_telescope_Ico (f : ℕ → ℝ) {l T : ℕ} (h : l ≤ T) :
    ∑ t ∈ Ico l T, (f t - f (t + 1)) = f l - f T := by
  induction T, h using Nat.le_induction with
  | base => simp
  | succ T hlT ih => rw [Finset.sum_Ico_succ_top hlT, ih]; ring

/-- The norm of a sequence is at most its initial norm plus the sum of the norms of the
increments. -/
theorem trajectory_norm_telescope {F : Type*} [NormedAddCommGroup F] (V : ℕ → F) {l T : ℕ}
    (h : l ≤ T) : ‖V T‖ ≤ ‖V l‖ + ∑ t ∈ Ico l T, ‖V (t + 1) - V t‖ := by
  induction T, h using Nat.le_induction with
  | base => simp
  | succ T hlT ih =>
    rw [Finset.sum_Ico_succ_top hlT]
    have h1 := norm_add_le (V T) (V (T + 1) - V T)
    rw [add_sub_cancel] at h1
    linarith

/-! ### Lemma 776. Sensitivity under several uses -/

/-- The squared norm of a vector of trials is the weighted sum of the squared norms of the
history blocks. -/
theorem sensitivity_norm_sq {C : TrialCatalog.{u}} {Θ : Type v} {X : CatalogExecution C Θ}
    (y : X.Space) : ‖y‖ ^ 2 = ∑ h, C.μ h * ‖historyBlock h y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [historyBlock, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [WithLp.equiv_symm_pi_apply]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (C.μ_pos h).le]
  field_simp [(C.μ_pos h).ne']

/-- The triangle inequality in the direct sum with the weights `μ_h` of sum one. -/
theorem sensitivity_weighted_triangle {H : Type*} [Fintype H] (μ : H → ℝ) (hμ : ∀ h, 0 < μ h)
    (hsum : ∑ h, μ h = 1) (a p : H → ℝ) (B c : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (ha : ∀ h, 0 ≤ a h) (hap : ∀ h, a h ≤ B * p h + c) :
    Real.sqrt (∑ h, μ h * a h ^ 2) ≤ B * Real.sqrt (∑ h, μ h * p h ^ 2) + c := by
  set S := Real.sqrt (∑ h, μ h * p h ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = ∑ h, μ h * p h ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun h _ => mul_nonneg (hμ h).le (sq_nonneg _))
  have hcs : ∑ h, μ h * p h ≤ S := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun h => Real.sqrt (μ h))
      (fun h => Real.sqrt (μ h) * p h)
    have e1 : ∀ h, Real.sqrt (μ h) * (Real.sqrt (μ h) * p h) = μ h * p h := fun h => by
      rw [← mul_assoc, Real.mul_self_sqrt (hμ h).le]
    have e2 : ∀ h, (Real.sqrt (μ h)) ^ 2 = μ h := fun h => Real.sq_sqrt (hμ h).le
    have e3 : ∀ h, (Real.sqrt (μ h) * p h) ^ 2 = μ h * p h ^ 2 := fun h => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3, hsum, one_mul] at h1
    rw [← hS2] at h1
    exact (abs_le_of_sq_le_sq' h1 hS0).2
  have hmain : ∑ h, μ h * a h ^ 2 ≤ (B * S + c) ^ 2 := by
    calc ∑ h, μ h * a h ^ 2 ≤ ∑ h, μ h * (B * p h + c) ^ 2 :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (ha h) (hap h) 2) (hμ h).le
      _ = B ^ 2 * ∑ h, μ h * p h ^ 2 + 2 * B * c * ∑ h, μ h * p h + c ^ 2 * ∑ h, μ h := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun h _ => by ring
      _ ≤ (B * S + c) ^ 2 := by
          rw [hsum, ← hS2]
          nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg hB hc)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hmain⟩

/-- For an orthogonal projection `P` onto a subspace, `⟪P u, u⟫ = ‖P u‖²`. -/
theorem sensitivity_inner_projection (K : Submodule ℝ E) (u : E) :
    @inner ℝ _ _ (K.subtypeL (K.orthogonalProjection u)) u = ‖K.orthogonalProjection u‖ ^ 2 := by
  have h := Submodule.inner_orthogonalProjection_eq_of_mem_left (K := K)
    (K.orthogonalProjection u) u
  rw [real_inner_self_eq_norm_sq] at h
  exact h.symm

end
end LTIntRelease.LTInt.Ch8
