/- Auxiliary lemmas for the proofs of Section 5.2 of the paper. They are not statements of the paper;
the statements are in `Section02.lean`. -/
import LTIntRelease.Chapter05.Section02.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04
noncomputable section
universe u v
section Statements
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! Helper lemmas of Lemma 455 and Theorem 456. -/

/-- The product along a word with a first letter splits off the first factor. -/
theorem recog_prod_cons (q : List A → A → ℝ) (x : List A) (a : A) (w : List A) :
    ∏ i : Fin (a :: w).length, q (x ++ (a :: w).take i) ((a :: w).get i) =
      q x a * ∏ i : Fin w.length, q ((x ++ [a]) ++ w.take i) (w.get i) := by
  refine (Fin.prod_univ_succ (n := w.length)
    (fun i : Fin (w.length + 1) => q (x ++ (a :: w).take i) ((a :: w).get i))).trans ?_
  simp [List.append_assoc]

/-- The model probability of a leaf of the tree is the product of the predictions along its word. -/
theorem recog_leafQ_eq (eos : A) (p q : List A → A → ℝ) (n : ℕ) (x : List A)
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
      rw [recog_prod_cons, ← ih (x ++ [a]) l]

variable (L : PredictionSetting Ω A E)

/-- A prefix of `Ξ` is shorter than the horizon `N`. -/
theorem recog_Xi_length_lt {x : List A} (hx : x ∈ L.Ξ) : x.length < L.N := by
  obtain ⟨hpos, he⟩ := (risk_mem_Xi L x).mp hx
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

/-- If `xa ∈ Ξ` then `x ∈ Ξ`. -/
theorem recog_Xi_of_append {x : List A} {a : A} (h : x ++ [a] ∈ L.Ξ) : x ∈ L.Ξ := by
  rw [risk_mem_Xi] at h ⊢
  exact ⟨lt_of_lt_of_le h.1 (P01R.cylP_mono L.Y L.μ_nonneg x [a]),
    fun he => h.2 (List.mem_append_left _ he)⟩

/-- The tree of continuations of `x` is valid. -/
theorem recog_valid {θ : E} (hθ : θ ∈ L.Θ) (x : List A) :
    ContinuationTree.Valid (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ)
      (L.N - x.length) x) :=
  continuationTree_valid L.μ L.Y (L.q θ) L.eos L.μ_nonneg
    (fun ω => (L.text_end ω).imp fun w h => h.1) (L.q_pos θ hθ) (L.q_sum θ hθ) _ x

/-- The leaves of the tree of continuations of `x` are the complete continuations, and the
probabilities of the leaves are the model law and, for `P(x) > 0`, the language law. -/
theorem recog_leaf_bijection (θ : E) (x : List A) :
    ∃ f : ContinuationTree.Leaf (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ)
        (L.N - x.length) x) → L.Terminal x,
      Function.Bijective f ∧ (∀ l, L.modelLaw θ x (f l) = ContinuationTree.leafQ _ l ∧
        (0 < L.P x → L.languageLaw x (f l) = ContinuationTree.leafP _ l)) ∧
      ∀ l, (f l).1 = ContinuationTree.leafWord _ l := by
  refine ⟨fun l => ⟨ContinuationTree.leafWord _ l,
    (continuationTree_words L.eos _ _ _ x _).1 ⟨l, rfl⟩⟩, ⟨?_, ?_⟩, fun l => ⟨?_, fun hx => ?_⟩, fun l => rfl⟩
  · intro l l' h
    exact ContinuationTree.leafWord_injective _ (congrArg Subtype.val h)
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl⟩ := (continuationTree_words L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ)
      _ x w).2 hw
    exact ⟨l, Subtype.ext hl⟩
  · exact (recog_leafQ_eq L.eos _ (L.q θ) _ x l).symm
  · show P01R.cylP L.μ L.Y (x ++ ContinuationTree.leafWord _ l) / P01R.cylP L.μ L.Y x = _
    have hx' : P01R.cylP L.μ L.Y x ≠ 0 := hx.ne'
    rw [← continuationTree_leaf_mass L.μ L.Y (L.q θ) L.eos L.μ_nonneg _ x l,
      mul_div_cancel_left₀ _ hx']

/-- The model law is positive and normalized. -/
theorem recog_model_laws {θ : E} (hθ : θ ∈ L.Θ) (x : List A) :
    (∀ w, 0 < L.modelLaw θ x w) ∧ ∑ w, L.modelLaw θ x w = 1 := by
  obtain ⟨f, hf, hv, -⟩ := recog_leaf_bijection L θ x
  have hvalid := recog_valid L hθ x
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := hf.2 w
    rw [(hv l).1]
    exact ContinuationTree.leafQ_pos _ hvalid l
  · exact (Fintype.sum_bijective f hf (fun l => ContinuationTree.leafQ _ l) (L.modelLaw θ x)
      fun l => ((hv l).1).symm).symm.trans (ContinuationTree.leafQ_sum _ hvalid)

/-- The language law is nonnegative and normalized when `P(x) > 0`. -/
theorem recog_language_laws {θ : E} (hθ : θ ∈ L.Θ) {x : List A} (hx : 0 < L.P x) :
    (∀ w, 0 ≤ L.languageLaw x w) ∧ ∑ w, L.languageLaw x w = 1 := by
  obtain ⟨f, hf, hv, -⟩ := recog_leaf_bijection L θ x
  have hvalid := recog_valid L hθ x
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := hf.2 w
    rw [(hv l).2 hx]
    exact ContinuationTree.leafP_nonneg _ hvalid l
  · exact (Fintype.sum_bijective f hf (fun l => ContinuationTree.leafP _ l) (L.languageLaw x)
      fun l => ((hv l).2 hx).symm).symm.trans (ContinuationTree.leafP_sum _ hvalid)

/-- One step of the decomposition of the set of prefixes below a prefix `x`. -/
theorem recog_indicator_step (x x' : List A) (n : ℕ) (t : ℝ) :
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
theorem recog_prefixExcess (θ : E) (n : ℕ) (x : List A) :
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
      exact ((risk_mem_Xi L x').mp hx').2 (h.subset he)
    · simp only [prefixExcess, he, if_false]
      simp_rw [ih]
      rw [Finset.sum_comm]
      have hx0 : P01R.cylP L.μ L.Y x * finiteKL (naturalNext L.μ L.Y (L.q θ) x) (L.q θ x) =
          ∑ x' ∈ L.Ξ, if x' = x then L.P x' * finiteKL (L.p x') (L.q θ x') else 0 := by
        rw [Finset.sum_ite_eq']
        by_cases hx : x ∈ L.Ξ
        · rw [if_pos hx]
          obtain ⟨hpos, _⟩ := (risk_mem_Xi L x).mp hx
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
            exact hx ((risk_mem_Xi L x).mpr ⟨not_le.mp hlt, he⟩)
          rw [this, zero_mul]
      rw [hx0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' _ => ?_
      exact recog_indicator_step x x' n _

/-- The excess risk of the tree of continuations of `x` with the horizon `N` is `Δ_x`. -/
theorem recog_prefixExcess_eq (θ : E) {x : List A} (hx : x ∈ L.Ξ) :
    prefixExcess L.μ L.Y (L.q θ) L.eos (L.N - x.length) x = L.excessOver θ x := by
  have hxN := recog_Xi_length_lt L hx
  rw [recog_prefixExcess L θ, PredictionSetting.excessOver, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  have h2 := recog_Xi_length_lt L hx'
  by_cases hp : x <+: x'
  · rw [if_pos ⟨hp, by omega⟩, if_pos hp]
  · rw [if_neg (fun h => hp h.1), if_neg hp]

/-- Transport of a sum along a bijection. -/
theorem recog_sum_transfer {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (F : α → ℝ) (G : β → ℝ) (h : ∀ a, G (f a) = F a) :
    ∑ b, G b = ∑ a, F a :=
  (Fintype.sum_bijective f hf F G fun a => (h a).symm).symm

/-- The divergence is invariant under a bijection of the outcomes. -/
theorem recog_KL_transfer {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (pL qL : β → ℝ) (pT qT : α → ℝ)
    (hP : ∀ l, pL (f l) = pT l) (hQ : ∀ l, qL (f l) = qT l) :
    finiteKL pL qL = finiteKL pT qT := by
  unfold finiteKL
  exact recog_sum_transfer f hf _ _ fun l => by simp only [hP, hQ]

/-- The total variation is invariant under a bijection of the outcomes. -/
theorem recog_TV_transfer {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (pL qL : β → ℝ) (pT qT : α → ℝ)
    (hP : ∀ l, pL (f l) = pT l) (hQ : ∀ l, qL (f l) = qT l) :
    totalVariation pL qL = totalVariation pT qT := by
  unfold totalVariation
  rw [recog_sum_transfer f hf (fun l => |pT l - qT l|) (fun w => |pL w - qL w|)
    fun l => by simp only [hP, hQ]]

/-- The total variation is symmetric. -/
theorem recog_TV_comm {W : Type*} [Fintype W] (p q : W → ℝ) :
    totalVariation p q = totalVariation q p := by
  unfold totalVariation
  rw [Finset.sum_congr rfl fun w _ => abs_sub_comm (p w) (q w)]

/-- The variants of a law are transported along a bijection of the outcomes. -/
theorem recog_interpreted_transfer {α β S : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (κ : β → S → ℝ) (p : β → ℝ) (q : α → ℝ)
    (h : ∀ a, p (f a) = q a) (s : S) :
    interpreted κ p s = interpreted (fun a => κ (f a)) q s := by
  unfold interpreted
  exact recog_sum_transfer f hf (fun a => q a * κ (f a) s) (fun b => p b * κ b s)
    fun a => by simp only [h]

/-- The bounds of Theorem 456 for one prefix `x ∈ Ξ`: they come from the finite tree of
continuations, the chain rule for the relative entropy (`terminal_KL_chain`, via
`actual_ladder_bound`) and the identification of the tree with the actual stopped language. -/
theorem recog_bounds (U : SemanticHierarchy Ω) {θ : E} (hθ : θ ∈ L.Θ) {x : List A}
    (hx : x ∈ L.Ξ) :
    finiteKL (L.languageLaw x) (L.modelLaw θ x) = L.excessOver θ x / L.P x ∧
    totalVariation (L.languageLaw x) (L.modelLaw θ x) ≤
      Real.sqrt (L.excessOver θ x / (2 * L.P x)) ∧
    ∀ k, 2 * L.P x * (totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x)) ^ 2 ≤
        L.excessOver θ x ∧
      totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x) ≤
        Real.sqrt (L.excessOver θ x / (2 * L.P x)) := by
  obtain ⟨hpos, _⟩ := (risk_mem_Xi L x).mp hx
  obtain ⟨f, hf, hv, hw⟩ := recog_leaf_bijection L θ x
  have hΔ := recog_prefixExcess_eq L θ hx
  have hend : ∀ ω, ∃ w, L.Y ω = w ++ [L.eos] := fun ω => (L.text_end ω).imp fun w h => h.1
  have hPQ : ∀ l, L.languageLaw x (f l) = ContinuationTree.leafP _ l := fun l => (hv l).2 hpos
  have hQQ : ∀ l, L.modelLaw θ x (f l) = ContinuationTree.leafQ _ l := fun l => (hv l).1
  have hall : ∀ k : ℕ, (finiteKL (L.languageLaw x) (L.modelLaw θ x) =
        L.excessOver θ x / L.P x ∧
      totalVariation (L.languageLaw x) (L.modelLaw θ x) ≤
        Real.sqrt (L.excessOver θ x / (2 * L.P x))) ∧
      (2 * L.P x * (totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x)) ^ 2 ≤
        L.excessOver θ x ∧
      totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x) ≤
        Real.sqrt (L.excessOver θ x / (2 * L.P x))) := by
    intro k
    have hb := actual_ladder_bound (S := Option (U.Unit k)) L.μ L.Y (L.q θ) L.eos L.μ_nonneg
      hend (L.q_pos θ hθ) (L.q_sum θ hθ) (L.N - x.length) x hpos
      (fun l z => interpretation L.μ L.Y (U.unit k) (x ++ ContinuationTree.leafWord _ l) z)
      (fun l z => interpretation_nonneg L.μ L.Y (U.unit k) L.μ_nonneg _ z)
      (fun l => interpretation_normalized L.μ L.Y (U.unit k) _)
    dsimp only at hb
    rw [hΔ] at hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    have he : (fun l => L.interpretationAt U k x (f l)) = fun l =>
        interpretation L.μ L.Y (U.unit k) (x ++ ContinuationTree.leafWord _ l) := funext fun l => by
      rw [← hw l]
      rfl
    have hMV : L.modelVariant U θ k x = interpreted
        (fun l : (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ) (L.N - x.length) x).Leaf =>
            interpretation L.μ L.Y (U.unit k) (x ++ ContinuationTree.leafWord _ l))
        (ContinuationTree.leafQ _) := by
      funext τ
      have h := recog_interpreted_transfer f hf (L.interpretationAt U k x) (L.modelLaw θ x) _ hQQ τ
      rw [he] at h
      exact h
    have hLV : L.languageVariant U k x = interpreted
        (fun l : (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ) (L.N - x.length) x).Leaf =>
            interpretation L.μ L.Y (U.unit k) (x ++ ContinuationTree.leafWord _ l))
        (ContinuationTree.leafP _) := by
      funext τ
      have h := recog_interpreted_transfer f hf (L.interpretationAt U k x) (L.languageLaw x) _ hPQ τ
      rw [he] at h
      exact h
    have hTV : totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x) =
        totalVariation (interpreted
          (fun l : (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ) (L.N - x.length) x).Leaf =>
            interpretation L.μ L.Y (U.unit k) (x ++ ContinuationTree.leafWord _ l))
          (ContinuationTree.leafP _))
          (interpreted
          (fun l : (continuationTree L.eos (naturalNext L.μ L.Y (L.q θ)) (L.q θ) (L.N - x.length) x).Leaf =>
            interpretation L.μ L.Y (U.unit k) (x ++ ContinuationTree.leafWord _ l))
          (ContinuationTree.leafQ _)) := by
      rw [hMV, hLV, recog_TV_comm]
    have hP : L.P x = P01R.cylP L.μ L.Y x := rfl
    rw [hP, hTV, recog_KL_transfer f hf _ _ _ _ hPQ hQQ,
      recog_TV_transfer f hf _ _ _ _ hPQ hQQ]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨(hall 0).1.1, (hall 0).1.2, fun k => (hall k).2⟩

/-- `x ∈ Ξ` and `a` an arbitrary symbol: `a :: w` is a complete continuation of `x` for each
complete continuation `w` of `xa`. -/
theorem recog_cons_terminal {x : List A} (hx : x ∈ L.Ξ) (a : A) (w : L.Terminal (x ++ [a])) :
    stoppedContinuation L.eos (L.N - x.length) x (a :: w.1) := by
  have hlt := recog_Xi_length_lt L hx
  have he := ((risk_mem_Xi L x).mp hx).2
  have hn : L.N - x.length = (L.N - (x ++ [a]).length) + 1 := by simp; omega
  rw [hn]
  simp only [stoppedContinuation, he, if_false]
  exact ⟨a, w.1, rfl, w.2⟩

/-- Conversely, the tail of a complete continuation of `x` that begins with `a` is a complete
continuation of `xa`. -/
theorem recog_cons_inv {x : List A} (hx : x ∈ L.Ξ) {a : A} {r : List A}
    (h : stoppedContinuation L.eos (L.N - x.length) x (a :: r)) :
    stoppedContinuation L.eos (L.N - (x ++ [a]).length) (x ++ [a]) r := by
  have hlt := recog_Xi_length_lt L hx
  have he := ((risk_mem_Xi L x).mp hx).2
  have hn : L.N - x.length = (L.N - (x ++ [a]).length) + 1 := by simp; omega
  rw [hn] at h
  simp only [stoppedContinuation, he, if_false] at h
  obtain ⟨a', r', hcons, hr⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
  exact hr

/-- The strings that begin with `a` are the strings `a :: w`, `w` a continuation of `xa`. -/
theorem recog_sum_cons {x : List A} (hx : x ∈ L.Ξ) (a : A) (F : L.Terminal x → ℝ) :
    ∑ v ∈ univ.filter (fun v : L.Terminal x => v.1.head? = some a), F v =
      ∑ w : L.Terminal (x ++ [a]), F ⟨a :: w.1, recog_cons_terminal L hx a w⟩ := by
  symm
  refine Finset.sum_bij (fun w _ => (⟨a :: w.1, recog_cons_terminal L hx a w⟩ : L.Terminal x))
    ?_ ?_ ?_ ?_
  · intro w _
    simp
  · intro w _ w' _ h
    have := congrArg Subtype.val h
    exact Subtype.ext (List.cons.inj this).2
  · rintro ⟨v, hv⟩ hmem
    have hh : v.head? = some a := (Finset.mem_filter.mp hmem).2
    cases v with
    | nil => simp at hh
    | cons b r =>
      have hb : b = a := by simpa using hh
      subst hb
      exact ⟨⟨r, recog_cons_inv L hx hv⟩, Finset.mem_univ _, rfl⟩
  · intro w _
    rfl

/-- The model law of `a :: w` after `x` factors into the prediction of `a` and the model law of `w`
after `xa`. -/
theorem recog_model_cons (θ : E) {x : List A} (hx : x ∈ L.Ξ) (a : A)
    (w : L.Terminal (x ++ [a])) :
    L.modelLaw θ x ⟨a :: w.1, recog_cons_terminal L hx a w⟩ =
      L.q θ x a * L.modelLaw θ (x ++ [a]) w := by
  show ∏ i : Fin (a :: w.1).length, L.q θ (x ++ (a :: w.1).take i) ((a :: w.1).get i) = _
  rw [recog_prod_cons]
  rfl

/-- The probability that the generated continuation begins with `a` is the prediction of `a`. -/
theorem recog_filter_sum {θ : E} (hθ : θ ∈ L.Θ) {x : List A} (hx : x ∈ L.Ξ) (a : A) :
    ∑ v ∈ univ.filter (fun v : L.Terminal x => v.1.head? = some a), L.modelLaw θ x v =
      L.q θ x a := by
  rw [recog_sum_cons L hx a (L.modelLaw θ x)]
  simp_rw [recog_model_cons L θ hx a]
  rw [← Finset.mul_sum, (recog_model_laws L hθ (x ++ [a])).2, mul_one]

/-- `0 ≤ J ≤ r`. -/
theorem recog_joint_bounds (U : SemanticHierarchy Ω) {θ : E} (hθ : θ ∈ L.Θ) (k : ℕ)
    (x : List A) (a : A) (τ : Option (U.Unit k)) :
    0 ≤ recogJoint L U θ k x a τ ∧ recogJoint L U θ k x a τ ≤ L.modelVariant U θ k x τ := by
  have hnn : ∀ v : L.Terminal x, 0 ≤ L.modelLaw θ x v * L.interpretationAt U k x v τ :=
    fun v => mul_nonneg ((recog_model_laws L hθ x).1 v).le
      (interpretation_nonneg L.μ L.Y (U.unit k) L.μ_nonneg _ τ)
  exact ⟨Finset.sum_nonneg fun v _ => hnn v,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hnn v⟩

/-- The next-symbol mixture: `q_θ(x)(a) = ∑_τ J(a, τ)`. -/
theorem recog_joint_sum (U : SemanticHierarchy Ω) {θ : E} (hθ : θ ∈ L.Θ) {x : List A}
    (hx : x ∈ L.Ξ) (k : ℕ) (a : A) :
    ∑ τ, recogJoint L U θ k x a τ = L.q θ x a := by
  unfold recogJoint
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hone : ∀ v : L.Terminal x, ∑ τ, L.interpretationAt U k x v τ = 1 := fun v =>
    interpretation_normalized L.μ L.Y (U.unit k) _
  simp_rw [hone, mul_one]
  exact recog_filter_sum L hθ hx a

/-- The variants of the model after `xa`, multiplied by the prediction of `a`, are the joint mass. -/
theorem recog_variant_cons (U : SemanticHierarchy Ω) {θ : E} (hθ : θ ∈ L.Θ) {x : List A}
    (hx : x ∈ L.Ξ) (k : ℕ) (a : A) (τ : Option (U.Unit k)) :
    L.modelVariant U θ k (x ++ [a]) τ * L.q θ x a = recogJoint L U θ k x a τ := by
  unfold recogJoint
  rw [recog_sum_cons L hx a (fun v => L.modelLaw θ x v * L.interpretationAt U k x v τ)]
  unfold PredictionSetting.modelVariant interpreted
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [recog_model_cons L θ hx a w]
  have : L.interpretationAt U k x ⟨a :: w.1, recog_cons_terminal L hx a w⟩ =
      L.interpretationAt U k (x ++ [a]) w := by
    unfold PredictionSetting.interpretationAt
    simp
  rw [this]
  ring

/-- `r(τ) ρ(a ∣ τ)` is the joint mass `J(a, τ)`, also where `r(τ) = 0`. -/
theorem recog_variant_mul_next (U : SemanticHierarchy Ω) {θ : E} (hθ : θ ∈ L.Θ) (k : ℕ)
    (x : List A) (a : A) (τ : Option (U.Unit k)) :
    L.modelVariant U θ k x τ * L.nextGivenVariant U θ k x a τ = recogJoint L U θ k x a τ := by
  by_cases hr : L.modelVariant U θ k x τ = 0
  · obtain ⟨h0, h1⟩ := recog_joint_bounds L U hθ k x a τ
    rw [hr, zero_mul]
    exact (le_antisymm (hr ▸ h1) h0).symm
  · unfold PredictionSetting.nextGivenVariant recogJoint
    field_simp

/-- The sum of the nonzero summands `r(τ) ρ(a ∣ τ)` is the prediction of `a`. -/
theorem recog_mixture (U : SemanticHierarchy Ω) {θ : E} (hθ : θ ∈ L.Θ) {x : List A}
    (hx : x ∈ L.Ξ) (k : ℕ) (a : A) :
    ∑ τ ∈ univ.filter (fun τ => L.modelVariant U θ k x τ ≠ 0),
      L.modelVariant U θ k x τ * L.nextGivenVariant U θ k x a τ = L.q θ x a := by
  rw [← recog_joint_sum L U hθ hx k a, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := recog_variant_mul_next L U hθ k x a τ
  by_cases hr : L.modelVariant U θ k x τ = 0
  · rw [if_neg (not_not.mpr hr), ← h, hr, zero_mul]
  · rw [if_pos hr, h]

/-- Each summand of the excess risk is nonnegative. -/
theorem recog_term_nonneg {θ : E} (hθ : θ ∈ L.Θ) (x : List A) :
    0 ≤ L.P x * finiteKL (L.p x) (L.q θ x) := by
  refine mul_nonneg (P01R.cylP_nonneg L.Y L.μ_nonneg x) ?_
  unfold finiteKL
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (L.q_pos θ hθ x a).le
    (InformationTheory.klFun_nonneg (div_nonneg (show 0 ≤ L.p x a from
      div_nonneg (P01R.cylP_nonneg L.Y L.μ_nonneg _) (P01R.cylP_nonneg L.Y L.μ_nonneg _))
      (L.q_pos θ hθ x a).le)))

/-- The consistency of the interpretation with the truncation of the hierarchy, including `⊥`. -/
theorem recog_interp_map {W S S' : Type*} [DecidableEq W]
    [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    (μ : Ω → ℝ) (Y : Ω → W) (u : Ω → S') (t : S' → S) (w : W) (τ : Option S) :
    interpretation μ Y (fun ω => t (u ω)) w τ =
      ∑ τ' ∈ univ.filter (fun τ' : Option S' => Option.map t τ' = τ),
        interpretation μ Y u w τ' := by
  unfold interpretation
  by_cases h : push Y μ w = 0
  · simp only [dif_pos h]
    rw [Finset.sum_filter]
    rcases τ with _ | s
    · simp [Fintype.sum_option]
    · simp [Fintype.sum_option]
  · simp only [dif_neg h]
    rw [← Finset.sum_div]
    congr 1
    unfold push
    rcases τ with _ | s
    · have e : univ.filter (fun τ' : Option S' => Option.map t τ' = none) = {none} := by
        ext τ'; cases τ' <;> simp
      rw [e, Finset.sum_singleton]
      simp
    · symm
      have hmaps : ∀ ω ∈ univ.filter (fun ω => (Y ω, some (t (u ω))) = (w, some s)),
          (fun ω => some (u ω)) ω ∈
            univ.filter (fun τ' : Option S' => Option.map t τ' = some s) := by
        intro ω hω
        simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, Option.some.injEq] at hω ⊢
        simp [hω.2]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps μ]
      refine Finset.sum_congr rfl fun τ' hτ' => Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, Option.some.injEq] at hτ' ⊢
      constructor
      · rintro ⟨h1, h3⟩
        subst h3
        exact ⟨⟨h1, by simpa using hτ'⟩, rfl⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1.1, h3⟩

end Statements
end
end LTIntRelease.LTInt.Ch5
