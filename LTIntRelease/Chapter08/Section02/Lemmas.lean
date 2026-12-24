/- Auxiliary lemmas for the proofs of Section 8.2 of the paper. They are not statements of the paper;
the statements are in `Section02.lean`. -/
import LTIntRelease.Chapter08.Section02.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R P04
noncomputable section
universe u v w x y z

/-! ### Theorem 747. Correspondence of observable responses -/

/-- The divergence of finite nonnegative functions is nonnegative. -/
theorem observable_correspondence_kl_nonneg {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w) : 0 ≤ finiteKL p q :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (hq w) (InformationTheory.klFun_nonneg (div_nonneg (hp w) (hq w)))

/-- Zero divergence of dominated laws gives equality. -/
theorem observable_correspondence_eq_of_kl_zero {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : IsLaw p) (hq : IsLaw q) (hd : Dominated p q) (h : finiteKL p q = 0) : p = q := by
  unfold finiteKL at h
  have hterm : ∀ w ∈ (univ : Finset W), q w * InformationTheory.klFun (p w / q w) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (hq.nonneg w)
      (InformationTheory.klFun_nonneg (div_nonneg (hp.nonneg w) (hq.nonneg w))))).1 h
  funext w
  by_cases h0 : q w = 0
  · rw [h0]; exact hd w h0
  · have h1 := (mul_eq_zero.1 (hterm w (mem_univ w))).resolve_left h0
    have h2 := (InformationTheory.klFun_eq_zero_iff
      (div_nonneg (hp.nonneg w) (hq.nonneg w))).1 h1
    rwa [div_eq_one_iff_eq h0] at h2

/-- At zero excess risk every response equals the external signature of the class of its trace. -/
theorem observable_correspondence_ext_eq {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    (hD : D.excessRisk = 0) (hchecked : N.CheckedBy D 0) :
    ∀ q (r : N.Trace q), N.external q (N.traceClass q r) = N.response q r := by
  have hD' : ∑ d, D.weight d * finiteKL (D.P d) (D.Q d) = 0 := hD
  have hzero : ∀ d, finiteKL (D.P d) (D.Q d) = 0 := by
    have hnn : ∀ d ∈ (univ : Finset D.Use), 0 ≤ D.weight d * finiteKL (D.P d) (D.Q d) :=
      fun d _ => mul_nonneg (D.weight_pos d).le
        (observable_correspondence_kl_nonneg (D.law_P d).nonneg (D.law_Q d).nonneg)
    intro d
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hD' d (mem_univ d)
    exact (mul_eq_zero.1 h).resolve_left (D.weight_pos d).ne'
  intro q r
  funext k
  obtain ⟨hdom, d, _, hle⟩ := hchecked q r k
  have hkl : finiteKL (N.external q (N.traceClass q r) k) (N.response q r k) = 0 :=
    le_antisymm (hle.trans (hzero d).le)
      (observable_correspondence_kl_nonneg (N.law_external q _ k).nonneg
        (N.law_response q r k).nonneg)
  exact observable_correspondence_eq_of_kl_zero (N.law_external q _ k) (N.law_response q r k)
    hdom hkl

/-- An execution with outcome `some t` or `none` computes the quotient operation on the classes
of the traces. -/
theorem observable_correspondence_run_class {Q : Type u}
    {A : LanguageAlgebra.{u, v, w, x, y} Q} {N : NaturalTraces.{u, v, w, x, y, z} A}
    (E : N.Executions) (hundef : E.CorrectUndefined) {q : Q} (f : A.sem.Op q)
    (r : ∀ i, N.Trace (A.sem.arg f i)) (o : Option (N.Trace q)) (h : E.Run f r o) :
    A.quotientOp f (fun i => N.traceClass _ (r i)) = o.map (N.traceClass q) := by
  cases o with
  | none => exact hundef f r h
  | some t =>
    have h1 := A.compositional f (fun i => N.parse _ (r i)) (N.parse q t) (E.composed f r t h)
    have h2 := A.quotientOp_classOf f (fun i => A.content _ (N.parse _ (r i)))
    rw [h1] at h2
    exact h2

/-- Two traces have the same response class exactly when they have the same semantic class. -/
theorem observable_correspondence_responseOf_eq_iff {Q : Type u}
    {A : LanguageAlgebra.{u, v, w, x, y} Q} {N : NaturalTraces.{u, v, w, x, y, z} A}
    (hext : ∀ q (r : N.Trace q), N.external q (N.traceClass q r) = N.response q r)
    (hsuff : N.Sufficient) {q : Q} (r r' : N.Trace q) :
    N.responseOf q r = N.responseOf q r' ↔ N.traceClass q r = N.traceClass q r' := by
  constructor
  · intro h
    have h' : N.response q r = N.response q r' := congrArg Subtype.val h
    exact hsuff q _ (Set.mem_range_self r) _ (Set.mem_range_self r')
      ((hext q r).trans (h'.trans (hext q r').symm))
  · intro h
    exact Subtype.ext ((hext q r).symm.trans ((congrArg (N.external q) h).trans (hext q r')))

/-- Mapping an option by two maps with the same kernel gives equal results simultaneously. -/
theorem observable_correspondence_option_map_eq {α β γ : Type*} (g : α → β) (h : α → γ)
    (H : ∀ a a', g a = g a' ↔ h a = h a') (o o' : Option α) :
    o.map g = o'.map g ↔ o.map h = o'.map h := by
  cases o <;> cases o' <;> simp [H]

/-- The projection of the executions onto the response classes is single-valued. -/
theorem observable_correspondence_projection_unique {Q : Type u}
    {A : LanguageAlgebra.{u, v, w, x, y} Q} {N : NaturalTraces.{u, v, w, x, y, z} A}
    (hext : ∀ q (r : N.Trace q), N.external q (N.traceClass q r) = N.response q r)
    (hsuff : N.Sufficient) (E : N.Executions) (hundef : E.CorrectUndefined)
    {q : Q} (f : A.sem.Op q) (a : ∀ i, N.ResponseClass (A.sem.arg f i))
    (b b' : Option (N.ResponseClass q)) (hb : E.Projection N.responseOf f a b)
    (hb' : E.Projection N.responseOf f a b') : b = b' := by
  obtain ⟨r, o, hr, ha, rfl⟩ := hb
  obtain ⟨r', o', hr', ha', rfl⟩ := hb'
  have e1 := observable_correspondence_run_class E hundef f r o hr
  have e2 := observable_correspondence_run_class E hundef f r' o' hr'
  have hcl : (fun i => N.traceClass _ (r i)) = (fun i => N.traceClass _ (r' i)) :=
    funext fun i => (observable_correspondence_responseOf_eq_iff hext hsuff (r i) (r' i)).1
      ((ha i).trans (ha' i).symm)
  rw [hcl] at e1
  exact (observable_correspondence_option_map_eq (N.responseOf q) (N.traceClass q)
    (fun t t' => observable_correspondence_responseOf_eq_iff hext hsuff t t') o o').2
    (e1.symm.trans e2)

/-- A single-valued relation defines a unique function on its domain. -/
theorem observable_correspondence_unique_fun {α β : Type*} (R : α → β → Prop)
    (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∃! F : {a // ∃ b, R a b} → β, ∀ a b, R a.1 b ↔ F a = b := by
  refine ⟨fun a => Classical.choose a.2, fun a b => ⟨fun h => hR _ _ _
    (Classical.choose_spec a.2) h, fun h => ?_⟩, fun F hF => ?_⟩
  · rw [← h]; exact Classical.choose_spec a.2
  · funext a
    exact hR _ _ _ ((hF a (F a)).2 rfl) (Classical.choose_spec a.2)

/-- The bijection between the covered classes and the response classes that matches the
signatures. -/
theorem observable_correspondence_phi_exists {Q : Type u}
    {A : LanguageAlgebra.{u, v, w, x, y} Q} {N : NaturalTraces.{u, v, w, x, y, z} A}
    (hext : ∀ q (r : N.Trace q), N.external q (N.traceClass q r) = N.response q r)
    (hsuff : N.Sufficient) :
    ∃ φ : ∀ q, N.Covered q ≃ N.ResponseClass q,
      ∀ q (s : N.Covered q), (φ q s).1 = N.external q s.1 := by
  have key : ∀ q (s : N.Covered q), N.external q s.1 ∈ Set.range (N.response q) := by
    rintro q ⟨_, r, rfl⟩
    exact ⟨r, (hext q r).symm⟩
  refine ⟨fun q => Equiv.ofBijective (fun s => (⟨N.external q s.1, key q s⟩ : N.ResponseClass q))
    ⟨fun s s' h => Subtype.ext (hsuff q s.1 s.2 s'.1 s'.2 (congrArg Subtype.val h)), ?_⟩,
    fun q s => rfl⟩
  rintro ⟨c, r, rfl⟩
  exact ⟨⟨N.traceClass q r, r, rfl⟩, Subtype.ext (hext q r)⟩

/-! ### Corollary 748. Distinguishability at nonzero risk -/

/-- Pinsker's inequality for a law `p` dominated by a law `q`: restriction to the points where
`q` does not vanish. -/
theorem pinsker_of_dominated {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : IsLaw p) (hq : IsLaw q) (hd : Dominated p q) :
    2 * (totalVariation p q) ^ 2 ≤ finiteKL p q := by
  classical
  have hsum : ∀ f : W → ℝ, (∀ w, q w = 0 → f w = 0) →
      ∑ w, f w = ∑ w : {w : W // q w ≠ 0}, f w.1 := by
    intro f hf
    calc ∑ w, f w = ∑ w ∈ univ.filter (fun w => q w ≠ 0), f w :=
          (Finset.sum_filter_of_ne (p := fun w => q w ≠ 0)
            (fun w _ hw h0 => hw (hf w h0))).symm
      _ = ∑ w : {w : W // q w ≠ 0}, f w.1 := Finset.sum_subtype _ (fun w => by simp) f
  have hTV : totalVariation p q =
      totalVariation (fun w : {w : W // q w ≠ 0} => p w.1) (fun w => q w.1) := by
    unfold totalVariation
    rw [hsum (fun w => |p w - q w|) (fun w h => by simp [h, hd w h])]
  have hKL : finiteKL p q =
      finiteKL (fun w : {w : W // q w ≠ 0} => p w.1) (fun w => q w.1) := by
    unfold finiteKL
    exact hsum (fun w => q w * InformationTheory.klFun (p w / q w)) (fun w h => by simp [h])
  rw [hTV, hKL]
  refine finite_pinsker _ _ (fun w => hp.nonneg _)
    (fun w => lt_of_le_of_ne (hq.nonneg _) (Ne.symm w.2)) ?_ ?_
  · rw [← hsum p hd, hp.total]
  · rw [← hsum q (fun w h => h), hq.total]

/-- The divergence of finite nonnegative functions is nonnegative. -/
theorem distinguishability_kl_nonneg {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w) : 0 ≤ finiteKL p q :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (hq w) (InformationTheory.klFun_nonneg (div_nonneg (hp w) (hq w)))

/-- The total variation satisfies the triangle inequality. -/
theorem distinguishability_tv_triangle {W : Type*} [Fintype W] (p r q : W → ℝ) :
    totalVariation p q ≤ totalVariation p r + totalVariation r q := by
  unfold totalVariation
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ => abs_sub_le (p w) (r w) (q w)

/-- The total variation is symmetric. -/
theorem distinguishability_tv_symm {W : Type*} [Fintype W] (p q : W → ℝ) :
    totalVariation p q = totalVariation q p := by
  unfold totalVariation
  congr 1
  exact Finset.sum_congr rfl fun w _ => abs_sub_comm _ _

/-- The distance between signatures is symmetric. -/
theorem distinguishability_sd_symm {K : Type u} {W : K → Type v} [∀ k, Fintype (W k)]
    (p q : ∀ k, W k → ℝ) : signatureDistance p q = signatureDistance q p := by
  unfold signatureDistance
  exact iSup_congr fun k => distinguishability_tv_symm _ _

/-- The distance between signatures satisfies the triangle inequality. -/
theorem distinguishability_sd_triangle {K : Type u} {W : K → Type v} [∀ k, Fintype (W k)]
    [Finite K] (p r q : ∀ k, W k → ℝ) :
    signatureDistance p q ≤ signatureDistance p r + signatureDistance r q := by
  unfold signatureDistance
  refine Real.iSup_le (fun k => ?_) (add_nonneg
    (Real.iSup_nonneg fun k => totalVariation_nonneg _ _)
    (Real.iSup_nonneg fun k => totalVariation_nonneg _ _))
  have h1 : totalVariation (p k) (r k) ≤ ⨆ k, totalVariation (p k) (r k) :=
    le_ciSup (f := fun k => totalVariation (p k) (r k)) (Set.finite_range _).bddAbove k
  have h2 : totalVariation (r k) (q k) ≤ ⨆ k, totalVariation (r k) (q k) :=
    le_ciSup (f := fun k => totalVariation (r k) (q k)) (Set.finite_range _).bddAbove k
  exact (distinguishability_tv_triangle (p k) (r k) (q k)).trans (add_le_add h1 h2)

/-- A use of weight at least `μmin` has divergence at most `Δ / μmin`. -/
theorem distinguishability_kl_le {D : DiagnosticDomain.{z, z}} {μmin : ℝ} (hμ : 0 < μmin)
    (d : D.Use) (hd : μmin ≤ D.weight d) :
    finiteKL (D.P d) (D.Q d) ≤ D.excessRisk / μmin := by
  have hkl := distinguishability_kl_nonneg (D.law_P d).nonneg (D.law_Q d).nonneg
  have hsingle : D.weight d * finiteKL (D.P d) (D.Q d) ≤ D.excessRisk :=
    Finset.single_le_sum (f := fun d => D.weight d * finiteKL (D.P d) (D.Q d))
      (fun d _ => mul_nonneg (D.weight_pos d).le
        (distinguishability_kl_nonneg (D.law_P d).nonneg (D.law_Q d).nonneg))
      (mem_univ d)
  rw [le_div_iff₀ hμ]
  have := mul_le_mul_of_nonneg_right hd hkl
  linarith [mul_comm (finiteKL (D.P d) (D.Q d)) μmin]

/-- The total variation on each probe is at most `√(Δ / (2 μmin))`. -/
theorem distinguishability_tv_bound {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    {μmin : ℝ} (hμ : 0 < μmin) (hchecked : N.CheckedBy D μmin) (q : Q) (r : N.Trace q)
    (k : N.Probe q) :
    totalVariation (N.external q (N.traceClass q r) k) (N.response q r k) ≤
      Real.sqrt (D.excessRisk / (2 * μmin)) := by
  obtain ⟨hdom, d, hw, hle⟩ := hchecked q r k
  have h1 := pinsker_of_dominated (N.law_external q _ k) (N.law_response q r k) hdom
  have h2 := distinguishability_kl_le hμ d hw
  have h3 : totalVariation (N.external q (N.traceClass q r) k) (N.response q r k) ^ 2 ≤
      D.excessRisk / (2 * μmin) := by
    have : D.excessRisk / (2 * μmin) = D.excessRisk / μmin / 2 := by
      rw [div_div, mul_comm]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

/-- Item 1: the distance between the signature of the target class and the response. -/
theorem distinguishability_item1 {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    {μmin : ℝ} (hμ : 0 < μmin) (hchecked : N.CheckedBy D μmin) (q : Q) (r : N.Trace q) :
    signatureDistance (N.external q (N.traceClass q r)) (N.response q r) ≤
      Real.sqrt (D.excessRisk / (2 * μmin)) :=
  Real.iSup_le (fun k => distinguishability_tv_bound N D hμ hchecked q r k)
    (Real.sqrt_nonneg _)

/-- Item 2: every other covered class is strictly farther from the response. -/
theorem distinguishability_item2 {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    {μmin γ : ℝ} (hμ : 0 < μmin) (hγ : 0 < γ)
    (hgap : ∀ q, ∀ s ∈ N.Covered q, ∀ s' ∈ N.Covered q, s ≠ s' →
      γ ≤ signatureDistance (N.external q s) (N.external q s'))
    (hchecked : N.CheckedBy D μmin) (hrisk : D.excessRisk < μmin * γ ^ 2 / 2)
    (q : Q) (r : N.Trace q) (s : A.SemClass q) (hs : s ∈ N.Covered q)
    (hne : s ≠ N.traceClass q r) :
    signatureDistance (N.external q (N.traceClass q r)) (N.response q r) <
      signatureDistance (N.external q s) (N.response q r) := by
  have h1 := distinguishability_item1 N D hμ hchecked q r
  have hδ : Real.sqrt (D.excessRisk / (2 * μmin)) < γ / 2 := by
    rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
    have : (γ / 2) ^ 2 * (2 * μmin) = μmin * γ ^ 2 / 2 := by ring
    rw [this]
    exact hrisk
  have hg := hgap q s hs (N.traceClass q r) (Set.mem_range_self r) hne
  have tri := distinguishability_sd_triangle (N.external q s) (N.response q r)
    (N.external q (N.traceClass q r))
  have sym := distinguishability_sd_symm (N.response q r) (N.external q (N.traceClass q r))
  linarith

/-- Under the gap condition the nearest class is the class of the trace. -/
theorem distinguishability_near_eq {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (N : NaturalTraces.{u, v, w, x, y, z} A) (D : DiagnosticDomain.{z, z})
    {μmin γ : ℝ} (hμ : 0 < μmin) (hγ : 0 < γ)
    (hgap : ∀ q, ∀ s ∈ N.Covered q, ∀ s' ∈ N.Covered q, s ≠ s' →
      γ ≤ signatureDistance (N.external q s) (N.external q s'))
    (hchecked : N.CheckedBy D μmin) (hrisk : D.excessRisk < μmin * γ ^ 2 / 2)
    (near : ∀ q, N.Trace q → A.SemClass q)
    (hn : ∀ q r, near q r ∈ N.Covered q ∧ ∀ s ∈ N.Covered q,
      signatureDistance (N.external q (near q r)) (N.response q r) ≤
        signatureDistance (N.external q s) (N.response q r)) :
    near = N.traceClass := by
  funext q r
  by_contra hne
  have hlt := distinguishability_item2 N D hμ hγ hgap hchecked hrisk q r (near q r)
    (hn q r).1 hne
  have hle := (hn q r).2 (N.traceClass q r) (Set.mem_range_self r)
  exact absurd hlt (not_lt.2 hle)

/-- An execution computes the quotient operation on the classes of the traces. -/
theorem distinguishability_run_class {Q : Type u}
    {A : LanguageAlgebra.{u, v, w, x, y} Q} {N : NaturalTraces.{u, v, w, x, y, z} A}
    (E : N.Executions) (hundef : E.CorrectUndefined) {q : Q} (f : A.sem.Op q)
    (r : ∀ i, N.Trace (A.sem.arg f i)) (o : Option (N.Trace q)) (h : E.Run f r o) :
    A.quotientOp f (fun i => N.traceClass _ (r i)) = o.map (N.traceClass q) := by
  cases o with
  | none => exact hundef f r h
  | some t =>
    have h1 := A.compositional f (fun i => N.parse _ (r i)) (N.parse q t) (E.composed f r t h)
    have h2 := A.quotientOp_classOf f (fun i => A.content _ (N.parse _ (r i)))
    rw [h1] at h2
    exact h2

end
end LTIntRelease.LTInt.Ch8
