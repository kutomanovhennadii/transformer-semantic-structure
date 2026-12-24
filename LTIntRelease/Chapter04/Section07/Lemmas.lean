/- Auxiliary lemmas for the proofs of Section 4.7 of the paper. They are not statements of the paper;
the statements are in `Section07.lean`. -/
import LTIntRelease.Chapter04.Section07.Definitions
import LTIntRelease.Chapter04.Section01.Definitions
import LTIntRelease.Chapter01.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch4
open LTIntRelease.LTInt.P03
open LTIntRelease.LTabs.A03 (rowScore rowValue)
noncomputable section

/-! ### The overlap graph and its components (Theorem 431, Lemma 433, Corollary 434) -/

section Graph
variable {A Y : Type*}

theorem overlap_reachable (U : A → Set Y) {a b : A} (h : Suffix.overlap U a b) :
    (overlapGraph U).Reachable a b := by
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨hab, h⟩

theorem reachable_iff_eqvGen (U : A → Set Y) (a b : A) :
    (overlapGraph U).Reachable a b ↔ Relation.EqvGen (Suffix.overlap U) a b := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc.2)
  · intro h
    induction h with
    | rel a b h => exact overlap_reachable U h
    | refl a => exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem reads_iff_reachable {H : Type*} (U : A → Set Y) (f : A → H) :
    Suffix.Reads U f ↔ ∀ a b, (overlapGraph U).Reachable a b → f a = f b := by
  rw [Suffix.component_iff]
  constructor
  · intro h a b hab
    exact h a b (Quotient.sound ((reachable_iff_eqvGen U a b).1 hab))
  · intro h a b e
    exact h a b ((reachable_iff_eqvGen U a b).2 (Quotient.exact e))

theorem recoverable_eq (U : A → Set Y) :
    recoverable U = fiberSpace (overlapGraph U).connectedComponentMk := by
  ext f
  change Suffix.Reads U f ↔ ∀ a b, (overlapGraph U).connectedComponentMk a =
    (overlapGraph U).connectedComponentMk b → f a = f b
  rw [reads_iff_reachable]
  simp only [SimpleGraph.ConnectedComponent.eq]

theorem const_mem_recoverable (U : A → Set Y) :
    Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)} ≤ recoverable U := by
  rw [Submodule.span_le]
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst hf
  exact ⟨fun _ => 1, fun _ _ _ => rfl⟩

end Graph

/-! ### The common factor (Lemma 432) -/

section Common

theorem common_ker {D A Y : Type*} (ι : D → A) (hs : Function.Surjective ι) (ρ : D → Y)
    (U : A → Set Y) (hU : ∀ a y, y ∈ U a ↔ ∃ d, ι d = a ∧ ρ d = y) :
    eqRel (fun d => (overlapGraph U).connectedComponentMk (ι d)) = eqRel ι ⊔ eqRel ρ := by
  set S := eqRel ι ⊔ eqRel ρ with hS
  have hι' : ∀ x y, ι x = ι y → S.r x y := fun x y e =>
    (le_sup_left : eqRel ι ≤ S) (show (eqRel ι).r x y from e)
  have hρ' : ∀ x y, ρ x = ρ y → S.r x y := fun x y e =>
    (le_sup_right : eqRel ρ ≤ S) (show (eqRel ρ).r x y from e)
  apply le_antisymm
  · intro d d' h
    have hr : (overlapGraph U).Reachable (ι d) (ι d') := SimpleGraph.ConnectedComponent.eq.1 h
    have key : ∀ a b, Relation.EqvGen (Suffix.overlap U) a b →
        ∀ x y, ι x = a → ι y = b → S.r x y := by
      intro a b hab
      induction hab with
      | rel a b hov =>
        intro x y hx hy
        obtain ⟨z, hza, hzb⟩ := hov
        obtain ⟨d1, e1, f1⟩ := (hU a z).1 hza
        obtain ⟨d2, e2, f2⟩ := (hU b z).1 hzb
        exact S.trans' (hι' x d1 (hx.trans e1.symm))
          (S.trans' (hρ' d1 d2 (f1.trans f2.symm)) (hι' d2 y (e2.trans hy.symm)))
      | refl a =>
        intro x y hx hy
        exact hι' x y (hx.trans hy.symm)
      | symm a b _ ih =>
        intro x y hx hy
        exact S.symm' (ih y x hy hx)
      | trans a b c _ _ ih1 ih2 =>
        intro x y hx hy
        obtain ⟨w, hw⟩ := hs b
        exact S.trans' (ih1 x w hx hw) (ih2 w y hw hy)
    exact key _ _ ((reachable_iff_eqvGen U _ _).1 hr) d d' rfl rfl
  · refine sup_le ?_ ?_
    · intro x y e
      exact congrArg _ (show ι x = ι y from e)
    · intro x y e
      have e' : ρ x = ρ y := e
      exact SimpleGraph.ConnectedComponent.eq.2 (overlap_reachable U
        ⟨ρ x, (hU _ _).2 ⟨x, rfl, rfl⟩, (hU _ _).2 ⟨y, rfl, e'.symm⟩⟩)

end Common

/-! ### Dimensions (Corollary 434) -/

section Dimension

theorem finrank_comap_subtype {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V P : Submodule K M) :
    Module.finrank K (P.comap V.subtype) = Module.finrank K (V ⊓ P : Submodule K M) := by
  have h1 : (V ⊓ P).comap V.subtype = P.comap V.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [← h1]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq

theorem finrank_map_mkQ {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (W c : Submodule K M) :
    Module.finrank K (W.map c.mkQ) + Module.finrank K (W ⊓ c : Submodule K M) =
      Module.finrank K W := by
  have h := (c.mkQ ∘ₗ W.subtype).finrank_range_add_finrank_ker
  have hr : LinearMap.range (c.mkQ ∘ₗ W.subtype) = W.map c.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : LinearMap.ker (c.mkQ ∘ₗ W.subtype) = c.comap W.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [hr, hk, finrank_comap_subtype] at h
  exact h

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem edgeMatrix_mulVec {E : Type*} (s t : E → A) (f : A → ℝ) (e : E) :
    (edgeMatrix s t).mulVec f e = f (t e) - f (s e) := by
  simp [Matrix.mulVec, dotProduct, edgeMatrix, sub_mul, Finset.sum_sub_distrib]

theorem basisMatrix_mulVec {ι : Type*} [Fintype ι] (V : Submodule ℝ (A → ℝ)) (b : Basis ι ℝ V)
    (c : ι → ℝ) : (basisMatrix V b).mulVec c = V.subtype (b.equivFun.symm c) := by
  funext a
  rw [Basis.equivFun_symm_apply]
  simp [Matrix.mulVec, dotProduct, basisMatrix, mul_comm]

theorem rank_edge_basis {ι E : Type*} [Fintype ι] [Fintype E] (V : Submodule ℝ (A → ℝ))
    (b : Basis ι ℝ V) (s t : E → A) :
    (edgeMatrix s t * basisMatrix V b).rank =
      Module.finrank ℝ (LinearMap.range ((edgeMatrix s t).mulVecLin ∘ₗ V.subtype)) := by
  have hB : (basisMatrix V b).mulVecLin =
      V.subtype ∘ₗ (b.equivFun.symm : (ι → ℝ) →ₗ[ℝ] V) :=
    LinearMap.ext fun c => basisMatrix_mulVec V b c
  rw [Matrix.rank, Matrix.mulVecLin_mul, hB, ← LinearMap.comp_assoc,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

theorem ker_edge {Y E : Type*} [Fintype E] (U : A → Set Y) (V : Submodule ℝ (A → ℝ))
    (s t : E → A) (hst : ∀ e, (overlapGraph U).Adj (s e) (t e))
    (hone : ∀ a c, (overlapGraph U).Adj a c → ∃! e, (s e = a ∧ t e = c) ∨ (s e = c ∧ t e = a)) :
    LinearMap.ker ((edgeMatrix s t).mulVecLin ∘ₗ V.subtype) = (recoverable U).comap V.subtype := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply,
    Submodule.mem_comap, Submodule.subtype_apply]
  change (edgeMatrix s t).mulVec (f : A → ℝ) = 0 ↔ Suffix.Reads U (f : A → ℝ)
  rw [Suffix.decode_iff]
  constructor
  · intro h a c hac
    by_cases hc : a = c
    · rw [hc]
    · obtain ⟨e, he, -⟩ := hone a c ⟨hc, hac⟩
      have h0 := congrFun h e
      rw [edgeMatrix_mulVec, Pi.zero_apply] at h0
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        linarith
      · rw [← h1, ← h2]
        linarith
  · intro h
    funext e
    rw [edgeMatrix_mulVec]
    have := h _ _ (hst e).2
    simp [this]

end Dimension

/-! ### Maximum number of messages (Proposition 437) and refinement (Proposition 440) -/

section Messages
variable {A Y : Type*}

theorem separate_iff_indep (U : A → Set Y) (S : Finset A) :
    Suffix.Separate U S ↔ (overlapGraph U).IsIndepSet (S : Set A) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h a ha b hb hab hadj
    exact hab (h a ha b hb hadj.2)
  · intro h a ha b hb hov
    by_contra hab
    exact h ha hb hab ⟨hab, hov⟩

theorem maxMessages_isGreatest [Finite A] (G : SimpleGraph A) (F : Set (Finset A)) (hF : ∅ ∈ F) :
    IsGreatest {n | ∃ S ∈ F, G.IsIndepSet (S : Set A) ∧ S.card = n} (maxMessages G F) := by
  classical
  haveI := Fintype.ofFinite A
  have hne : {n | ∃ S ∈ F, G.IsIndepSet (S : Set A) ∧ S.card = n}.Nonempty :=
    ⟨0, ∅, hF, by simp [SimpleGraph.isIndepSet_iff], rfl⟩
  have hbdd : BddAbove {n | ∃ S ∈ F, G.IsIndepSet (S : Set A) ∧ S.card = n} :=
    ⟨Fintype.card A, by
      rintro n ⟨S, -, -, rfl⟩
      exact Finset.card_le_univ S⟩
  exact ⟨Nat.sSup_mem hne hbdd, fun n hn => le_csSup hbdd hn⟩

theorem card_components_le [Finite A] {G G' : SimpleGraph A} (h : G ≤ G') :
    Nat.card G'.ConnectedComponent ≤ Nat.card G.ConnectedComponent := by
  let φ : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE h)
  have hφ : Function.Surjective φ := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h a => exact ⟨G.connectedComponentMk a, rfl⟩
  exact Nat.card_le_card_of_surjective φ hφ

theorem maxMessages_mono [Finite A] {G G' : SimpleGraph A} (h : G ≤ G') (F : Set (Finset A)) :
    maxMessages G' F ≤ maxMessages G F := by
  classical
  haveI := Fintype.ofFinite A
  have hbdd : BddAbove {n | ∃ S ∈ F, G.IsIndepSet (S : Set A) ∧ S.card = n} :=
    ⟨Fintype.card A, by
      rintro n ⟨S, -, -, rfl⟩
      exact Finset.card_le_univ S⟩
  by_cases hne : {n | ∃ S ∈ F, G'.IsIndepSet (S : Set A) ∧ S.card = n}.Nonempty
  · refine csSup_le_csSup hbdd hne ?_
    rintro n ⟨S, hS, hind, rfl⟩
    refine ⟨S, hS, ?_, rfl⟩
    intro a ha b hb hab hadj
    exact hind ha hb hab (h hadj)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold maxMessages
    rw [hne, csSup_empty]
    exact bot_le

end Messages

section Refinement
variable {X A Y Y' : Type*}

theorem overlap_mono {U : A → Set Y} {U' : A → Set Y'} (φ : Y' → Y)
    (hφ : ∀ a, ∀ y' ∈ U' a, φ y' ∈ U a) (a b : A)
    (h : Suffix.overlap U' a b) : Suffix.overlap U a b := by
  obtain ⟨y, hy1, hy2⟩ := h
  exact ⟨φ y, hφ a y hy1, hφ b y hy2⟩

theorem graph_le {U : A → Set Y} {U' : A → Set Y'} (φ : Y' → Y)
    (hφ : ∀ a, ∀ y' ∈ U' a, φ y' ∈ U a) :
    overlapGraph U' ≤ overlapGraph U :=
  fun a b h => ⟨h.1, overlap_mono φ hφ a b h.2⟩

end Refinement

/-! ### Closed balls in a convex set (Proposition 440) -/

section Balls
variable {X A E : Type*} [Finite X] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem overlap_iff_dist (I : X → A) (hI : Function.Surjective I) (R : X → E) (C : Set E)
    (hC : Convex ℝ C) (hRC : ∀ x, R x ∈ C) {η : ℝ} (a b : A) :
    Suffix.overlap (Suffix.support I (fun x => Metric.closedBall (R x) η ∩ C)) a b ↔
      labelDistance I R a b ≤ 2 * η := by
  have hbdd : BddBelow (Set.range fun p : {p : X × X // I p.1 = a ∧ I p.2 = b} =>
      ‖R p.1.1 - R p.1.2‖) := ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨y, ⟨x1, h1, hy1, -⟩, ⟨x2, h2, hy2, -⟩⟩
    have hle : labelDistance I R a b ≤ ‖R x1 - R x2‖ := ciInf_le hbdd ⟨(x1, x2), h1, h2⟩
    refine hle.trans ?_
    have e1 : dist y (R x1) ≤ η := hy1
    have e2 : dist y (R x2) ≤ η := hy2
    calc ‖R x1 - R x2‖ = dist (R x1) (R x2) := (dist_eq_norm _ _).symm
      _ ≤ dist (R x1) y + dist y (R x2) := dist_triangle _ _ _
      _ ≤ 2 * η := by rw [dist_comm (R x1) y]; linarith
  · intro h
    obtain ⟨x1, hx1⟩ := hI a
    obtain ⟨x2, hx2⟩ := hI b
    haveI : Nonempty {p : X × X // I p.1 = a ∧ I p.2 = b} := ⟨⟨(x1, x2), hx1, hx2⟩⟩
    haveI : Finite {p : X × X // I p.1 = a ∧ I p.2 = b} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite
      (f := fun p : {p : X × X // I p.1 = a ∧ I p.2 = b} => ‖R p.1.1 - R p.1.2‖)
    have hd : ‖R p.1.1 - R p.1.2‖ ≤ 2 * η := by
      have : labelDistance I R a b = ‖R p.1.1 - R p.1.2‖ := hp.symm
      rw [← this]
      exact h
    have hm : (1 / 2 : ℝ) • R p.1.1 + (1 / 2 : ℝ) • R p.1.2 ∈ C :=
      hC (hRC _) (hRC _) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨(1 / 2 : ℝ) • R p.1.1 + (1 / 2 : ℝ) • R p.1.2, ⟨p.1.1, p.2.1, ?_, hm⟩,
      ⟨p.1.2, p.2.2, ?_, hm⟩⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have e : (1 / 2 : ℝ) • R p.1.1 + (1 / 2 : ℝ) • R p.1.2 - R p.1.1 =
          (1 / 2 : ℝ) • (R p.1.2 - R p.1.1) := by module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        norm_sub_rev]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have e : (1 / 2 : ℝ) • R p.1.1 + (1 / 2 : ℝ) • R p.1.2 - R p.1.2 =
          (1 / 2 : ℝ) • (R p.1.1 - R p.1.2) := by module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith

end Balls

/-! ### The graph on three labels (Proposition 442) -/

section Threshold

theorem card_components_one {A : Type*} [Nonempty A] (G : SimpleGraph A)
    (h : ∀ a b, G.Reachable a b) : Nat.card G.ConnectedComponent = 1 := by
  haveI : Subsingleton G.ConnectedComponent :=
    ⟨fun c d => SimpleGraph.ConnectedComponent.ind₂
      (fun v w => SimpleGraph.ConnectedComponent.eq.2 (h v w)) c d⟩
  haveI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary A)⟩
  exact Nat.card_unique

theorem threshold_graph {A : Type*} (e : A ≃ Fin 3) (G : SimpleGraph A) (θ : ℝ)
    (hadj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ |((e a : ℕ) : ℝ) - ((e b : ℕ) : ℝ)| ≤ θ) :
    (θ < 1 → Nat.card G.ConnectedComponent = 3 ∧ maxMessages G Set.univ = 3) ∧
    (1 ≤ θ → θ < 2 → Nat.card G.ConnectedComponent = 1 ∧ maxMessages G Set.univ = 2) ∧
    (2 ≤ θ → Nat.card G.ConnectedComponent = 1 ∧ maxMessages G Set.univ = 1) := by
  classical
  haveI : Fintype A := Fintype.ofEquiv (Fin 3) e.symm
  haveI : Nonempty A := ⟨e.symm 0⟩
  have hcard : Fintype.card A = 3 := by rw [Fintype.card_congr e]; simp
  have hmax := maxMessages_isGreatest G Set.univ (Set.mem_univ _)
  have hcardS : ∀ S : Finset A, S.card ≤ 3 := fun S => hcard ▸ Finset.card_le_univ S
  have hd : ∀ a b, a ≠ b → (1 : ℝ) ≤ |((e a : ℕ) : ℝ) - ((e b : ℕ) : ℝ)| := by
    intro a b hab
    have hne : (e a : ℕ) ≠ (e b : ℕ) := fun h => hab (e.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((e a : ℕ) : ℝ) + 1 ≤ ((e b : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : ((e b : ℕ) : ℝ) + 1 ≤ ((e a : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hle : ∀ a b, |((e a : ℕ) : ℝ) - ((e b : ℕ) : ℝ)| ≤ 2 := by
    intro a b
    have ha : ((e a : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (e a).isLt
    have hb : ((e b : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (e b).isLt
    rw [abs_le]
    constructor <;>
      linarith [Nat.cast_nonneg (α := ℝ) (e a : ℕ), Nat.cast_nonneg (α := ℝ) (e b : ℕ)]
  have hv : ∀ i j : Fin 3, |((e (e.symm i) : ℕ) : ℝ) - ((e (e.symm j) : ℕ) : ℝ)| =
      |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    intro i j
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro hθ
    have hbot : G = ⊥ := by
      ext a b
      simp only [SimpleGraph.bot_adj, iff_false]
      intro h
      obtain ⟨hab, hdist⟩ := (hadj a b).1 h
      linarith [hd a b hab]
    have hinj : Function.Injective G.connectedComponentMk := by
      intro a b h
      have := SimpleGraph.ConnectedComponent.eq.1 h
      rw [hbot, SimpleGraph.reachable_bot] at this
      exact this
    have hsurj : Function.Surjective G.connectedComponentMk := fun c => by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h a => exact ⟨a, rfl⟩
    have hA : Nat.card A = 3 := by rw [Nat.card_congr e]; simp
    refine ⟨(Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm.trans hA, ?_⟩
    refine hmax.unique ⟨⟨Finset.univ, Set.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro a _ b _ hab h
      rw [hbot] at h
      exact h
    · rw [Finset.card_univ, hcard]
    · rintro n ⟨S, -, -, rfl⟩
      exact hcardS S
  · intro h1 h2
    have a01 : G.Adj (e.symm 0) (e.symm 1) :=
      (hadj _ _).2 ⟨e.symm.injective.ne (by decide), by rw [hv]; norm_num <;> linarith⟩
    have a12 : G.Adj (e.symm 1) (e.symm 2) :=
      (hadj _ _).2 ⟨e.symm.injective.ne (by decide), by rw [hv]; norm_num <;> linarith⟩
    have n02 : ¬ G.Adj (e.symm 0) (e.symm 2) := fun h => by
      have := ((hadj _ _).1 h).2
      rw [hv] at this
      norm_num at this <;> linarith
    have hall : ∀ c : Fin 3, G.Reachable (e.symm c) (e.symm 0) := by
      intro c
      fin_cases c
      · exact SimpleGraph.Reachable.refl _
      · exact a01.symm.reachable
      · exact a12.symm.reachable.trans a01.symm.reachable
    have hconn : ∀ a b, G.Reachable a b := by
      intro a b
      have ha := hall (e a)
      have hb := hall (e b)
      simp only [Equiv.symm_apply_apply] at ha hb
      exact ha.trans hb.symm
    refine ⟨card_components_one G hconn, ?_⟩
    refine hmax.unique ⟨⟨{e.symm 0, e.symm 2}, Set.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hab h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact n02 h
      · exact n02 h.symm
      · exact hab rfl
    · exact Finset.card_pair (e.symm.injective.ne (by decide))
    · rintro n ⟨S, -, hS, rfl⟩
      by_contra hlt
      push_neg at hlt
      have hS3 : S = Finset.univ := Finset.eq_univ_of_card S (by have := hcardS S; omega)
      have m0 : e.symm 0 ∈ (S : Set A) := by rw [hS3]; simp
      have m1 : e.symm 1 ∈ (S : Set A) := by rw [hS3]; simp
      exact hS m0 m1 (e.symm.injective.ne (by decide)) a01
  · intro h2
    have hall : ∀ a b, a ≠ b → G.Adj a b := fun a b hab =>
      (hadj a b).2 ⟨hab, (hle a b).trans h2⟩
    have hconn : ∀ a b, G.Reachable a b := fun a b => by
      by_cases hab : a = b
      · subst hab
        exact SimpleGraph.Reachable.refl _
      · exact (hall a b hab).reachable
    refine ⟨card_components_one G hconn, ?_⟩
    refine hmax.unique ⟨⟨{e.symm 0}, Set.mem_univ _, ?_, by simp⟩, ?_⟩
    · intro a ha b hb hab h
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    · rintro n ⟨S, -, hS, rfl⟩
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      by_contra hab
      exact hS ha hb hab (hall a b hab)

end Threshold

/-! ### The transformer of the proof of Proposition 442 -/

section Transformer

/-- The sign `2t - 1` of a binary token. -/
def sgn (t : Bool) : ℝ := if t then 1 else -1

theorem sgn_sq (t : Bool) : sgn t ^ 2 = 1 := by
  cases t <;> simp [sgn]

/-- The transformer of the proof of Proposition 442: the embeddings `(2t - 1, 0)`, the first block with
zero updates, the second block with one head with zero queries and keys, the value matrix
`diag(√(3/2), 0)` and the output matrix `(v, w) ↦ (0, v)`, zero fully connected parts, all the additive
constants equal to one, and the output matrix with the logits `ℓ₀ = 0`, `ℓ₁ = √2 · log 3 · (second
coordinate)`. -/
def T0 : TwoBlockTransformer 1 2 where
  embed t := ![sgn t, 0]
  block₁ := ⟨fun _ => 1, fun _ => 0, ⟨0, 0, 0, 0, 0⟩, fun _ => 0⟩
  block₂ := ⟨fun _ => 1, fun _ => 0,
    ⟨0, 0, !![Real.sqrt (3 / 2), 0; 0, 0], !![0, 0; 1, 0], 0⟩, fun _ => 0⟩
  eps₁ := 1
  eps₂ := 1
  epsF := 1
  unembed := !![0, 0; 0, Real.sqrt 2 * Real.log 3]
  eps₁_pos := one_pos
  eps₂_pos := one_pos
  epsF_pos := one_pos

theorem boundary_T0 {n : ℕ} (a : Fin n → Bool) : T0.boundary a = fun j => T0.embed (a j) := by
  funext j
  simp [TwoBlockTransformer.boundary, Ch1.PreNormBlock.output,
    Ch1.PreNormBlock.afterAttention, T0]

theorem rms_embed (t : Bool) :
    Ch1.rmsNorm T0.eps₂ (fun _ => 1) (fun _ => 0) (![sgn t, 0] : Fin 2 → ℝ) =
      ![sgn t / Real.sqrt (3 / 2), 0] := by
  funext k
  fin_cases k <;> simp [Ch1.rmsNorm, Ch1.normMap, Fin.sum_univ_two, sgn_sq, T0] <;> norm_num

theorem second_T0 (a : Fin 2 → Bool) :
    T0.secondOutput a (Fin.last 1) = ![sgn (a 1), (sgn (a 0) + sgn (a 1)) / 2] := by
  have hscore : ∀ j, rowScore (T0.block₂.positionHead T0.eps₂ 2 (fun i => Finset.Iic i))
      (fun j => T0.embed (a j)) () (Fin.last 1) j = 0 := by
    intro j
    simp [rowScore, Ch1.PreNormBlock.positionHead, T0]
  have h32 : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hvalue : ∀ j, rowValue (T0.block₂.positionHead T0.eps₂ 2 (fun i => Finset.Iic i))
      (fun j => T0.embed (a j)) () (Fin.last 1) j = T0.embed (a j) := by
    intro j
    show (!![Real.sqrt (3 / 2), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      (Ch1.rmsNorm T0.eps₂ (fun _ => 1) (fun _ => 0) (![sgn (a j), 0] : Fin 2 → ℝ)) =
        ![sgn (a j), 0]
    rw [rms_embed]
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> (try field_simp) <;>
      (try ring)
  have hagg : Ch1.aggregate (Ch1.softmaxNormalizer (Finset.Iic (Fin.last 1) : Finset (Fin 2)))
      (fun j => rowScore (T0.block₂.positionHead T0.eps₂ 2 (fun i => Finset.Iic i))
        (fun j => T0.embed (a j)) () (Fin.last 1) j)
      (fun j => rowValue (T0.block₂.positionHead T0.eps₂ 2 (fun i => Finset.Iic i))
        (fun j => T0.embed (a j)) () (Fin.last 1) j) =
      ![(sgn (a 0) + sgn (a 1)) / 2, 0] := by
    have hs : (fun j : Finset.Iic (Fin.last 1) => rowScore
        (T0.block₂.positionHead T0.eps₂ 2 (fun i => Finset.Iic i))
        (fun j => T0.embed (a j)) () (Fin.last 1) j) = fun _ => 0 := funext fun j => hscore j
    have hv : (fun j : Finset.Iic (Fin.last 1) => rowValue
        (T0.block₂.positionHead T0.eps₂ 2 (fun i => Finset.Iic i))
        (fun j => T0.embed (a j)) () (Fin.last 1) j) =
        fun j : Finset.Iic (Fin.last 1) => T0.embed (a j) :=
      funext fun j => hvalue j
    rw [hs, hv]
    unfold Ch1.aggregate Ch1.weightedSum
    simp only [Ch1.constant_row _ _ (Ch1.softmaxNormalizer_symmetric _) 0]
    rw [Finset.sum_coe_sort (Finset.Iic (Fin.last 1))
      (fun j => (1 / ((Finset.Iic (Fin.last 1) : Finset (Fin 2)).card : ℝ)) • T0.embed (a j))]
    have hI : (Finset.Iic (Fin.last 1) : Finset (Fin 2)) = Finset.univ := by decide
    rw [hI, Finset.card_univ, Fin.sum_univ_two]
    funext k
    fin_cases k <;> simp [T0] <;> ring
  have hl : Fin.last 1 = (1 : Fin 2) := rfl
  have hO : ∀ x : ℝ, T0.block₂.head.O.mulVec ![x, 0] = ![0, x] := by
    intro x
    funext k
    fin_cases k <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> simp [T0]
  unfold TwoBlockTransformer.secondOutput Ch1.PreNormBlock.output Ch1.PreNormBlock.afterAttention
  rw [boundary_T0]
  beta_reduce
  rw [hagg, hO]
  funext k
  fin_cases k <;> simp [T0, hl]

theorem ones_eq (a : Fin 2 → Bool) :
    ones a = (if a 0 = true then 1 else 0) + (if a 1 = true then 1 else 0) := by
  rw [ones, Finset.card_filter, Fin.sum_univ_two]

/-- The point of the binary simplex with the probability `(1 + k) / 4` of the token 1. -/
def pt (k : ℕ) : Fin 2 → ℝ := ![1 - (1 + (k : ℝ)) / 4, (1 + (k : ℝ)) / 4]

theorem logits_state (u h : ℝ) :
    T0.unembed.mulVec (Ch1.rmsNorm T0.epsF (fun _ => 1) (fun _ => 0) (![u, h] : Fin 2 → ℝ)) =
      ![0, Real.sqrt 2 * Real.log 3 * (h / Real.sqrt ((u ^ 2 + h ^ 2) / 2 + 1))] := by
  funext k
  fin_cases k <;> simp [T0, Ch1.rmsNorm, Ch1.normMap, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem logit_key (u h : ℝ) (hu : u ^ 2 = 1) (hh : h = 1 ∨ h = -1 ∨ h = 0) :
    Real.sqrt 2 * Real.log 3 * (h / Real.sqrt ((u ^ 2 + h ^ 2) / 2 + 1)) = h * Real.log 3 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rcases hh with rfl | rfl | rfl
  · rw [hu]
    have : ((1 : ℝ) + 1 ^ 2) / 2 + 1 = 2 := by norm_num
    rw [this]
    field_simp
  · rw [hu]
    have : ((1 : ℝ) + (-1) ^ 2) / 2 + 1 = 2 := by norm_num
    rw [this]
    field_simp
    ring
  · simp

theorem logits_T0 (a : Fin 2 → Bool) :
    T0.logits a (Fin.last 1) = ![0, (sgn (a 0) + sgn (a 1)) / 2 * Real.log 3] := by
  have hh : (sgn (a 0) + sgn (a 1)) / 2 = 1 ∨ (sgn (a 0) + sgn (a 1)) / 2 = -1 ∨
      (sgn (a 0) + sgn (a 1)) / 2 = 0 := by
    cases a 0 <;> cases a 1 <;> norm_num [sgn]
  unfold TwoBlockTransformer.logits
  rw [second_T0, logits_state, logit_key _ _ (sgn_sq (a 1)) hh]

theorem nextToken_T0 (a : Fin 2 → Bool) : T0.nextToken a (Fin.last 1) = pt (ones a) := by
  have hex : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  unfold TwoBlockTransformer.nextToken
  rw [logits_T0, ones_eq]
  funext t
  rcases ha : a 0 <;> rcases hb : a 1 <;> fin_cases t <;>
    norm_num [sgn, pt, Fin.sum_univ_two, hex, Real.exp_neg]

theorem nextToken_mem {q v : ℕ} (T : TwoBlockTransformer q v) {n : ℕ} (a : Fin n → Bool)
    (i : Fin n) : T.nextToken a i ∈ stdSimplex ℝ (Fin 2) := by
  refine ⟨fun t => div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun s _ => (Real.exp_pos _).le), ?_⟩
  unfold TwoBlockTransformer.nextToken
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem norm_pt (k l : ℕ) : ‖pt k - pt l‖ = |(k : ℝ) - l| / 4 := by
  have e0 : (pt k - pt l) 0 = ((l : ℝ) - k) / 4 := by simp [pt]; ring
  have e1 : (pt k - pt l) 1 = ((k : ℝ) - l) / 4 := by simp [pt]; ring
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, e0]
      rw [Real.norm_eq_abs, abs_div, abs_sub_comm]
      norm_num
    · simp only [Fin.mk_one, e1]
      rw [Real.norm_eq_abs, abs_div]
      norm_num
  · have h := norm_le_pi_norm (pt k - pt l) 1
    rw [e1, Real.norm_eq_abs, abs_div] at h
    norm_num at h
    exact h

theorem exists_ones (k : Fin 3) : ∃ x : Fin 2 → Bool, ones x = (k : ℕ) := by
  fin_cases k
  · exact ⟨fun _ => false, by simp [ones_eq]⟩
  · exact ⟨fun j => decide (j = 0), by simp [ones_eq]⟩
  · exact ⟨fun _ => true, by simp [ones_eq]⟩

theorem ones_lt (x : Fin 2 → Bool) : ones x < 3 := by
  rw [ones_eq]
  split_ifs <;> omega

theorem two_messages_T0 (A : Type) (I : (Fin 2 → Fin 2 → ℝ) → A)
    (hdist : ∀ a b : Fin 2 → Bool, I (T0.boundary a) = I (T0.boundary b) ↔ ones a = ones b)
    (hsurj : Function.Surjective (fun a : Fin 2 → Bool => I (T0.boundary a))) (η : ℝ) :
    let G := overlapGraph (Suffix.support (fun a : Fin 2 → Bool => I (T0.boundary a))
      (fun a => Metric.closedBall (T0.nextToken a (Fin.last 1)) η ∩ stdSimplex ℝ (Fin 2)))
    (η < 1 / 8 → Nat.card G.ConnectedComponent = 3 ∧ maxMessages G Set.univ = 3) ∧
    (1 / 8 ≤ η → η < 1 / 4 → Nat.card G.ConnectedComponent = 1 ∧ maxMessages G Set.univ = 2) ∧
    (1 / 4 ≤ η → Nat.card G.ConnectedComponent = 1 ∧ maxMessages G Set.univ = 1) := by
  intro G
  have hsurj' := hsurj
  choose rep hrep using hsurj
  have hrep' : ∀ a, I (T0.boundary (rep a)) = a := hrep
  let n : A → ℕ := fun a => ones (rep a)
  have hn1 : ∀ x : Fin 2 → Bool, ones x = n (I (T0.boundary x)) := fun x =>
    (hdist x (rep (I (T0.boundary x)))).1 (hrep' _).symm
  have hninj : Function.Injective n := by
    intro a b h
    have := (hdist (rep a) (rep b)).2 h
    rw [hrep' a, hrep' b] at this
    exact this
  have hnlt : ∀ a, n a < 3 := fun a => ones_lt (rep a)
  have hnsurj : ∀ k : Fin 3, ∃ a, n a = k := by
    intro k
    obtain ⟨x, hx⟩ := exists_ones k
    exact ⟨I (T0.boundary x), by rw [← hn1, hx]⟩
  let e : A ≃ Fin 3 := Equiv.ofBijective (fun a => ⟨n a, hnlt a⟩)
    ⟨fun a b h => hninj (congrArg Fin.val h), fun k => by
      obtain ⟨a, ha⟩ := hnsurj k
      exact ⟨a, Fin.ext ha⟩⟩
  let R : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun a => T0.nextToken a (Fin.last 1)
  have hRC : ∀ a, R a ∈ stdSimplex ℝ (Fin 2) := fun a => nextToken_mem T0 a _
  have hdistlab : ∀ a b, labelDistance (fun x => I (T0.boundary x)) R a b =
      |(n a : ℝ) - n b| / 4 := by
    intro a b
    haveI : Nonempty {p : (Fin 2 → Bool) × (Fin 2 → Bool) //
        I (T0.boundary p.1) = a ∧ I (T0.boundary p.2) = b} :=
      ⟨⟨(rep a, rep b), hrep' a, hrep' b⟩⟩
    unfold labelDistance
    have hfun : (fun p : {p : (Fin 2 → Bool) × (Fin 2 → Bool) //
        I (T0.boundary p.1) = a ∧ I (T0.boundary p.2) = b} => ‖R p.1.1 - R p.1.2‖) =
        fun _ => |(n a : ℝ) - n b| / 4 := by
      funext p
      show ‖T0.nextToken p.1.1 (Fin.last 1) - T0.nextToken p.1.2 (Fin.last 1)‖ = _
      rw [nextToken_T0, nextToken_T0, norm_pt, hn1 p.1.1, hn1 p.1.2, p.2.1, p.2.2]
    rw [hfun]
    exact ciInf_const
  have hadj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ |((e a : ℕ) : ℝ) - ((e b : ℕ) : ℝ)| ≤ 8 * η := by
    intro a b
    have key := overlap_iff_dist (fun x => I (T0.boundary x)) hsurj' R (stdSimplex ℝ (Fin 2))
      (convex_stdSimplex ℝ (Fin 2)) hRC (η := η) a b
    rw [hdistlab] at key
    refine and_congr Iff.rfl (key.trans ?_)
    show |(n a : ℝ) - n b| / 4 ≤ 2 * η ↔ |(n a : ℝ) - n b| ≤ 8 * η
    constructor <;> intro h <;> linarith
  have hth := threshold_graph e G (8 * η) hadj
  refine ⟨fun h => hth.1 (by linarith), fun h1 h2 => hth.2.1 (by linarith) (by linarith),
    fun h => hth.2.2 (by linarith)⟩

end Transformer

end
end LTIntRelease.LTInt.Ch4
