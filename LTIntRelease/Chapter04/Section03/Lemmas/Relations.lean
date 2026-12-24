/- Helper lemmas of Section 4.3: descent of a relation (355), finite stable refinement (357)
and descent of a finite stochastic kernel (359). -/
import LTIntRelease.Chapter04.Section03.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w

open LTIntRelease.LTabs.A10 (tv tv_triangle tv_le_one)
open LTIntRelease.Literature.ModernCausal.Stochastic (Normalized)

/-! ### Theorem 355 -/

/-- Item 1 of Theorem 355 for one action. -/
theorem step_descent_iff {P P' Q Q' : Type*} (π : P → Q) (hπ : Function.Surjective π)
    (π' : P' → Q') (R : P → P' → Prop) :
    (∃! F : Q → Option Q', (∀ z y, R z y → F (π z) = some (π' y)) ∧
        (∀ z c, F (π z) = some c → ∃ y, R z y ∧ π' y = c)) ↔
      ((∀ z z', π z = π z' →
          {c | ∃ y, R z y ∧ π' y = c} = {c | ∃ y, R z' y ∧ π' y = c}) ∧
        ∀ z, {c | ∃ y, R z y ∧ π' y = c}.encard ≤ 1) := by
  classical
  constructor
  · rintro ⟨F, ⟨h1, h2⟩, -⟩
    refine ⟨fun z z' hzz => ?_, fun z => ?_⟩
    · ext c
      constructor
      · rintro ⟨y, hy, rfl⟩
        have := h1 z y hy
        rw [hzz] at this
        exact h2 z' _ this
      · rintro ⟨y, hy, rfl⟩
        have := h1 z' y hy
        rw [← hzz] at this
        exact h2 z _ this
    · rw [Set.encard_le_one_iff]
      rintro c c' ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
      exact Option.some.inj ((h1 z y hy).symm.trans (h1 z y' hy'))
  · rintro ⟨hB, hE⟩
    have huniq : ∀ s c c', (∃ z, π z = s ∧ ∃ y, R z y ∧ π' y = c) →
        (∃ z, π z = s ∧ ∃ y, R z y ∧ π' y = c') → c = c' := by
      rintro s c c' ⟨z, hz, y, hy, rfl⟩ ⟨z', hz', y', hy', rfl⟩
      have hS := hB z z' (hz.trans hz'.symm)
      have hm : π' y' ∈ {c | ∃ y, R z y ∧ π' y = c} := by
        rw [hS]
        exact ⟨y', hy', rfl⟩
      exact Set.encard_le_one_iff.1 (hE z) _ _ ⟨y, hy, rfl⟩ hm
    have hchar : ∃ F : Q → Option Q', ∀ s c, F s = some c ↔
        ∃ z, π z = s ∧ ∃ y, R z y ∧ π' y = c := by
      refine ⟨fun s => if h : ∃ c, ∃ z, π z = s ∧ ∃ y, R z y ∧ π' y = c then
        some (Classical.choose h) else none, fun s c => ?_⟩
      by_cases h : ∃ c, ∃ z, π z = s ∧ ∃ y, R z y ∧ π' y = c
      · simp only [dif_pos h]
        constructor
        · intro e
          rw [← Option.some.inj e]
          exact Classical.choose_spec h
        · intro hc
          rw [huniq s _ c (Classical.choose_spec h) hc]
      · simp only [dif_neg h]
        constructor
        · intro e
          cases e
        · intro hc
          exact absurd ⟨c, hc⟩ h
    obtain ⟨F, hF⟩ := hchar
    refine ⟨F, ⟨fun z y hy => (hF _ _).2 ⟨z, rfl, y, hy, rfl⟩, fun z c hc => ?_⟩, ?_⟩
    · obtain ⟨z', hz', y, hy, hyc⟩ := (hF _ _).1 hc
      have hm : c ∈ {c | ∃ y, R z' y ∧ π' y = c} := ⟨y, hy, hyc⟩
      rw [hB z' z hz'] at hm
      exact hm
    · rintro G ⟨h1, h2⟩
      funext s
      obtain ⟨z, rfl⟩ := hπ s
      have hG : ∀ c, G (π z) = some c ↔ ∃ z', π z' = π z ∧ ∃ y, R z' y ∧ π' y = c := by
        intro c
        constructor
        · intro e
          obtain ⟨y, hy, hyc⟩ := h2 z c e
          exact ⟨z, rfl, y, hy, hyc⟩
        · rintro ⟨z', hz', y, hy, rfl⟩
          rw [← hz']
          exact h1 z' y hy
      cases hFs : F (π z) with
      | none =>
        cases hGs : G (π z) with
        | none => rfl
        | some c =>
          have := (hF _ c).2 ((hG c).1 hGs)
          rw [hFs] at this
          cases this
      | some c =>
        rw [(hG c).2 ((hF _ c).1 hFs)]

section Paths
variable {ι : Type u} {act : ι → ι → Type v} {X A : ι → Type w}
  (π : ∀ i, X i → A i) (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop)
  (F : ∀ ⦃i j⦄, act i j → A i → Option (A j))

/-- Item 2 of Theorem 355. -/
theorem path_rel_apply
    (hF : ∀ {i j} (a : act i j), ∀ z y, R a z y → F a (π i z) = some (π j y)) :
    ∀ {i k} (p : Path act i k) z y, p.rel R z y → p.apply F (π i z) = some (π k y) := by
  intro i k p
  induction p with
  | nil i =>
    intro z y h
    have : z = y := h
    subst this
    rfl
  | cons a p ih =>
    intro z y h
    obtain ⟨y1, hy1, hrest⟩ := h
    show (F a (π _ z)).bind (p.apply F) = _
    rw [hF a z y1 hy1]
    exact ih y1 y hrest

/-- Item 3 of Theorem 355. -/
theorem path_apply_lift
    (hF : ∀ {i j} (a : act i j), ∀ z c, F a (π i z) = some c → ∃ y, R a z y ∧ π j y = c) :
    ∀ {i k} (p : Path act i k) z c, p.apply F (π i z) = some c → ∃ y, p.rel R z y ∧ π k y = c := by
  intro i k p
  induction p with
  | nil i =>
    intro z c h
    exact ⟨z, rfl, Option.some.inj h⟩
  | cons a p ih =>
    intro z c h
    have h' : (F a (π _ z)).bind (p.apply F) = some c := h
    cases hFz : F a (π _ z) with
    | none =>
      rw [hFz] at h'
      cases h'
    | some c1 =>
      rw [hFz] at h'
      obtain ⟨y1, hy1, rfl⟩ := hF a z c1 hFz
      obtain ⟨y, hy, hyc⟩ := ih y1 c h'
      exact ⟨y, ⟨y1, hy1, hy⟩, hyc⟩

end Paths

/-! ### Proposition 357 -/

section Refinement
variable {ι : Type u} {act : ι → ι → Type v} {X : ι → Type w}
  (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop)

theorem refineStep_le (T : ∀ i, Setoid (X i)) (i : ι) : refineStep R T i ≤ T i :=
  fun _ _ h => (h : refineRel R T i _ _).1

theorem successorClasses_map {E E' : ∀ i, Setoid (X i)} (h : ∀ i, E i ≤ E' i) {i j : ι}
    (a : act i j) (z : X i) :
    successorClasses R E' a z =
      Quotient.map' id (fun _ _ hab => h j hab) '' successorClasses R E a z := by
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Quotient.mk (E j) y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem refineStep_mono {E E' : ∀ i, Setoid (X i)} (h : ∀ i, E i ≤ E' i) (i : ι) :
    refineStep R E i ≤ refineStep R E' i := by
  intro z z' hz
  have hz' : refineRel R E i z z' := hz
  show refineRel R E' i z z'
  refine ⟨h i hz'.1, fun j a => ?_⟩
  rw [successorClasses_map R h a z, successorClasses_map R h a z', hz'.2 j a]

theorem quotMk_surjective (T : ∀ i, Setoid (X i)) :
    Function.Surjective (fun p : Σ i, X i =>
      (⟨p.1, Quotient.mk (T p.1) p.2⟩ : Σ i, Quotient (T i))) := by
  rintro ⟨i, c⟩
  induction c using Quotient.inductionOn with
  | _ x => exact ⟨⟨i, x⟩, rfl⟩

theorem card_quot_le [Finite (Σ i, X i)] (T : ∀ i, Setoid (X i)) :
    Nat.card (Σ i, Quotient (T i)) ≤ Nat.card (Σ i, X i) :=
  Nat.card_le_card_of_surjective _ (quotMk_surjective T)

theorem card_quot_lt [Finite (Σ i, X i)] {T T' : ∀ i, Setoid (X i)} (h : ∀ i, T' i ≤ T i)
    (hne : T' ≠ T) : Nat.card (Σ i, Quotient (T i)) < Nat.card (Σ i, Quotient (T' i)) := by
  haveI : Finite (Σ i, Quotient (T' i)) := Finite.of_surjective _ (quotMk_surjective T')
  let g : (Σ i, Quotient (T' i)) → Σ i, Quotient (T i) :=
    fun p => ⟨p.1, Quotient.map' id (fun _ _ hab => h p.1 hab) p.2⟩
  have hg : Function.Surjective g := by
    rintro ⟨i, c⟩
    induction c using Quotient.inductionOn with
    | _ x => exact ⟨⟨i, Quotient.mk (T' i) x⟩, rfl⟩
  by_contra hlt
  have hbij := hg.bijective_of_nat_card_le (not_lt.1 hlt)
  apply hne
  funext i
  refine Setoid.ext (fun x y => ⟨fun hxy => h i hxy, fun hxy => ?_⟩)
  have hgxy : g ⟨i, Quotient.mk (T' i) x⟩ = g ⟨i, Quotient.mk (T' i) y⟩ := by
    show (⟨i, Quotient.mk (T i) x⟩ : Σ i, Quotient (T i)) = ⟨i, Quotient.mk (T i) y⟩
    rw [Quotient.sound hxy]
  exact Quotient.exact (eq_of_heq (Sigma.mk.inj (hbij.1 hgxy)).2)

theorem card_refinement_ge [Finite (Σ i, X i)] (E0 : ∀ i, Setoid (X i)) (n : ℕ)
    (hn : ∀ m < n, refinementSeq R E0 (m + 1) ≠ refinementSeq R E0 m) :
    Nat.card (Σ i, Quotient (E0 i)) + n ≤
      Nat.card (Σ i, Quotient (refinementSeq R E0 n i)) := by
  induction n with
  | zero => simp [refinementSeq]
  | succ n ih =>
    have h1 := ih (fun m hm => hn m (Nat.lt_succ_of_lt hm))
    have h2 := card_quot_lt (T := refinementSeq R E0 n) (T' := refinementSeq R E0 (n + 1))
      (fun i => refineStep_le R _ i) (hn n (Nat.lt_succ_self n))
    omega

/-- Item 1 of Proposition 357. -/
theorem exists_stable_refinement [Finite (Σ i, X i)] (E0 : ∀ i, Setoid (X i)) :
    ∃ n ≤ Nat.card (Σ i, X i) - Nat.card (Σ i, Quotient (E0 i)),
      (∀ m < n, refinementSeq R E0 (m + 1) ≠ refinementSeq R E0 m) ∧
      refineStep R (refinementSeq R E0 n) = refinementSeq R E0 n := by
  classical
  have hex : ∃ n, refinementSeq R E0 (n + 1) = refinementSeq R E0 n := by
    by_contra hcon
    push_neg at hcon
    have h1 := card_refinement_ge R E0 (Nat.card (Σ i, X i) + 1) (fun m _ => hcon m)
    have h2 := card_quot_le (refinementSeq R E0 (Nat.card (Σ i, X i) + 1))
    omega
  refine ⟨Nat.find hex, ?_, fun m hm => Nat.find_min hex hm, Nat.find_spec hex⟩
  have h1 := card_refinement_ge R E0 (Nat.find hex) (fun m hm => Nat.find_min hex hm)
  have h2 := card_quot_le (refinementSeq R E0 (Nat.find hex))
  omega

theorem refinementSeq_le (E0 : ∀ i, Setoid (X i)) (n : ℕ) (i : ι) :
    refinementSeq R E0 n i ≤ E0 i := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans (refineStep_le R _ i) ih

theorem stable_le_refinementSeq (E0 : ∀ i, Setoid (X i)) (T : ∀ i, Setoid (X i))
    (hT : refineStep R T = T) (hle : ∀ i, T i ≤ E0 i) (n : ℕ) :
    ∀ i, T i ≤ refinementSeq R E0 n i := by
  induction n with
  | zero => exact hle
  | succ n ih =>
    intro i
    have h := refineStep_mono R ih i
    rw [congrFun hT i] at h
    exact h

end Refinement

/-! ### Theorem 359 -/

section Finite
variable {W S B T : Type*} [Fintype W] [Fintype S] [Fintype B] [Fintype T]
  [DecidableEq B] [DecidableEq T]

theorem sum_fiber (π : W → B) (K : W → ℝ) (G : B → ℝ) :
    ∑ w, K w * G (π w) = ∑ s, (∑ w ∈ Finset.univ.filter (fun w => π w = s), K w) * G s := by
  calc ∑ w, K w * G (π w)
      = ∑ s, ∑ w ∈ Finset.univ.filter (fun w => π w = s), K w * G (π w) :=
        (Finset.sum_fiberwise Finset.univ π _).symm
    _ = ∑ s, (∑ w ∈ Finset.univ.filter (fun w => π w = s), K w) * G s := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.1 hw).2])

theorem push_interpreted (κ : W → S → ℝ) (μ : W → ℝ) (g : S → T) (t : T) :
    P01R.push g (P01R.interpreted κ μ) t = ∑ w, μ w * P01R.push g (κ w) t := by
  simp only [P01R.push, P01R.interpreted]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => (Finset.mul_sum _ _ _).symm)

theorem interpreted_push (k : B → T → ℝ) (μ : W → ℝ) (π : W → B) (t : T) :
    P01R.interpreted k (P01R.push π μ) t = ∑ w, μ w * k (π w) t :=
  (sum_fiber π μ (fun s => k s t)).symm

theorem interpreted_comp {U : Type*} [Fintype U] (κ : W → S → ℝ) (l : S → U → ℝ) (μ : W → ℝ) :
    P01R.interpreted l (P01R.interpreted κ μ) =
      P01R.interpreted (fun w t => ∑ s, κ w s * l s t) μ := by
  funext t
  simp only [P01R.interpreted, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun s _ => by ring))

theorem interpreted_nil [DecidableEq W] (μ : W → ℝ) :
    P01R.interpreted (fun x y : W => if x = y then (1 : ℝ) else 0) μ = μ := by
  funext t
  simp [P01R.interpreted]

theorem tv_self' (p : S → ℝ) : tv p p = 0 := by
  unfold tv
  simp

theorem normalized_interpreted (κ : W → S → ℝ) (hκ : ∀ w, Normalized (κ w)) (μ : W → ℝ)
    (hμ : Normalized μ) : Normalized (P01R.interpreted κ μ) := by
  classical
  exact ⟨fun s => Finset.sum_nonneg (fun w _ => mul_nonneg (hμ.1 w) ((hκ w).1 s)),
    (P01R.interpreted_sum κ μ (fun w => (hκ w).2)).trans hμ.2⟩

theorem normalized_push (π : W → B) (μ : W → ℝ) (hμ : Normalized μ) :
    Normalized (P01R.push π μ) :=
  ⟨fun _ => Finset.sum_nonneg (fun w _ => hμ.1 w),
    (Finset.sum_fiberwise Finset.univ π μ).trans hμ.2⟩

theorem tv_contract (κ : W → S → ℝ) (hκ : ∀ w, Normalized (κ w)) (p q : W → ℝ) :
    tv (P01R.interpreted κ p) (P01R.interpreted κ q) ≤ tv p q := by
  have h : ∀ s, |P01R.interpreted κ p s - P01R.interpreted κ q s| ≤
      ∑ w, |p w - q w| * κ w s := by
    intro s
    have e : P01R.interpreted κ p s - P01R.interpreted κ q s = ∑ w, (p w - q w) * κ w s := by
      simp [P01R.interpreted, sub_mul, Finset.sum_sub_distrib]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
    rw [abs_mul, abs_of_nonneg ((hκ w).1 s)]
  have hs : ∑ s, |P01R.interpreted κ p s - P01R.interpreted κ q s| ≤ ∑ w, |p w - q w| := by
    calc ∑ s, |P01R.interpreted κ p s - P01R.interpreted κ q s|
        ≤ ∑ s, ∑ w, |p w - q w| * κ w s := Finset.sum_le_sum (fun s _ => h s)
      _ = ∑ w, |p w - q w| * ∑ s, κ w s := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = ∑ w, |p w - q w| := by simp [(hκ _).2]
  unfold tv
  linarith

theorem tv_convex (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (P Q : W → S → ℝ) :
    tv (fun s => ∑ w, μ w * P w s) (fun s => ∑ w, μ w * Q w s) ≤ ∑ w, μ w * tv (P w) (Q w) := by
  have h : ∀ s, |∑ w, μ w * P w s - ∑ w, μ w * Q w s| ≤ ∑ w, μ w * |P w s - Q w s| := by
    intro s
    have e : ∑ w, μ w * P w s - ∑ w, μ w * Q w s = ∑ w, μ w * (P w s - Q w s) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
    rw [abs_mul, abs_of_nonneg (hμ w)]
  have hs : ∑ s, |∑ w, μ w * P w s - ∑ w, μ w * Q w s| ≤
      ∑ w, μ w * ∑ s, |P w s - Q w s| := by
    calc ∑ s, |∑ w, μ w * P w s - ∑ w, μ w * Q w s|
        ≤ ∑ s, ∑ w, μ w * |P w s - Q w s| := Finset.sum_le_sum (fun s _ => h s)
      _ = ∑ w, μ w * ∑ s, |P w s - Q w s| := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
  unfold tv
  have e : ∑ w, μ w * ((∑ s, |P w s - Q w s|) / 2) = (∑ w, μ w * ∑ s, |P w s - Q w s|) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  rw [e]
  linarith

/-- One step of the accumulation of the total variation distance. -/
theorem tv_step {V : Type*} [Fintype V] [DecidableEq V] (κ : W → S → ℝ) (l : B → T → ℝ)
    (hl : ∀ b, Normalized (l b)) (π : W → B) (g : S → T) (μ : W → ℝ) (ν : B → ℝ)
    (hμ : Normalized μ) :
    tv (P01R.push g (P01R.interpreted κ μ)) (P01R.interpreted l ν) ≤
      tv (P01R.push π μ) ν + ∑ w, μ w * tv (P01R.push g (κ w)) (l (π w)) := by
  have e1 : P01R.push g (P01R.interpreted κ μ) = fun t => ∑ w, μ w * P01R.push g (κ w) t :=
    funext (push_interpreted κ μ g)
  have e2 : P01R.interpreted l (P01R.push π μ) = fun t => ∑ w, μ w * l (π w) t :=
    funext (interpreted_push l μ π)
  calc tv (P01R.push g (P01R.interpreted κ μ)) (P01R.interpreted l ν)
      ≤ tv (P01R.push g (P01R.interpreted κ μ)) (P01R.interpreted l (P01R.push π μ)) +
        tv (P01R.interpreted l (P01R.push π μ)) (P01R.interpreted l ν) := tv_triangle _ _ _
    _ ≤ (∑ w, μ w * tv (P01R.push g (κ w)) (l (π w))) + tv (P01R.push π μ) ν := by
        refine add_le_add ?_ (tv_contract l hl _ _)
        rw [e1, e2]
        exact tv_convex μ hμ.1 _ _
    _ = _ := add_comm _ _

end Finite

section Kernels
variable {ι : Type u} {act : ι → ι → Type v} {X A : ι → Type w}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  (π : ∀ i, X i → A i) (K : ∀ ⦃i j⦄, act i j → X i → X j → ℝ)
  (k : ∀ ⦃i j⦄, act i j → A i → A j → ℝ)

theorem kernel_cons_interpreted {i j l : ι} (a : act i j) (p : Path act j l) (μ : X i → ℝ) :
    P01R.interpreted ((Path.cons a p).kernel K) μ =
      P01R.interpreted (p.kernel K) (P01R.interpreted (K a) μ) :=
  (interpreted_comp (K a) (p.kernel K) μ).symm

theorem normalized_interpreted_path (hK : ∀ {i j} (a : act i j) z, Normalized (K a z)) :
    ∀ {i l} (p : Path act i l) (μ : X i → ℝ), Normalized μ →
      Normalized (P01R.interpreted (p.kernel K) μ) := by
  intro i l p
  induction p with
  | nil i =>
    intro μ hμ
    show Normalized (P01R.interpreted (fun x y : X i => if x = y then (1 : ℝ) else 0) μ)
    rw [interpreted_nil]
    exact hμ
  | cons a p ih =>
    intro μ hμ
    rw [kernel_cons_interpreted]
    exact ih _ (normalized_interpreted (K a) (hK a) μ hμ)

/-- Item 1 of Theorem 359, the direction (C1) implies transport. -/
theorem push_transport {i j : ι} (a : act i j)
    (hC : ∀ z t, ∑ y ∈ Finset.univ.filter (fun y => π j y = t), K a z y = k a (π i z) t)
    (μ : X i → ℝ) :
    P01R.push (π j) (P01R.interpreted (K a) μ) =
      P01R.interpreted (k a) (P01R.push (π i) μ) := by
  funext t
  rw [push_interpreted, interpreted_push]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← hC z t]
  rfl

/-- Item 1 of Theorem 359, the direction transport implies (C1). -/
theorem kernel_of_push_transport {i j : ι} (a : act i j)
    (h : ∀ μ : X i → ℝ, (∀ z, 0 ≤ μ z) → ∑ z, μ z = 1 →
      P01R.push (π j) (P01R.interpreted (K a) μ) =
        P01R.interpreted (k a) (P01R.push (π i) μ)) (z : X i) (t : A j) :
    ∑ y ∈ Finset.univ.filter (fun y => π j y = t), K a z y = k a (π i z) t := by
  have hμ : ∀ w, 0 ≤ (fun w : X i => if w = z then (1 : ℝ) else 0) w := by
    intro w
    dsimp only
    split_ifs <;> norm_num
  have h1 := congrFun (h (fun w => if w = z then 1 else 0) hμ (by simp)) t
  rw [push_interpreted, interpreted_push] at h1
  simpa [P01R.push] using h1

/-- Item 2 of Theorem 359. -/
theorem kernel_preserves
    (hC : ∀ {i j} (a : act i j) z t,
      ∑ y ∈ Finset.univ.filter (fun y => π j y = t), K a z y = k a (π i z) t) :
    ∀ {i l} (p : Path act i l) z t,
      ∑ y ∈ Finset.univ.filter (fun y => π l y = t), p.kernel K z y = p.kernel k (π i z) t := by
  intro i l p
  induction p with
  | nil i =>
    intro z t
    show ∑ y ∈ Finset.univ.filter (fun y => π i y = t), (if z = y then (1 : ℝ) else 0) =
      if π i z = t then 1 else 0
    rw [Finset.sum_ite_eq]
    simp
  | @cons i j l a p ih =>
    intro z t
    show ∑ y ∈ Finset.univ.filter (fun y => π l y = t),
        ∑ w, K a z w * p.kernel K w y = ∑ s, k a (π i z) s * p.kernel k s t
    rw [Finset.sum_comm]
    have e : ∀ w, ∑ y ∈ Finset.univ.filter (fun y => π l y = t), K a z w * p.kernel K w y =
        K a z w * p.kernel k (π j w) t := by
      intro w
      rw [← Finset.mul_sum, ih w t]
    rw [Finset.sum_congr rfl (fun w _ => e w)]
    rw [sum_fiber (π j) (K a z) (fun s => p.kernel k s t)]
    exact Finset.sum_congr rfl (fun s _ => by rw [hC a z s])

/-- Items 3-5 of Theorem 359: the bound by the mean errors. -/
theorem tv_path_mean (hK : ∀ {i j} (a : act i j) z, Normalized (K a z))
    (hk : ∀ {i j} (a : act i j) s, Normalized (k a s)) :
    ∀ {i l} (p : Path act i l) (μ : X i → ℝ) (ν : A i → ℝ), Normalized μ → Normalized ν →
      tv (P01R.push (π l) (P01R.interpreted (p.kernel K) μ)) (P01R.interpreted (p.kernel k) ν) ≤
        tv (P01R.push (π i) μ) ν + p.meanError π K k μ := by
  intro i l p
  induction p with
  | nil i =>
    intro μ ν hμ hν
    show tv (P01R.push (π i) (P01R.interpreted (fun x y : X i => if x = y then (1 : ℝ) else 0) μ))
      (P01R.interpreted (fun x y : A i => if x = y then (1 : ℝ) else 0) ν) ≤
        tv (P01R.push (π i) μ) ν + 0
    rw [interpreted_nil, interpreted_nil, add_zero]
  | @cons i j l a p ih =>
    intro μ ν hμ hν
    have hμ' := normalized_interpreted (K a) (hK a) μ hμ
    have hν' := normalized_interpreted (k a) (hk a) ν hν
    have h1 := ih _ _ hμ' hν'
    have h2 := tv_step (V := X i) (K a) (k a) (hk a) (π i) (π j) μ ν hμ
    rw [kernel_cons_interpreted K a p μ, kernel_cons_interpreted k a p ν]
    show _ ≤ tv (P01R.push (π i) μ) ν +
      ((∑ z, μ z * tv (P01R.push (π j) (K a z)) (k a (π i z))) +
        p.meanError π K k (P01R.interpreted (K a) μ))
    linarith

theorem meanError_le (hK : ∀ {i j} (a : act i j) z, Normalized (K a z))
    (ε : ∀ ⦃i j⦄, act i j → ℝ)
    (hε : ∀ {i j} (a : act i j) z, tv (P01R.push (π j) (K a z)) (k a (π i z)) ≤ ε a) :
    ∀ {i l} (p : Path act i l) (μ : X i → ℝ), Normalized μ →
      p.meanError π K k μ ≤ p.errSum ε := by
  intro i l p
  induction p with
  | nil i =>
    intro μ hμ
    exact le_refl _
  | @cons i j l a p ih =>
    intro μ hμ
    show (∑ z, μ z * tv (P01R.push (π j) (K a z)) (k a (π i z))) +
      p.meanError π K k (P01R.interpreted (K a) μ) ≤ ε a + p.errSum ε
    have h1 : ∑ z, μ z * tv (P01R.push (π j) (K a z)) (k a (π i z)) ≤ ε a := by
      calc ∑ z, μ z * tv (P01R.push (π j) (K a z)) (k a (π i z))
          ≤ ∑ z, μ z * ε a :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hε a z) (hμ.1 z))
        _ = ε a := by rw [← Finset.sum_mul, hμ.2, one_mul]
    exact add_le_add h1 (ih _ (normalized_interpreted (K a) (hK a) μ hμ))

theorem tv_path_le_one (hK : ∀ {i j} (a : act i j) z, Normalized (K a z))
    (hk : ∀ {i j} (a : act i j) s, Normalized (k a s)) {i l : ι} (p : Path act i l)
    (μ : X i → ℝ) (ν : A i → ℝ) (hμ : Normalized μ) (hν : Normalized ν) :
    tv (P01R.push (π l) (P01R.interpreted (p.kernel K) μ)) (P01R.interpreted (p.kernel k) ν) ≤
      1 :=
  tv_le_one _ _ (normalized_push (π l) _ (normalized_interpreted_path K hK p μ hμ))
    (normalized_interpreted_path k hk p ν hν)

end Kernels

end
end LTIntRelease.LTInt.Ch4
