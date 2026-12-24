/- Helper lemmas for Section 1.5 "Structural and Causal Interventions" of the paper. -/
import LTIntRelease.Chapter01.Section05.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
open scoped BigOperators
noncomputable section

/-! ### Definition 60 -/

/-! ### Definition 67 -/

/-! ### Definition 68 -/

/-- The interaction coefficient is the one of `Support`, where `|T \ U|` is written `|T| - |U|`. -/
theorem interactionCoefficient_eq {E : Type*} [DecidableEq E] {Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] (f : Finset E → Y) (T : Finset E) :
    interactionCoefficient f T = A06.interaction f T := by
  unfold interactionCoefficient A06.interaction
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.card_sdiff (Finset.mem_powerset.mp hU)]

/-! ### Definition 73 -/

/-- Minimal by cardinality in the sense of Definition 73 is minimal by cardinality in `Support`. -/
theorem ConfigurationObservation.isMinimalByCardinality_iff {M P V E : Type*}
    (co : ConfigurationObservation M P V E) (p : P) (Q : V → Prop) (S : Finset E) :
    co.IsMinimalByCardinality p Q S ↔ A09.cardMinimal (co.satisfying p Q) S := by
  constructor
  · rintro ⟨hS, hc⟩
    refine ⟨hS, fun T hT => ?_⟩
    have hle : co.minimalCardinality p Q ≤ (T.card : WithTop ℕ) :=
      sInf_le ⟨T.card, ⟨T, hT, rfl⟩, rfl⟩
    rw [← hc] at hle
    exact WithTop.coe_le_coe.1 hle
  · intro h
    exact ⟨h.1, (A09.minCard_of_minimal _ _ _ S h).symm⟩

/-- Minimal by inclusion in the sense of Definition 73 is minimal by inclusion in `Support`. -/
theorem ConfigurationObservation.isMinimalByInclusion_iff {M P V E : Type*}
    (co : ConfigurationObservation M P V E) (p : P) (Q : V → Prop) (S : Finset E) :
    co.IsMinimalByInclusion p Q S ↔ A09.inclusionMinimal (co.satisfying p Q) S := by
  constructor
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun T hT hTS => ?_⟩
    by_contra hne
    exact h T (Finset.ssubset_iff_subset_ne.2 ⟨hTS, hne⟩) hT
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun T hT hTm => ?_⟩
    exact (Finset.ssubset_iff_subset_ne.1 hT).2 (h T hTm hT.1)

/-! ### Proposition 62 -/

/-- The monoid of total endomorphisms: all its laws and the submonoids from families. -/
theorem totalEnd_laws {M : Type*} :
    (1 : TotalEnd M).1 = A06.Intervention.identity M ∧
      (∀ A B : TotalEnd M, (A * B).1 = A.1.comp B.1) ∧
      (∀ A B C : TotalEnd M, A * B * C = A * (B * C)) ∧
      (∀ A : TotalEnd M, 1 * A = A ∧ A * 1 = A) ∧
      ∀ F : Set (TotalEnd M), 1 ∈ F → (∀ A ∈ F, ∀ B ∈ F, A * B ∈ F) →
        ∃ S : Submonoid (TotalEnd M), (S : Set (TotalEnd M)) = F := by
  refine ⟨rfl, fun _ _ => rfl, mul_assoc, fun A => ⟨one_mul A, mul_one A⟩, ?_⟩
  intro F h1 hmul
  exact ⟨{ carrier := F, mul_mem' := fun ha hb => hmul _ ha _ hb, one_mem' := h1 }, rfl⟩

/-! ### Proposition 64 -/

theorem wordResult_cons_dom {M : Type*} (I : A06.Intervention M M)
    (w : List (A06.Intervention M M)) (x : M) :
    x ∈ (wordResult (I :: w)).dom ↔ x ∈ I.dom ∧ I.act x ∈ (wordResult w).dom := Iff.rfl

/-- On a set closed under all operations of a word, the word is defined. -/
theorem wordResult_dom_of_closed {M : Type*} (X : Set M) (w : List (A06.Intervention M M))
    (hc : ∀ I ∈ w, ∀ x ∈ X, x ∈ I.dom ∧ I.act x ∈ X) : ∀ x ∈ X, x ∈ (wordResult w).dom := by
  induction w with
  | nil => intro x _; exact Set.mem_univ x
  | cons I w ih =>
    intro x hx
    have h1 := hc I List.mem_cons_self x hx
    exact (wordResult_cons_dom I w x).2
      ⟨h1.1, ih (fun J hJ => hc J (List.mem_cons_of_mem _ hJ)) _ h1.2⟩

/-- Commuting operations on a closed set: the result of a word is invariant under permutation. -/
theorem wordResult_act_perm {M : Type*} (X : Set M) {w w' : List (A06.Intervention M M)}
    (hp : w.Perm w')
    (hc : ∀ I ∈ w, ∀ x ∈ X, x ∈ I.dom ∧ I.act x ∈ X)
    (hcomm : ∀ I ∈ w, ∀ I' ∈ w, ∀ x ∈ X, I.act (I'.act x) = I'.act (I.act x)) :
    ∀ x ∈ X, (wordResult w).act x = (wordResult w').act x := by
  induction hp with
  | nil => intro x _; rfl
  | cons F hp ih =>
    intro x hx
    have h1 := hc F List.mem_cons_self x hx
    exact ih (fun I hI => hc I (List.mem_cons_of_mem _ hI))
      (fun I hI I' hI' => hcomm I (List.mem_cons_of_mem _ hI) I' (List.mem_cons_of_mem _ hI'))
      _ h1.2
  | swap F G l =>
    intro x hx
    exact congrArg (wordResult l).act (hcomm F (by simp) G (by simp) x hx)
  | trans hp hq ihp ihq =>
    intro x hx
    rw [ihp hc hcomm x hx]
    apply ihq
    · intro I hI
      exact hc I (hp.mem_iff.2 hI)
    · intro I hI I' hI'
      exact hcomm I (hp.mem_iff.2 hI) I' (hp.mem_iff.2 hI')
    · exact hx

/-! ### Theorem 75 -/

/-- A bijection that maps `s` onto `t` in both directions is a bijection of the sets. -/
theorem bijOn_of_iff {α β : Type*} (f : α ≃ β) (s : Set α) (t : Set β)
    (h : ∀ a, f a ∈ t ↔ a ∈ s) : Set.BijOn f s t := by
  refine ⟨fun a ha => (h a).2 ha, f.injective.injOn, fun b hb => ?_⟩
  obtain ⟨a, rfl⟩ := f.surjective b
  exact ⟨a, (h a).1 hb, rfl⟩

end
end LTIntRelease.LTInt.Ch1
