/- Chapter 8, Section 8.3 of the paper: "Internal Homomorphism on Sites".
Definition 749, Lemma 750, Theorem 752, Corollary 753, Lemma 754, Lemma 756, Theorem 757. -/
import LTIntRelease.Chapter08.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset
noncomputable section
universe u v w x y z

/-! ### Definition 749. Representations of a semantic unit at sites -/

/- Definition 749: `SiteRepresentation`, `SiteSystem`, `Covered`, `Image`, `image`, `Identified`,
`Internal`, `internalOf`, `secondMap` in `Section03/Definitions.lean`. -/

/-! ### Lemma 750. Correctness of the second map -/

/-- Lemma 750. Each representation is injective; the second map does not depend on the choice
of the site and is a bijection of the covered classes onto the quotient set. -/
theorem second_map_correct {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) (q : Q) :
    (∀ i, Function.Injective (M.site q i).rep) ∧
    (∀ i (s : (M.site q i).covered),
      M.secondMap q ⟨s.1, Set.mem_iUnion.mpr ⟨i, s.2⟩⟩ = M.internalOf q i s) ∧
    Function.Bijective (M.secondMap q) := by
  refine ⟨fun i => second_map_rep_injective _, fun i s => second_map_secondMap_eq M q i s _, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, s, hs, hx⟩ := second_map_secondMap_exists M q x
    obtain ⟨j, t, ht, hy⟩ := second_map_secondMap_exists M q y
    rw [hx, hy] at hxy
    exact Subtype.ext (hs.symm.trans (((second_map_internalOf_eq_iff M q i j s t).mp hxy).trans ht))
  · intro b
    induction b using Quot.ind with
    | mk a =>
      obtain ⟨i, ⟨v, s, rfl⟩⟩ := a
      exact ⟨⟨s.1, Set.mem_iUnion.mpr ⟨i, s.2⟩⟩, second_map_secondMap_eq M q i s _⟩

/-! ### Theorem 752. Internal homomorphism on sites -/

/-- Theorem 752. Internal homomorphism on sites. Conditions 1 and 2 are fields of the segments,
condition 3 is `HistoryRealization.Transfer`. -/
theorem internal_homomorphism {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) (F : ∀ {q : Q} (f : A.sem.Op q), M.Segment f) :
    -- (a) the projection of the actual relation is the graph of a unique partial operation
    (∀ {q : Q} (f : A.sem.Op q),
      ∃! G : {a // ∃ b, (F f).Projection a b} → Option (M.Internal q),
        ∀ a b, (F f).Projection a.1 b ↔ G a = b) ∧
    -- (b) the operation corresponds to the semantic one on all covered defined rows
    (∀ {q : Q} (f : A.sem.Op q) (s : ∀ k, M.Covered (A.sem.arg f k)) (s' : A.SemClass q),
      (F f).CoversRow s → A.quotientOp f (fun k => (s k).1) = some s' →
        ∃ hs' : s' ∈ M.Covered q, ∀ b,
          (F f).Projection (fun k => M.secondMap _ (s k)) b ↔ b = some (M.secondMap q ⟨s', hs'⟩)) ∧
    -- (c) on every covered row, defined or undefined, the definiteness also coincides
    (∀ {q : Q} (f : A.sem.Op q) (s : ∀ k, M.Covered (A.sem.arg f k)), (F f).CoversRow s →
        (∃ b, (F f).Projection (fun k => M.secondMap _ (s k)) b) ∧
        ((F f).Projection (fun k => M.secondMap _ (s k)) none ↔
          A.quotientOp f (fun k => (s k).1) = none)) ∧
    -- (d) the composition of the actual segments of a declared history preserves the
    -- correspondence with the external term and the joint mass
    (∀ {V : Type z} [DecidableEq V] (H : SemanticHistory A V) (P : HistoryRealization M H),
      P.Transfer →
      (∀ p ∈ P.admissible 0, ∀ s, P.RepresentsState 0 p s → ∀ n ≤ H.length,
        ∃ p', P.run n p = some p' ∧ p' ∈ P.admissible n ∧
          P.RepresentsState n p' (H.joint.compose n s)) ∧
      ∀ {ι : Type z} [Fintype ι] (p : ι → P.Phys 0) (s : ι → H.joint.State 0) (ρ : ι → ℝ),
        (∀ k, p k ∈ P.admissible 0 ∧ P.RepresentsState 0 (p k) (s k)) →
        ∀ n ≤ H.length, ∀ t : H.joint.State n, open Classical in
          ∑ k ∈ univ.filter (fun k => ∃ p', P.run n (p k) = some p' ∧ P.RepresentsState n p' t),
              ρ k =
            ∑ k ∈ univ.filter (fun k => H.joint.compose n (s k) = t), ρ k) := by
  refine ⟨fun f => internal_hom_graph (F f), ?_, ?_, ?_⟩
  · intro q f s s' hc hq
    exact internal_hom_row_defined (F f) s s' hc hq
  · intro q f s hc
    exact internal_hom_definiteness (F f) s hc
  · intro V _ H P hT
    refine ⟨internal_hom_run hT, ?_⟩
    intro ι _ p s ρ hps n hn t
    exact internal_hom_mass hT p s ρ hps n hn t

/-! ### Corollary 753. Composition of the two maps -/

/-- Corollary 753. The composition of the first and the second map preserves the corresponding
operations on the declared covering: for a composed parse the actual operation `G` of the
segment carries the internal classes of the operands to the internal class of the result. -/
theorem composition_of_two_maps {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) {q : Q} (f : A.sem.Op q) (F : M.Segment f)
    (G : {a // ∃ b, F.Projection a b} → Option (M.Internal q))
    (hG : ∀ a b, F.Projection a.1 b ↔ G a = b)
    (p : ∀ k, A.Parse (A.sem.arg f k)) (r : A.Parse q) (hsyn : A.syn f p = some r)
    (hp : ∀ k, A.firstMap _ (p k) ∈ M.Covered (A.sem.arg f k))
    (hrow : F.CoversRow (fun k => ⟨A.firstMap _ (p k), hp k⟩)) :
    ∃ (hr : A.firstMap q r ∈ M.Covered q)
      (ha : ∃ b, F.Projection (fun k => M.secondMap _ ⟨A.firstMap _ (p k), hp k⟩) b),
      G ⟨fun k => M.secondMap _ ⟨A.firstMap _ (p k), hp k⟩, ha⟩ =
        some (M.secondMap q ⟨A.firstMap q r, hr⟩) := by
  obtain ⟨hr, hP⟩ := internal_hom_row_defined F (fun k => ⟨A.firstMap _ (p k), hp k⟩)
    (A.firstMap q r) hrow (composition_quotientOp_firstMap f p r hsyn)
  have hex : ∃ b, F.Projection (fun k => M.secondMap _ ⟨A.firstMap _ (p k), hp k⟩) b :=
    ⟨_, (hP _).mpr rfl⟩
  exact ⟨hr, hex, (hG ⟨_, hex⟩ _).mp ((hP _).mpr rfl)⟩

/-! ### Lemma 754. Controlled response and output representation -/

/-- Lemma 754. An output that lies in the image of the representation and gives the target
signature at the same reader and the same residual states is the representation of the target. -/
theorem controlled_response {S : Type u} {J : Type v} {K : Type w} {O : Type x} {R : Type y}
    (rep : S → J) (P : S → K → O) (hP : Function.Injective P)
    (A : K → J → R → O) (res : K → R) (w : J) (s₀ : S)
    (hrep : ∀ s c, A c (rep s) (res c) = P s c)
    (hw : ∀ c, A c w (res c) = P s₀ c) (himage : w ∈ Set.range rep) :
    w = rep s₀ := by
  obtain ⟨s, rfl⟩ := himage
  exact congrArg rep (hP (funext fun c => (hrep s c).symm.trans (hw c)))

/-! ### Lemma 756. Economic condition for the output trial -/

/-- Lemma 756. Economic condition for the output trial. `mixed` is the response to the records of the
donor `y` with the residuals of the recipient `x`, `E.T.Y y` is the natural response of the donor. -/
theorem economic_output_trial {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u}
    [Fintype I] {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    {O : Type w} [NormedAddCommGroup O] [InnerProductSpace ℝ O]
    (E : DonorEconomy.{u, v, w, z} X C I K O) (x y : X) (hxy : E.T.Compatible x y) :
    let mixed := E.T.G (E.T.records y) (E.T.residuals x)
    -- 1. the actual response coincides with the independent target ...
    (∀ target : C → O, (∀ c, target c = E.T.Y y c) →
      (∀ c, mixed c = target c) ∧
      -- ... and under the remaining conditions of Lemma 754 the output representation is exact
      ∀ {S J R : Type z} (rep : S → J) (P : S → C → O) (A : C → J → R → O) (res : C → R)
        (w : J) (s₀ : S), Function.Injective P → (∀ s c, A c (rep s) (res c) = P s c) →
        w ∈ Set.range rep → (∀ c, A c w (res c) = mixed c) →
        (∀ c, target c = P s₀ c) → w = rep s₀) ∧
    -- 2. the preserved vector of actual outputs already includes the physical representation
    (∀ {S J : Type z} (rep : S → J) (representation : (C → O) → J) (w : J) (s₀ : S),
      w = representation mixed → representation (E.T.Y y) = rep s₀ → w = rep s₀) := by
  intro mixed
  have heq : mixed = E.T.Y y :=
    (Ch6.exact_substitution_at_minimum E.T E.independent E.P E.θ E.minimal E.price
      E.competitor).2.2 x y hxy
  refine ⟨fun target ht => ⟨fun c => ?_, ?_⟩, ?_⟩
  · rw [ht c, heq]
  · intro S J R rep P A res w s₀ hP hrep himage hw htarget
    refine controlled_response rep P hP A res w s₀ hrep (fun c => ?_) himage
    rw [hw c, heq, ← ht c, htarget c]
  · intro S J rep representation w s₀ hw hs
    rw [hw, heq]
    exact hs

/-! ### Theorem 757. Exact correspondence of functional actions -/

/-- Theorem 757. Exact correspondence of functional actions. -/
theorem exact_correspondence_of_actions (S : ActionSystem.{u, v}) (hS : S.Correct) :
    -- the classes of the contextual quotient coincide with the external semantic classes
    (∀ i (z z' : S.State i),
      ActionSystem.ContextEquivalent z z' ↔ S.target i z = S.target i z') ∧
    ∃! φ : ∀ i, S.Cls i ≃ S.ContextClass i,
      (∀ i z, φ i (S.target i z) = S.contextClass i z) ∧
      -- the actual actions induce unique operations on the quotient ...
      ∃! Φ : ∀ i j, S.Word i j → S.ContextClass i → Option (S.ContextClass j),
        (∀ i j (a : S.Word i j) z o, ActionSystem.actWord a z o →
          Φ i j a (S.contextClass i z) = o.map (S.contextClass j)) ∧
        -- ... that correspond to the external actions, with equal domains
        (∀ i j (a : S.Word i j) s,
          Φ i j a (φ i s) = (ActionSystem.extWord a s).map (φ j)) ∧
        -- identities and compositions are preserved
        (∀ i c, Φ i i (.id i) c = some c) ∧
        (∀ i j k (a : S.Word i j) (b : S.Word j k) c,
          Φ i k (a.comp b) c = (Φ i j a c).bind (Φ j k b)) ∧
        -- the assignment to an external action of the induced action is well defined and
        -- injective: an isomorphism of the generated covered algebras of actions
        (∀ i j (a b : S.Word i j),
          ActionSystem.extWord a = ActionSystem.extWord b ↔ Φ i j a = Φ i j b) := by
  refine ⟨fun i z z' => exact_correspondence_equiv_iff hS z z', ?_⟩
  obtain ⟨φ, hφ⟩ := exact_correspondence_exists_phi hS
  have hφsymm : ∀ i z, (φ i).symm (S.contextClass i z) = S.target i z := by
    intro i z
    rw [Equiv.symm_apply_eq, hφ]
  refine ⟨φ, ⟨hφ, fun i j a c => (ActionSystem.extWord a ((φ i).symm c)).map (φ j),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j a z o ho
    simp only [hφsymm]
    rw [exact_correspondence_actWord_target hS a z o ho, Option.map_map]
    congr 1
    funext w
    exact hφ j w
  · intro i j a s
    simp
  · intro i c
    simp [ActionSystem.extWord]
  · intro i j k a b c
    beta_reduce
    rw [exact_correspondence_extWord_comp]
    rcases h : ActionSystem.extWord a ((φ i).symm c) with _ | t <;> simp [h]
  · intro i j a b
    constructor
    · intro h
      funext c
      simp [h]
    · intro h
      funext s
      have h1 := congrFun h (φ i s)
      simp only [Equiv.symm_apply_apply] at h1
      exact Option.map_injective (φ j).injective h1
  · rintro Φ' ⟨h1, -⟩
    funext i j a c
    induction c using Quot.ind with | _ z =>
    obtain ⟨o, ho⟩ := exact_correspondence_actWord_exists hS a z
    show Φ' i j a (S.contextClass i z) =
      (ActionSystem.extWord a ((φ i).symm (S.contextClass i z))).map (φ j)
    rw [h1 i j a z o ho]
    simp only [hφsymm]
    rw [exact_correspondence_actWord_target hS a z o ho, Option.map_map]
    congr 1
    funext w
    exact (hφ j w).symm
  · rintro φ' ⟨h1, -⟩
    apply funext
    intro i
    apply Equiv.ext
    intro s
    obtain ⟨z, rfl⟩ := S.target_surjective i s
    rw [h1 i z, hφ i z]

end
end LTIntRelease.LTInt.Ch8
