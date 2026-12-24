/- Auxiliary lemmas for the proofs of Section 8.3 of the paper. They are not statements of the paper;
the statements are in `Section03.lean`. -/
import LTIntRelease.Chapter08.Section03.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset
noncomputable section
universe u v w x y z

/-! ### Lemma 750. Correctness of the second map -/

/-- Every verified representation of classes at a site is injective. -/
theorem second_map_rep_injective {S : Type w} (R : SiteRepresentation.{w, z} S) :
    Function.Injective R.rep := by
  intro s t hst
  by_contra hne
  obtain ⟨k, hs, ht, hk⟩ := R.separating s t hne
  apply hk
  have h1 := R.correct s k hs
  have h2 := R.correct t k ht
  rw [hst] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- The quotient set of the natural images maps to the semantic classes, and this map sends
the class of the representation of `s` to `s`. -/
theorem second_map_exists_class {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) (q : Q) :
    ∃ g : M.Internal q → A.SemClass q,
      ∀ i (s : (M.site q i).covered), g (M.internalOf q i s) = s.1 := by
  have hinj : ∀ i, Function.Injective (M.site q i).rep := fun i => second_map_rep_injective _
  let g0 : M.Image q → A.SemClass q := fun a => (Classical.choose (Set.mem_range.mp a.2.2)).1
  have key : ∀ (a : M.Image q) (s : (M.site q a.1).covered),
      (M.site q a.1).rep s = a.2.1 → g0 a = s.1 := by
    intro a s hs
    have h := Classical.choose_spec (Set.mem_range.mp a.2.2)
    have : Classical.choose (Set.mem_range.mp a.2.2) = s := hinj a.1 (h.trans hs.symm)
    exact congrArg Subtype.val this
  refine ⟨Quot.lift g0 ?_, ?_⟩
  · rintro a b ⟨s, t, hs, ht, hst⟩
    rw [key a s hs, key b t ht, hst]
  · intro i s
    exact key (M.image q i s) s rfl

/-- Two labeled representations are identified exactly when they represent the same class. -/
theorem second_map_internalOf_eq_iff {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) (q : Q) (i j : M.Site q)
    (s : (M.site q i).covered) (t : (M.site q j).covered) :
    M.internalOf q i s = M.internalOf q j t ↔ s.1 = t.1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := second_map_exists_class M q
    rw [← hg i s, ← hg j t, h]
  · intro h
    exact Quot.sound ⟨s, t, rfl, rfl, h⟩

/-- The second map at a class covered at the site `i` is the labeled representation at `i`. -/
theorem second_map_secondMap_eq {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) (q : Q) (i : M.Site q)
    (s : (M.site q i).covered) (hs : s.1 ∈ M.Covered q) :
    M.secondMap q ⟨s.1, hs⟩ = M.internalOf q i s :=
  (second_map_internalOf_eq_iff M q _ _ _ _).mpr rfl

/-- Every covered class is a class covered at some site, and the second map is the labeled
representation there. -/
theorem second_map_secondMap_exists {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) (q : Q) (x : M.Covered q) :
    ∃ (i : M.Site q) (s : (M.site q i).covered), s.1 = x.1 ∧ M.secondMap q x = M.internalOf q i s :=
  ⟨_, _, rfl, rfl⟩

/-! ### Theorem 752. Internal homomorphism on sites -/

/-- Defined row: the observed outcome of the segment is the representation of the result. -/
theorem internal_hom_outcome_defined {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f) {t : F.In}
    (ht : t ∈ F.admissible) (s : ∀ k, (M.site _ (F.inSite k)).covered)
    (hread : ∀ k, F.readIn k t = (M.site _ (F.inSite k)).rep (s k)) (s' : A.SemClass q)
    (hq : A.quotientOp f (fun k => (s k).1) = some s') :
    ∃ h : s' ∈ (M.site q F.outSite).covered, ∀ b,
      ((F.run t = some none ∧ b = none) ∨
        ∃ (o : F.Out) (s'' : (M.site q F.outSite).covered), F.run t = some (some o) ∧
          F.readOut o = (M.site q F.outSite).rep s'' ∧ b = some (M.internalOf q F.outSite s'')) ↔
      b = some (M.internalOf q F.outSite ⟨s', h⟩) := by
  obtain ⟨h, o, hrun, hro⟩ := F.defined_row t ht s hread s' hq
  refine ⟨h, fun b => ⟨?_, ?_⟩⟩
  · rintro (⟨hr, _⟩ | ⟨o', s'', hr, hro', rfl⟩)
    · rw [hrun] at hr
      exact absurd hr (by simp)
    · rw [hrun] at hr
      have ho : o = o' := Option.some.inj (Option.some.inj hr)
      subst ho
      have := second_map_rep_injective (M.site q F.outSite) (hro.symm.trans hro')
      rw [this]
  · rintro rfl
    exact Or.inr ⟨o, ⟨s', h⟩, hrun, hro, rfl⟩

/-- Undefined row: the prescribed value "undefined" is observed. -/
theorem internal_hom_outcome_undefined {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f) {t : F.In}
    (ht : t ∈ F.admissible) (s : ∀ k, (M.site _ (F.inSite k)).covered)
    (hread : ∀ k, F.readIn k t = (M.site _ (F.inSite k)).rep (s k))
    (hq : A.quotientOp f (fun k => (s k).1) = none) :
    ∀ b,
      ((F.run t = some none ∧ b = none) ∨
        ∃ (o : F.Out) (s'' : (M.site q F.outSite).covered), F.run t = some (some o) ∧
          F.readOut o = (M.site q F.outSite).rep s'' ∧ b = some (M.internalOf q F.outSite s'')) ↔
      b = none := by
  have hrun := F.undefined_row t ht s hread hq
  intro b
  constructor
  · rintro (⟨_, hb⟩ | ⟨o, s'', hr, _, _⟩)
    · exact hb
    · rw [hrun] at hr
      exact absurd hr (by simp)
  · rintro rfl
    exact Or.inl ⟨hrun, rfl⟩

/-- The projection at a witness of a defined row. -/
theorem internal_hom_projection_defined {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f) {t : F.In}
    (ht : t ∈ F.admissible) (s : ∀ k, (M.site _ (F.inSite k)).covered)
    (hread : ∀ k, F.readIn k t = (M.site _ (F.inSite k)).rep (s k)) (s' : A.SemClass q)
    (hq : A.quotientOp f (fun k => (s k).1) = some s') :
    ∃ h : s' ∈ (M.site q F.outSite).covered,
      ∀ (a : ∀ k, M.Internal (A.sem.arg f k)) (b : Option (M.Internal q)),
        (∀ k, a k = M.internalOf _ (F.inSite k) (s k)) →
          (F.Projection a b ↔ b = some (M.internalOf q F.outSite ⟨s', h⟩)) := by
  obtain ⟨h, hD⟩ := internal_hom_outcome_defined F ht s hread s' hq
  refine ⟨h, fun a b ha => ⟨?_, ?_⟩⟩
  · rintro ⟨t', ht', s2, hread2, ha2, hb⟩
    have hs2 : ∀ k, (s2 k).1 = (s k).1 := fun k =>
      (second_map_internalOf_eq_iff M _ _ _ _ _).mp ((ha2 k).symm.trans (ha k))
    have hq2 : A.quotientOp f (fun k => (s2 k).1) = some s' := by
      rw [show (fun k => (s2 k).1) = fun k => (s k).1 from funext hs2]
      exact hq
    obtain ⟨h2, hD2⟩ := internal_hom_outcome_defined F ht' s2 hread2 s' hq2
    exact (hD2 b).mp hb
  · intro hb
    exact ⟨t, ht, s, hread, ha, (hD b).mpr hb⟩

/-- The projection at a witness of an undefined row. -/
theorem internal_hom_projection_undefined {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f) {t : F.In}
    (ht : t ∈ F.admissible) (s : ∀ k, (M.site _ (F.inSite k)).covered)
    (hread : ∀ k, F.readIn k t = (M.site _ (F.inSite k)).rep (s k))
    (hq : A.quotientOp f (fun k => (s k).1) = none) :
    ∀ (a : ∀ k, M.Internal (A.sem.arg f k)) (b : Option (M.Internal q)),
      (∀ k, a k = M.internalOf _ (F.inSite k) (s k)) → (F.Projection a b ↔ b = none) := by
  have hD := internal_hom_outcome_undefined F ht s hread hq
  intro a b ha
  constructor
  · rintro ⟨t', ht', s2, hread2, ha2, hb⟩
    have hs2 : ∀ k, (s2 k).1 = (s k).1 := fun k =>
      (second_map_internalOf_eq_iff M _ _ _ _ _).mp ((ha2 k).symm.trans (ha k))
    have hq2 : A.quotientOp f (fun k => (s2 k).1) = none := by
      rw [show (fun k => (s2 k).1) = fun k => (s k).1 from funext hs2]
      exact hq
    exact (internal_hom_outcome_undefined F ht' s2 hread2 hq2 b).mp hb
  · intro hb
    exact ⟨t, ht, s, hread, ha, (hD b).mpr hb⟩

/-- The projection is single-valued. -/
theorem internal_hom_projection_unique {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f)
    {a : ∀ k, M.Internal (A.sem.arg f k)} {b b' : Option (M.Internal q)}
    (h : F.Projection a b) (h' : F.Projection a b') : b = b' := by
  have h0 := h
  obtain ⟨t, ht, s, hread, ha, _⟩ := h0
  rcases hq : A.quotientOp f (fun k => (s k).1) with _ | s'
  · have := internal_hom_projection_undefined F ht s hread hq a
    rw [(this b ha).mp h, (this b' ha).mp h']
  · obtain ⟨hh, hP⟩ := internal_hom_projection_defined F ht s hread s' hq
    rw [(hP a b ha).mp h, (hP a b' ha).mp h']

/-- Statement (a): the projection is the graph of a unique partial operation. -/
theorem internal_hom_graph {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f) :
    ∃! G : {a // ∃ b, F.Projection a b} → Option (M.Internal q),
      ∀ a b, F.Projection a.1 b ↔ G a = b := by
  refine ⟨fun a => Classical.choose a.2, fun a b => ⟨fun h => ?_, ?_⟩, fun G hG => ?_⟩
  · exact internal_hom_projection_unique F (Classical.choose_spec a.2) h
  · rintro rfl
    exact Classical.choose_spec a.2
  · funext a
    exact internal_hom_projection_unique F ((hG a (G a)).mpr rfl) (Classical.choose_spec a.2)

/-- A covered defined row: the projection at the second map of the operands. -/
theorem internal_hom_row_defined {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f)
    (s : ∀ k, M.Covered (A.sem.arg f k)) (s' : A.SemClass q) (hc : F.CoversRow s)
    (hq : A.quotientOp f (fun k => (s k).1) = some s') :
    ∃ hs' : s' ∈ M.Covered q, ∀ b,
      F.Projection (fun k => M.secondMap _ (s k)) b ↔ b = some (M.secondMap q ⟨s', hs'⟩) := by
  obtain ⟨t, ht, s₀, hread, hs₀⟩ := hc
  have hq0 : A.quotientOp f (fun k => (s₀ k).1) = some s' := by
    rw [show (fun k => (s₀ k).1) = fun k => (s k).1 from funext hs₀]
    exact hq
  have ha : ∀ k, M.secondMap _ (s k) = M.internalOf _ (F.inSite k) (s₀ k) := by
    intro k
    have hk : s k = ⟨(s₀ k).1, Set.mem_iUnion.mpr ⟨_, (s₀ k).2⟩⟩ := Subtype.ext (hs₀ k).symm
    rw [hk]
    exact second_map_secondMap_eq M _ _ _ _
  obtain ⟨h, hP⟩ := internal_hom_projection_defined F ht s₀ hread s' hq0
  refine ⟨Set.mem_iUnion.mpr ⟨F.outSite, h⟩, fun b => ?_⟩
  rw [hP _ b ha]
  have := second_map_secondMap_eq M q F.outSite ⟨s', h⟩ (Set.mem_iUnion.mpr ⟨F.outSite, h⟩)
  rw [this]

/-- A covered undefined row: the projection at the second map of the operands. -/
theorem internal_hom_row_undefined {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f)
    (s : ∀ k, M.Covered (A.sem.arg f k)) (hc : F.CoversRow s)
    (hq : A.quotientOp f (fun k => (s k).1) = none) :
    ∀ b, F.Projection (fun k => M.secondMap _ (s k)) b ↔ b = none := by
  obtain ⟨t, ht, s₀, hread, hs₀⟩ := hc
  have hq0 : A.quotientOp f (fun k => (s₀ k).1) = none := by
    rw [show (fun k => (s₀ k).1) = fun k => (s k).1 from funext hs₀]
    exact hq
  have ha : ∀ k, M.secondMap _ (s k) = M.internalOf _ (F.inSite k) (s₀ k) := by
    intro k
    have hk : s k = ⟨(s₀ k).1, Set.mem_iUnion.mpr ⟨_, (s₀ k).2⟩⟩ := Subtype.ext (hs₀ k).symm
    rw [hk]
    exact second_map_secondMap_eq M _ _ _ _
  intro b
  exact internal_hom_projection_undefined F ht s₀ hread hq0 _ b ha

/-- Statement (c): with full coverage the definiteness also coincides. -/
theorem internal_hom_definiteness {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {q : Q} {f : A.sem.Op q} (F : M.Segment f)
    (s : ∀ k, M.Covered (A.sem.arg f k)) (hc : F.CoversRow s) :
    (∃ b, F.Projection (fun k => M.secondMap _ (s k)) b) ∧
      (F.Projection (fun k => M.secondMap _ (s k)) none ↔
        A.quotientOp f (fun k => (s k).1) = none) := by
  rcases hq : A.quotientOp f (fun k => (s k).1) with _ | s'
  · have hP := internal_hom_row_undefined F s hc hq
    exact ⟨⟨none, (hP none).mpr rfl⟩, ⟨fun _ => rfl, fun _ => (hP none).mpr rfl⟩⟩
  · obtain ⟨hs', hP⟩ := internal_hom_row_defined F s s' hc hq
    refine ⟨⟨_, (hP _).mpr rfl⟩, ⟨fun h => ?_, fun h => absurd h (by simp)⟩⟩
    exact absurd ((hP none).mp h) (by simp)

/-- The class transported along an equality of types and back is unchanged. -/
theorem internal_hom_castClass_symm {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) {q q' : Q}
    (h : q = q') (a : A.SemClass q) : A.castClass h.symm (A.castClass h a) = a := by
  subst h
  rfl

/-- Two classes represented by the same complete state at the same role are equal. -/
theorem internal_hom_represents_unique {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {V : Type z} [DecidableEq V] {H : SemanticHistory A V}
    (P : HistoryRealization M H) {i : ℕ} {r : V} {p : P.Phys i}
    {c c' : Option (A.SemClass (H.roleType r))} (h : P.Represents i r p c)
    (h' : P.Represents i r p c') : c = c' := by
  rcases h with ⟨rfl, h1⟩ | ⟨s, rfl, h1⟩ <;> rcases h' with ⟨rfl, h2⟩ | ⟨s', rfl, h2⟩
  · rfl
  · rw [h1] at h2
    exact absurd h2 (by simp)
  · rw [h1] at h2
    exact absurd h2 (by simp)
  · rw [h1] at h2
    have := second_map_rep_injective _ (Option.some.inj h2)
    rw [this]

/-- A complete state represents at most one joint semantic state. -/
theorem internal_hom_state_unique {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {V : Type z} [DecidableEq V] {H : SemanticHistory A V}
    (P : HistoryRealization M H) {i : ℕ} {p : P.Phys i} {t t' : H.joint.State i}
    (h : P.RepresentsState i p t) (h' : P.RepresentsState i p t') : t = t' := by
  funext r
  exact internal_hom_represents_unique P (h r) (h' r)

/-- The value of the joint step at the result role. -/
theorem internal_hom_joint_step_result {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {V : Type z} [DecidableEq V] (H : SemanticHistory A V) (n : ℕ) (s : H.joint.State n)
    (hr : H.result n ∈ H.live (n + 1)) :
    H.joint.step n s ⟨H.result n, hr⟩ =
      strictApply (H.joint.op n) (fun j => H.joint.value s (H.joint.operand n j)) := by
  unfold JointHistory.step
  exact dif_pos rfl

/-- The value of the joint step at another role. -/
theorem internal_hom_joint_step_other {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {V : Type z} [DecidableEq V] (H : SemanticHistory A V) (n : ℕ) (s : H.joint.State n)
    {r : V} (hr : r ∈ H.live (n + 1)) (hrl : r ∈ H.live n) (hne : r ≠ H.result n) :
    H.joint.step n s ⟨r, hr⟩ = s ⟨r, hrl⟩ := by
  have h : H.joint.result n ≠ r := fun h => hne h.symm
  unfold JointHistory.step
  exact (dif_neg h).trans (dif_pos hrl)

/-- One step of the actual run: the outcome is determined and the new state represents the
joint step, provided the result is represented as the strict totalization says. -/
theorem internal_hom_step_core {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {V : Type z} [DecidableEq V] {H : SemanticHistory A V}
    {P : HistoryRealization M H} (hT : P.Transfer) {n : ℕ} (hn : n < H.length)
    {p : P.Phys n} (hp : p ∈ P.admissible n) {s : H.joint.State n}
    (hs : P.RepresentsState n p s) (o : Option (P.segment n).Out)
    (ho : P.outcome n p = some o)
    (hres : H.result n ∈ H.live (n + 1) →
      P.Represents (n + 1) (H.result n) (P.next n p o)
        (strictApply (H.joint.op n) (fun j => H.joint.value s (H.joint.operand n j)))) :
    P.next n p o ∈ P.admissible (n + 1) ∧
      P.RepresentsState (n + 1) (P.next n p o) (H.joint.step n s) := by
  refine ⟨hT.admissible_next n hn p hp o ho, ?_⟩
  rintro ⟨r, hr⟩
  by_cases hre : r = H.result n
  · subst hre
    have key := internal_hom_joint_step_result H n s hr
    have h2 := hres hr
    rw [← key] at h2
    exact h2
  · have hrl : r ∈ H.live n := by
      rcases Finset.mem_insert.mp (H.live_succ n hn hr) with h | h
      · exact absurd h hre
      · exact h
    have key := internal_hom_joint_step_other H n s hr hrl hre
    have h3 := hT.preserved n hn p hp o ho r hr hre _ (hs ⟨r, hrl⟩)
    have h4 : P.Represents (n + 1) r (P.next n p o) (H.joint.step n s ⟨r, hr⟩) := by
      rw [key]
      exact h3
    exact h4

/-- One step of the actual run, in all cases. -/
theorem internal_hom_step {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {V : Type z} [DecidableEq V] {H : SemanticHistory A V}
    {P : HistoryRealization M H} (hT : P.Transfer) {n : ℕ} (hn : n < H.length)
    {p : P.Phys n} (hp : p ∈ P.admissible n) {s : H.joint.State n}
    (hs : P.RepresentsState n p s) :
    ∃ o, P.outcome n p = some o ∧ P.next n p o ∈ P.admissible (n + 1) ∧
      P.RepresentsState (n + 1) (P.next n p o) (H.joint.step n s) := by
  have hc : ∀ j, H.joint.value s (H.operand n j) = s ⟨H.operand n j, H.operand_live n hn j⟩ :=
    fun j => dif_pos _
  have hrep : ∀ j, P.Represents n (H.operand n j) p (H.joint.value s (H.operand n j)) := by
    intro j
    rw [hc j]
    exact hs ⟨H.operand n j, H.operand_live n hn j⟩
  by_cases hdef : ∀ j, (H.joint.value s (H.operand n j)).isSome
  · -- all operands are defined
    have hex : ∀ j, ∃ a, H.joint.value s (H.operand n j) = some a := fun j =>
      Option.isSome_iff_exists.mp (hdef j)
    choose a ha using hex
    have hrd : ∀ j, ∃ sc : (M.site _ (P.siteOf n (H.operand n j))).covered,
        a j = sc.1 ∧ P.read n (H.operand n j) p = some ((M.site _ (P.siteOf n (H.operand n j))).rep sc) := by
      intro j
      have h := hrep j
      rw [ha j] at h
      rcases h with ⟨h1, _⟩ | ⟨sc, h1, h2⟩
      · exact absurd h1 (by simp)
      · exact ⟨sc, Option.some.inj h1, h2⟩
    choose sc hsc hread using hrd
    have hsome : ∀ j, (P.read n (H.operand n j) p).isSome := by
      intro j
      rw [hread j]
      rfl
    let sarg : ∀ j, A.SemClass (A.sem.arg (H.constructor n) j) :=
      fun j => A.castClass (H.operand_type n j) (a j)
    have hrepc : ∀ j, P.Represents n (H.operand n j) p
        (some (A.castClass (H.operand_type n j).symm (sarg j))) := by
      intro j
      show P.Represents n (H.operand n j) p
        (some (A.castClass (H.operand_type n j).symm (A.castClass (H.operand_type n j) (a j))))
      rw [internal_hom_castClass_symm]
      rw [← ha j]
      exact hrep j
    obtain ⟨hinadm, hcov⟩ := hT.input_correct n hn p hp sarg hrepc
    choose hc2 hrd2 using hcov
    have hout : P.outcome n p = (P.segment n).run (P.input n p) := by
      unfold HistoryRealization.outcome
      exact if_pos hsome
    have hstrict : strictApply (H.joint.op n) (fun j => H.joint.value s (H.joint.operand n j)) =
        A.quotientOp (H.constructor n) sarg := by
      unfold strictApply
      refine (dif_pos hdef).trans ?_
      show A.quotientOp (H.constructor n)
        (fun j => A.castClass (H.operand_type n j)
          ((H.joint.value s (H.operand n j)).get (hdef j))) = _
      congr 1
      funext j
      have hg : ∀ h : (H.joint.value s (H.operand n j)).isSome,
          (H.joint.value s (H.operand n j)).get h = a j := fun h =>
        Option.some.inj ((Option.some_get h).trans (ha j))
      exact congrArg (A.castClass (H.operand_type n j)) (hg (hdef j))
    rcases hq : A.quotientOp (H.constructor n) sarg with _ | s''
    · -- undefined row
      have hrun := (P.segment n).undefined_row (P.input n p) hinadm
        (fun j => ⟨sarg j, hc2 j⟩) hrd2 hq
      have ho : P.outcome n p = some none := hout.trans hrun
      refine ⟨none, ho, internal_hom_step_core hT hn hp hs none ho ?_⟩
      intro hr
      rw [hstrict, hq]
      exact hT.result_undefined n hn p hp ho hr
    · -- defined row
      obtain ⟨hcv, o, hrun, hro⟩ := (P.segment n).defined_row (P.input n p) hinadm
        (fun j => ⟨sarg j, hc2 j⟩) hrd2 s'' hq
      have ho : P.outcome n p = some (some o) := hout.trans hrun
      refine ⟨some o, ho, internal_hom_step_core hT hn hp hs (some o) ho ?_⟩
      intro hr
      rw [hstrict, hq]
      exact hT.result_defined n hn p hp o ho ⟨s'', hcv⟩ hro hr
  · -- some operand is undefined
    obtain ⟨j, hj⟩ := not_forall.mp hdef
    have hnone : H.joint.value s (H.operand n j) = none := by
      cases hv : H.joint.value s (H.operand n j) with
      | none => rfl
      | some a' =>
        exact absurd (show (H.joint.value s (H.operand n j)).isSome = true by rw [hv]; rfl) hj
    have hrd : P.read n (H.operand n j) p = none := by
      have h := hrep j
      rw [hnone] at h
      rcases h with ⟨_, h2⟩ | ⟨sc, h1, _⟩
      · exact h2
      · exact absurd h1 (by simp)
    have hout : P.outcome n p = some none := by
      unfold HistoryRealization.outcome
      refine if_neg ?_
      intro hall
      have := hall j
      rw [hrd] at this
      exact absurd this (by simp)
    have hstrict : strictApply (H.joint.op n) (fun j => H.joint.value s (H.joint.operand n j)) =
        none := by
      unfold strictApply
      exact dif_neg hdef
    refine ⟨none, hout, internal_hom_step_core hT hn hp hs none hout ?_⟩
    intro hr
    rw [hstrict]
    exact hT.result_undefined n hn p hp hout hr

/-- The actual run of the first `n` steps represents the joint state after `n` steps. -/
theorem internal_hom_run {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {V : Type z} [DecidableEq V] {H : SemanticHistory A V}
    {P : HistoryRealization M H} (hT : P.Transfer) :
    ∀ p ∈ P.admissible 0, ∀ s, P.RepresentsState 0 p s → ∀ n ≤ H.length,
      ∃ p', P.run n p = some p' ∧ p' ∈ P.admissible n ∧
        P.RepresentsState n p' (H.joint.compose n s) := by
  intro p hp s hs n
  induction n with
  | zero =>
    intro _
    exact ⟨p, rfl, hp, hs⟩
  | succ n ih =>
    intro hn
    obtain ⟨p', hrun, hp', hs'⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨o, ho, hadm, hrep⟩ := internal_hom_step hT (Nat.lt_of_succ_le hn) hp' hs'
    refine ⟨P.next n p' o, ?_, hadm, hrep⟩
    show (P.run n p).bind (P.step n) = _
    rw [hrun]
    simp [HistoryRealization.step, ho]

/-- The joint masses of the actual run and of the semantic run coincide. -/
theorem internal_hom_mass {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {M : SiteSystem.{u, v, w, x, y, z} A} {V : Type z} [DecidableEq V] {H : SemanticHistory A V}
    {P : HistoryRealization M H} (hT : P.Transfer) {ι : Type z} [Fintype ι]
    (p : ι → P.Phys 0) (s : ι → H.joint.State 0) (ρ : ι → ℝ)
    (hps : ∀ k, p k ∈ P.admissible 0 ∧ P.RepresentsState 0 (p k) (s k))
    (n : ℕ) (hn : n ≤ H.length) (t : H.joint.State n) :
    (open Classical in
      ∑ k ∈ univ.filter (fun k => ∃ p', P.run n (p k) = some p' ∧ P.RepresentsState n p' t),
          ρ k =
        ∑ k ∈ univ.filter (fun k => H.joint.compose n (s k) = t), ρ k) := by
  classical
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) (fun _ _ => rfl)
  obtain ⟨p', hr, _, hrep⟩ := internal_hom_run hT (p k) (hps k).1 (s k) (hps k).2 n hn
  constructor
  · rintro ⟨p'', hr'', hrep''⟩
    rw [hr] at hr''
    cases Option.some.inj hr''
    exact internal_hom_state_unique P hrep hrep''
  · intro h
    exact ⟨p', hr, h ▸ hrep⟩

/-! ### Corollary 753. Composition of the two maps -/

/-- The quotient operation of the first-map classes of a composed parse. -/
theorem composition_quotientOp_firstMap {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    {q : Q} (f : A.sem.Op q) (p : ∀ k, A.Parse (A.sem.arg f k)) (r : A.Parse q)
    (hsyn : A.syn f p = some r) :
    A.quotientOp f (fun k => A.firstMap _ (p k)) = some (A.firstMap q r) := by
  show A.quotientOp f (fun k => A.classOf _ (A.content _ (p k))) = _
  rw [A.quotientOp_classOf, A.compositional f p r hsyn]
  rfl

/-! ### Theorem 757. Exact correspondence of functional actions -/

/-- An executed word has the external label of the independent target, with the same
definiteness. -/
theorem exact_correspondence_actWord_target {S : ActionSystem.{u, v}} (hS : S.Correct) {i j : S.Ob}
    (a : S.Word i j) :
    ∀ (z : S.State i) (o : Option (S.State j)), ActionSystem.actWord a z o →
      ActionSystem.extWord a (S.target i z) = o.map (S.target j) := by
  induction a with
  | id =>
    intro z o h
    simp only [ActionSystem.actWord] at h
    subst h
    simp [ActionSystem.extWord]
  | «then» a g ih =>
    intro z o h
    rcases h with ⟨h1, h2⟩ | ⟨z', h1, h2⟩
    · subst h2
      have := ih z none h1
      simp [ActionSystem.extWord, this]
    · have := ih z (some z') h1
      simp only [ActionSystem.extWord, this, Option.map_some', Option.bind_some]
      exact hS.outcome g z' o h2

/-- Every word can be executed on every state. -/
theorem exact_correspondence_actWord_exists {S : ActionSystem.{u, v}} (hS : S.Correct) {i j : S.Ob}
    (a : S.Word i j) : ∀ z : S.State i, ∃ o, ActionSystem.actWord a z o := by
  induction a with
  | id => intro z; exact ⟨some z, rfl⟩
  | «then» a g ih =>
    intro z
    obtain ⟨o, ho⟩ := ih z
    cases o with
    | none => exact ⟨none, Or.inl ⟨ho, rfl⟩⟩
    | some z' =>
      obtain ⟨o', ho'⟩ := hS.lift g z'
      exact ⟨o', Or.inr ⟨z', ho, ho'⟩⟩

/-- The external action of a composition of words is the composition of the actions. -/
theorem exact_correspondence_extWord_comp {S : ActionSystem.{u, v}} {i j k : S.Ob}
    (a : S.Word i j) (b : S.Word j k) (s : S.Cls i) :
    ActionSystem.extWord (a.comp b) s = (ActionSystem.extWord a s).bind (ActionSystem.extWord b) := by
  induction b with
  | id => simp [ActionSystem.Word.comp, ActionSystem.extWord]
  | «then» b g ih =>
    simp [ActionSystem.Word.comp, ActionSystem.extWord, ih, Option.bind_assoc]

/-- Contextual equivalence of reached states is equality of the independent targets. -/
theorem exact_correspondence_equiv_iff {S : ActionSystem.{u, v}} (hS : S.Correct) {i : S.Ob}
    (z z' : S.State i) :
    ActionSystem.ContextEquivalent z z' ↔ S.target i z = S.target i z' := by
  have hmap : ∀ {j : S.Ob} (o o' : Option (S.State j)),
      o.map (S.target j) = o'.map (S.target j) → o.map (S.obsAct j) = o'.map (S.obsAct j) := by
    intro j o o' h
    cases o <;> cases o' <;> simp_all [hS.observed]
  constructor
  · intro h
    exact hS.recovered i z z' (hS.signature_contextual i z z' h)
  · intro h j a b
    have key : ∀ (z z' : S.State i), S.target i z = S.target i z' →
        (∃ o, ActionSystem.actWord a z o ∧ o.map (S.obsAct j) = b) →
        ∃ o, ActionSystem.actWord a z' o ∧ o.map (S.obsAct j) = b := by
      intro z z' h ⟨o, ho, hb⟩
      obtain ⟨o', ho'⟩ := exact_correspondence_actWord_exists hS a z'
      refine ⟨o', ho', ?_⟩
      rw [← hb]
      symm
      apply hmap
      rw [← exact_correspondence_actWord_target hS a z o ho,
        ← exact_correspondence_actWord_target hS a z' o' ho', h]
    exact ⟨key z z' h, key z' z h.symm⟩

/-- The classes of the contextual quotient are in bijection with the external classes, by the
labels of the states. -/
theorem exact_correspondence_exists_phi {S : ActionSystem.{u, v}} (hS : S.Correct) :
    ∃ φ : ∀ i, S.Cls i ≃ S.ContextClass i, ∀ i z, φ i (S.target i z) = S.contextClass i z := by
  let ψ : ∀ i, S.ContextClass i → S.Cls i := fun i =>
    Quot.lift (S.target i) (fun z z' h => (exact_correspondence_equiv_iff hS z z').1 h)
  have hbij : ∀ i, Function.Bijective (ψ i) := by
    intro i
    constructor
    · intro c c' h
      induction c using Quot.ind with | _ z =>
      induction c' using Quot.ind with | _ z' =>
      exact Quot.sound ((exact_correspondence_equiv_iff hS z z').2 h)
    · intro s
      obtain ⟨z, hz⟩ := S.target_surjective i s
      exact ⟨S.contextClass i z, hz⟩
  refine ⟨fun i => (Equiv.ofBijective (ψ i) (hbij i)).symm, ?_⟩
  intro i z
  rw [Equiv.symm_apply_eq]
  rfl

end
end LTIntRelease.LTInt.Ch8
