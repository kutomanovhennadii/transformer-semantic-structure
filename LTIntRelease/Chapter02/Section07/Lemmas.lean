/- Auxiliary lemmas for the proofs of Section 2.7 of the paper. They are not statements of the
paper; the statements are in `Section07.lean`. -/
import LTIntRelease.Chapter02.Section06.Lemmas
import LTIntRelease.Chapter02.Section07.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01 P01R
noncomputable section
universe u v w t z

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ### Definition 146. A system of contexts of the paper and its family of maps -/

/-! ### Theorem 147. Finite enumeration of the checks -/

/-- With finitely many types, carriers and constructors there are finitely many checks of
item 1 of Theorem 147. -/
theorem finite_elementaryTest (S : Signature.{u, v, w} Q C) [Finite Q] [∀ q, Finite (C q)]
    [∀ q, Finite (S.Op q)] : Finite (ElementaryTest S) := by
  let T := Σ t : Q, Σ f : S.Op t, Σ j : Fin (S.arity f),
    (∀ i, C (S.arg f i)) × C (S.arg f j) × C (S.arg f j)
  haveI : Finite T := inferInstance
  exact Finite.of_surjective
    (fun x : T => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ : ElementaryTest S))
    (fun τ => ⟨⟨τ.out, τ.op, τ.hole, τ.fixed, τ.left, τ.right⟩, rfl⟩)

/-- The condition of item 1 of Theorem 147 is the finite family of checks. -/
theorem elementary_condition_iff_tests (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q)
    (K : ContextSystem S) :
    (∀ q t (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
      ∀ a b : C q, KEquiv S O K q (some a) (some b) →
        KEquiv S O K t (E (some a)) (E (some b))) ↔
    ∀ τ : ElementaryTest S, τ.Holds O K := by
  constructor
  · intro h τ
    exact h _ _ (frame S τ.op τ.fixed τ.hole) (frame_isContextN S τ.op τ.fixed τ.hole)
      τ.left τ.right
  · intro h q t E hE a b hab
    cases hE with
    | cons f a' j D' n hD' =>
      cases hD'
      exact h ⟨_, f, j, a', a, b⟩ hab

/-- The equivalence of a system of contexts with finitely many contexts is a finite check. -/
theorem kEquiv_finite_check (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q)
    [Finite Q] [∀ q, Finite (C q)] (K : ContextSystem S) (q : Q) :
    ∃ F : Finset (Σ r, Option (C q) → Option (C r)),
      (∀ c, c ∈ F ↔ K.K q c.1 c.2) ∧
      ∀ x y, KEquiv S O K q x y ↔ ∀ c ∈ F, (c.2 x).map (O c.1) = (c.2 y).map (O c.1) := by
  classical
  haveI : ∀ r, Finite (Option (C q) → Option (C r)) := by
    intro r
    haveI := Fintype.ofFinite (C q)
    haveI := Fintype.ofFinite (C r)
    exact Pi.finite
  haveI : Finite (Σ r, Option (C q) → Option (C r)) := inferInstance
  refine ⟨(Set.toFinite {c : Σ r, Option (C q) → Option (C r) | K.K q c.1 c.2}).toFinset,
    fun c => by simp, fun x y => ?_⟩
  constructor
  · intro h c hc
    have hc' : K.K q c.1 c.2 := by simpa using hc
    exact h c.1 c.2 hc'
  · intro h r D hD
    exact h ⟨r, D⟩ (by simpa using hD)

/-- The system of compositions of at most `N` elementary contexts is finite. -/
theorem boundedSystem_finite_sigma (S : Signature.{u, v, w} Q C) [Finite Q]
    [∀ q, Finite (C q)] (N : ℕ) (q : Q) :
    Finite (Σ r, {D : Option (C q) → Option (C r) // (boundedSystem S N).K q r D}) := by
  haveI : ∀ r, Finite {D : Option (C q) → Option (C r) // (boundedSystem S N).K q r D} :=
    fun r => (boundedSystem_finite S N q r).to_subtype
  infer_instance

/-! ### Proposition 148. Finite separating subsystem -/

section Separating

/-- The observation of a context on a class: the observation on a representative. -/
def ctxObsClass (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q} (c : Ctx S q)
    (l : Quotient (contextEquiv_setoid S O q)) : Option (Y c.1) :=
  Ctx.obs S O c (some l.out)

theorem ctxObsClass_classOf (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    (c : Ctx S q) (a : C q) :
    ctxObsClass S O c (classOf S O q a) = Ctx.obs S O c (some a) :=
  ctx_obs_eq_of_equiv S O c (Quotient.exact (Quotient.out_eq (classOf S O q a)))

/-- The blocks of a set of classes under equal observation in all contexts of a finite family. -/
def blockSetoid (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    (M : Set (Quotient (contextEquiv_setoid S O q))) (K : Finset (Ctx S q)) : Setoid M where
  r α β := ∀ c ∈ K, ctxObsClass S O c α.1 = ctxObsClass S O c β.1
  iseqv := ⟨fun _ _ _ => rfl, fun h c hc => (h c hc).symm,
    fun h h' c hc => (h c hc).trans (h' c hc)⟩

/-- Partition refinement: a family of at most `k - r₀` additional contexts, together with the
identity, separates the classes met by `X`. -/
theorem exists_separating_system (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    (X : Set (C q)) (k r₀ : ℕ) (hk : (classOf S O q '' X).encard = k)
    (hr : (O q '' X).encard = r₀) :
    ∃ K : Finset (Ctx S q), Ctx.ident S q ∈ K ∧ r₀ + K.card ≤ k + 1 ∧
      ∀ x ∈ X, ∀ y ∈ X, (∀ c ∈ K, Ctx.obs S O c (some x) = Ctx.obs S O c (some y)) →
        ContextEquiv S O q (some x) (some y) := by
  classical
  set M : Set (Quotient (contextEquiv_setoid S O q)) := classOf S O q '' X with hM
  have hMfin : M.Finite := Set.finite_of_encard_eq_coe hk
  haveI : Finite M := hMfin.to_subtype
  have hMcard : Nat.card M = k := by
    rw [Set.Nat.card_coe_set_eq, Set.ncard_def, hk]
    simp
  have hOfin : (O q '' X).Finite := Set.finite_of_encard_eq_coe hr
  have hOcard : Nat.card (O q '' X) = r₀ := by
    rw [Set.Nat.card_coe_set_eq, Set.ncard_def, hr]
    simp
  let μ : Finset (Ctx S q) → ℕ := fun K => Nat.card (Quotient (blockSetoid S O M K))
  have hμle : ∀ K, μ K ≤ k := fun K => hMcard ▸ card_quot_le_card _
  let Sep : Finset (Ctx S q) → Prop := fun K =>
    ∀ x ∈ X, ∀ y ∈ X, (∀ c ∈ K, Ctx.obs S O c (some x) = Ctx.obs S O c (some y)) →
      ContextEquiv S O q (some x) (some y)
  -- the identity context separates by the immediate observations
  have hbase : r₀ ≤ μ {Ctx.ident S q} := by
    let g : M → (O q '' X) := fun α => ⟨O q α.1.out, by
      obtain ⟨x, hx, hxα⟩ := α.2
      refine ⟨x, hx, ?_⟩
      have h := classObs_classOf S O q x
      rw [hxα] at h
      exact h.symm⟩
    have hg : ∀ α β : M, (blockSetoid S O M {Ctx.ident S q}).r α β → g α = g β := by
      intro α β h
      have h' := h (Ctx.ident S q) (Finset.mem_singleton_self _)
      exact Subtype.ext (Option.some.inj h')
    have hsurj : Function.Surjective (Quotient.lift g hg) := by
      rintro ⟨v, x, hx, rfl⟩
      refine ⟨Quotient.mk _ ⟨classOf S O q x, ⟨x, hx, rfl⟩⟩, ?_⟩
      exact Subtype.ext (classObs_classOf S O q x)
    rw [← hOcard]
    exact Nat.card_le_card_of_surjective _ hsurj
  -- one step of the refinement
  have step : ∀ K : Finset (Ctx S q), Sep K ∨
      ∃ K1 : Finset (Ctx S q), K1.card = K.card + 1 ∧ (∀ c ∈ K, c ∈ K1) ∧ μ K + 1 ≤ μ K1 := by
    intro K
    by_cases hS : Sep K
    · exact Or.inl hS
    · right
      simp only [Sep, not_forall] at hS
      obtain ⟨x, hx, y, hy, hK, hne⟩ := hS
      simp only [ContextEquiv, not_forall] at hne
      obtain ⟨r, D, hD, hne⟩ := hne
      let c : Ctx S q := ⟨r, D, hD⟩
      have hc : Ctx.obs S O c (some x) ≠ Ctx.obs S O c (some y) := hne
      have hcK : c ∉ K := fun hcK => hc (hK c hcK)
      refine ⟨insert c K, Finset.card_insert_of_not_mem hcK,
        fun c' hc' => Finset.mem_insert_of_mem hc', ?_⟩
      have hrefine : ∀ α β : M, (blockSetoid S O M (insert c K)).r α β →
          (blockSetoid S O M K).r α β :=
        fun α β h c' hc' => h c' (Finset.mem_insert_of_mem hc')
      have hxM : classOf S O q x ∈ M := ⟨x, hx, rfl⟩
      have hyM : classOf S O q y ∈ M := ⟨y, hy, rfl⟩
      have hab : (blockSetoid S O M K).r ⟨_, hxM⟩ ⟨_, hyM⟩ := by
        intro c' hc'
        show ctxObsClass S O c' (classOf S O q x) = ctxObsClass S O c' (classOf S O q y)
        rw [ctxObsClass_classOf, ctxObsClass_classOf]
        exact hK c' hc'
      have hn : ¬ (blockSetoid S O M (insert c K)).r ⟨_, hxM⟩ ⟨_, hyM⟩ := by
        intro h
        have h' := h c (Finset.mem_insert_self _ _)
        change ctxObsClass S O c (classOf S O q x) = ctxObsClass S O c (classOf S O q y) at h'
        rw [ctxObsClass_classOf, ctxObsClass_classOf] at h'
        exact hc h'
      exact Nat.succ_le_of_lt (card_quot_lt_of_lt hrefine hab hn)
  have main : ∀ n : ℕ, ∀ K : Finset (Ctx S q), Ctx.ident S q ∈ K → r₀ + K.card ≤ μ K + 1 →
      k - μ K ≤ n → ∃ K' : Finset (Ctx S q), Ctx.ident S q ∈ K' ∧ r₀ + K'.card ≤ μ K' + 1 ∧
        Sep K' := by
    intro n
    induction n with
    | zero =>
      intro K hid hinv hn
      rcases step K with hS | ⟨K1, hcard, hsub, hmu⟩
      · exact ⟨K, hid, hinv, hS⟩
      · have := hμle K1
        omega
    | succ n ih =>
      intro K hid hinv hn
      rcases step K with hS | ⟨K1, hcard, hsub, hmu⟩
      · exact ⟨K, hid, hinv, hS⟩
      · have := hμle K1
        exact ih K1 (hsub _ hid) (by omega) (by omega)
  obtain ⟨K, hid, hinv, hS⟩ := main (k - μ {Ctx.ident S q}) {Ctx.ident S q}
    (Finset.mem_singleton_self _) (by simpa using Nat.add_le_add_right hbase 1) le_rfl
  exact ⟨K, hid, by have := hμle K; omega, hS⟩

end Separating

end

end LTIntRelease.LTInt.Ch2
