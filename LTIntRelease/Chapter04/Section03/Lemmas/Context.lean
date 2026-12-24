/- Helper lemmas of Section 4.3: contextual factors (349) and strong contextual descent (352). -/
import LTIntRelease.Chapter04.Section03.Definitions
import LTIntRelease.Chapter04.Core.Velocity

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w t

/-! ### Theorem 349 -/

section Factors
variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {𝒞 Y : Type*}
  (O : (∀ i, X i) → 𝒞 → Y)

theorem contextualFactor_congr {A : Finset ι} {x x' : ∀ i, X i} (h : ∀ i ∈ A, x i = x' i) :
    contextualFactor O A x = contextualFactor O A x' := by
  funext z c
  unfold contextualFactor
  congr 1
  funext i
  unfold overrideOn
  by_cases hi : i ∈ A
  · rw [if_pos hi, if_pos hi, h i hi]
  · rw [if_neg hi, if_neg hi]

theorem contextualFactor_replace {A U : Finset ι} (hAU : A ⊆ U) {w a' : ∀ i, X i}
    (h : contextualFactor O A w = contextualFactor O A a') :
    contextualFactor O U w = contextualFactor O U (overrideOn A a' w) := by
  funext z c
  have e1 : overrideOn U (overrideOn A a' w) z = overrideOn A a' (overrideOn U w z) := by
    funext i
    unfold overrideOn
    by_cases hiA : i ∈ A
    · simp [hiA, hAU hiA]
    · by_cases hiU : i ∈ U <;> simp [hiA, hiU]
  have e2 : overrideOn A w (overrideOn U w z) = overrideOn U w z := by
    funext i
    unfold overrideOn
    by_cases hiA : i ∈ A
    · simp [hiA, hAU hiA]
    · simp [hiA]
  have hc := congrFun (congrFun h (overrideOn U w z)) c
  unfold contextualFactor at hc ⊢
  rw [e1]
  rw [e2] at hc
  exact hc

theorem factor_disjoint_union {A B : Finset ι} (hAB : Disjoint A B) {a a' b b' : ∀ i, X i}
    (ha : contextualFactor O A a = contextualFactor O A a')
    (hb : contextualFactor O B b = contextualFactor O B b') :
    contextualFactor O (A ∪ B) (overrideOn A a b) =
      contextualFactor O (A ∪ B) (overrideOn A a' b') := by
  have s1 : contextualFactor O (A ∪ B) (overrideOn A a b) =
      contextualFactor O (A ∪ B) (overrideOn A a' b) := by
    have h1 : contextualFactor O A (overrideOn A a b) = contextualFactor O A a' := by
      rw [← ha]
      exact contextualFactor_congr O (fun i hi => by simp [overrideOn, hi])
    rw [contextualFactor_replace O Finset.subset_union_left h1]
    have e : overrideOn A a' (overrideOn A a b) = overrideOn A a' b := by
      funext i
      by_cases hi : i ∈ A <;> simp [overrideOn, hi]
    rw [e]
  have s2 : contextualFactor O (A ∪ B) (overrideOn A a' b) =
      contextualFactor O (A ∪ B) (overrideOn A a' b') := by
    have h2 : contextualFactor O B (overrideOn A a' b) = contextualFactor O B b' := by
      rw [← hb]
      refine contextualFactor_congr O (fun i hi => ?_)
      have hiA : i ∉ A := Finset.disjoint_right.1 hAB hi
      simp [overrideOn, hiA]
    rw [contextualFactor_replace O Finset.subset_union_right h2]
    refine contextualFactor_congr O (fun i hi => ?_)
    by_cases hiB : i ∈ B
    · have hiA : i ∉ A := Finset.disjoint_right.1 hAB hiB
      simp [overrideOn, hiB, hiA]
    · have hiA : i ∈ A := by
        rcases Finset.mem_union.1 hi with h | h
        · exact h
        · exact absurd h hiB
      simp [overrideOn, hiB, hiA]
  exact s1.trans s2

/-- Item 1 of Theorem 349. -/
theorem contextual_unique_map (A B : Finset ι) (hAB : Disjoint A B) :
    ∃! m : Set.range (contextualFactor O A) × Set.range (contextualFactor O B) →
        Set.range (contextualFactor O (A ∪ B)),
      ∀ a b, m (Set.rangeFactorization _ a, Set.rangeFactorization _ b) =
        Set.rangeFactorization _ (overrideOn A a b) := by
  classical
  let pa : Set.range (contextualFactor O A) → (∀ i, X i) := fun u => Classical.choose u.2
  have hpa : ∀ u, contextualFactor O A (pa u) = u.1 := fun u => Classical.choose_spec u.2
  let pb : Set.range (contextualFactor O B) → (∀ i, X i) := fun u => Classical.choose u.2
  have hpb : ∀ u, contextualFactor O B (pb u) = u.1 := fun u => Classical.choose_spec u.2
  let m : Set.range (contextualFactor O A) × Set.range (contextualFactor O B) →
      Set.range (contextualFactor O (A ∪ B)) :=
    fun uv => Set.rangeFactorization _ (overrideOn A (pa uv.1) (pb uv.2))
  have hm : ∀ a b, m (Set.rangeFactorization _ a, Set.rangeFactorization _ b) =
      Set.rangeFactorization _ (overrideOn A a b) := by
    intro a b
    apply Subtype.ext
    exact factor_disjoint_union O hAB (hpa (Set.rangeFactorization _ a))
      (hpb (Set.rangeFactorization _ b))
  refine ⟨m, hm, fun m' hm' => ?_⟩
  funext uv
  obtain ⟨u, v⟩ := uv
  obtain ⟨a, rfl⟩ := Set.surjective_onto_range u
  obtain ⟨b, rfl⟩ := Set.surjective_onto_range v
  rw [hm' a b, hm a b]

/-- Item 2 of Theorem 349. -/
theorem contextual_coherence
    (m : ∀ A B : Finset ι, Disjoint A B → Set.range (contextualFactor O A) ×
      Set.range (contextualFactor O B) → Set.range (contextualFactor O (A ∪ B)))
    (hm : ∀ A B h a b, m A B h (Set.rangeFactorization _ a, Set.rangeFactorization _ b) =
      Set.rangeFactorization _ (overrideOn A a b)) :
    (∀ A B h u v, (m A B h (u, v)).1 = (m B A h.symm (v, u)).1) ∧
    (∀ A B C (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) u v w,
      (m (A ∪ B) C (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩) (m A B hAB (u, v), w)).1 =
      (m A (B ∪ C) (Finset.disjoint_union_right.2 ⟨hAB, hAC⟩) (u, m B C hBC (v, w))).1) ∧
    (∀ A u e, (m A ∅ (Finset.disjoint_empty_right A) (u, e)).1 = u.1) ∧
    (∀ A u e, (m ∅ A (Finset.disjoint_empty_left A) (e, u)).1 = u.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B h u v
    obtain ⟨a, rfl⟩ := Set.surjective_onto_range u
    obtain ⟨b, rfl⟩ := Set.surjective_onto_range v
    rw [hm A B h a b, hm B A h.symm b a]
    show contextualFactor O (A ∪ B) (overrideOn A a b) =
      contextualFactor O (B ∪ A) (overrideOn B b a)
    rw [Finset.union_comm B A]
    refine contextualFactor_congr O (fun i hi => ?_)
    by_cases hiA : i ∈ A
    · have hiB : i ∉ B := Finset.disjoint_left.1 h hiA
      simp [overrideOn, hiA, hiB]
    · have hiB : i ∈ B := by
        rcases Finset.mem_union.1 hi with h' | h'
        · exact absurd h' hiA
        · exact h'
      simp [overrideOn, hiA, hiB]
  · intro A B C hAB hAC hBC u v w
    obtain ⟨a, rfl⟩ := Set.surjective_onto_range u
    obtain ⟨b, rfl⟩ := Set.surjective_onto_range v
    obtain ⟨c, rfl⟩ := Set.surjective_onto_range w
    rw [hm A B hAB a b, hm (A ∪ B) C _ _ c, hm B C hBC b c, hm A (B ∪ C) _ a _]
    show contextualFactor O ((A ∪ B) ∪ C) _ = contextualFactor O (A ∪ (B ∪ C)) _
    rw [Finset.union_assoc]
    refine contextualFactor_congr O (fun i hi => ?_)
    by_cases hA : i ∈ A
    · simp [overrideOn, hA]
    · by_cases hB : i ∈ B
      · simp [overrideOn, hA, hB]
      · simp [overrideOn, hA, hB]
  · intro A u e
    obtain ⟨a, rfl⟩ := Set.surjective_onto_range u
    obtain ⟨b, rfl⟩ := Set.surjective_onto_range e
    rw [hm A ∅ _ a b]
    show contextualFactor O (A ∪ ∅) (overrideOn A a b) = contextualFactor O A a
    rw [Finset.union_empty]
    exact contextualFactor_congr O (fun i hi => by simp [overrideOn, hi])
  · intro A u e
    obtain ⟨a, rfl⟩ := Set.surjective_onto_range u
    obtain ⟨b, rfl⟩ := Set.surjective_onto_range e
    rw [hm ∅ A _ b a]
    show contextualFactor O (∅ ∪ A) (overrideOn ∅ b a) = contextualFactor O A a
    rw [Finset.empty_union]
    exact contextualFactor_congr O (fun i hi => by simp [overrideOn])

/-- Item 3 of Theorem 349. -/
theorem contextual_cover {m : ℕ} (A : Fin m → Finset ι) (x x' : ∀ i, X i)
    (hloc : ∀ j, contextualFactor O (A j) x = contextualFactor O (A j) x')
    (hov : ∀ j k, j ≠ k → ∀ i ∈ A j ∩ A k, x i = x' i) :
    contextualFactor O (Finset.univ.biUnion A) x =
      contextualFactor O (Finset.univ.biUnion A) x' := by
  classical
  have key : ∀ J : Finset (Fin m), contextualFactor O (Finset.univ.biUnion A)
      (overrideOn (J.biUnion A) x' x) = contextualFactor O (Finset.univ.biUnion A) x := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have : overrideOn ((∅ : Finset (Fin m)).biUnion A) x' x = x := by
        funext i
        simp [overrideOn]
      rw [this]
    | @insert j J hj ih =>
      have hy : overrideOn ((insert j J).biUnion A) x' x =
          overrideOn (A j) x' (overrideOn (J.biUnion A) x' x) := by
        funext i
        by_cases h1 : i ∈ A j <;> by_cases h2 : i ∈ J.biUnion A <;>
          simp [overrideOn, Finset.biUnion_insert, h1, h2]
      have hsub : A j ⊆ Finset.univ.biUnion A := fun i hi =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hi⟩
      have hAj : contextualFactor O (A j) (overrideOn (J.biUnion A) x' x) =
          contextualFactor O (A j) x' := by
        rw [← hloc j]
        refine contextualFactor_congr O (fun i hi => ?_)
        by_cases h2 : i ∈ J.biUnion A
        · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 h2
          have hkj : j ≠ k := fun e => hj (e ▸ hk)
          have := hov j k hkj i (Finset.mem_inter.2 ⟨hi, hik⟩)
          simp [overrideOn, h2, this]
        · simp [overrideOn, h2]
      rw [hy]
      exact (contextualFactor_replace O hsub hAj).symm.trans ih
  rw [← key Finset.univ]
  exact (contextualFactor_congr O (fun i hi => by simp [overrideOn, hi])).symm

/-- Item 4 of Theorem 349: local factors alone are in general insufficient. -/
theorem contextual_insufficient :
    ∃ (ι' : Type) (_ : DecidableEq ι') (X' : ι' → Type) (𝒞' Y' : Type)
        (O' : (∀ i, X' i) → 𝒞' → Y') (A B : Finset ι') (x x' : ∀ i, X' i),
      contextualFactor O' A x = contextualFactor O' A x' ∧
      contextualFactor O' B x = contextualFactor O' B x' ∧
      contextualFactor O' (A ∪ B) x ≠ contextualFactor O' (A ∪ B) x' := by
  refine ⟨Fin 3, inferInstance, fun _ => Bool, Unit, Bool,
    fun x _ => xor (xor (x 0) (x 1)) (x 2), {0, 1}, {1, 2}, fun _ => false, fun _ => true,
    ?_, ?_, ?_⟩
  · funext z c
    simp [contextualFactor, overrideOn]
  · funext z c
    simp [contextualFactor, overrideOn]
  · intro h
    have := congrFun (congrFun h (fun _ => false)) ()
    simp [contextualFactor, overrideOn] at this

end Factors

/-! ### Proposition 352 -/

section Signatures
open LTIntRelease.LTInt.P01
variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
  (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q)

theorem contextEquiv_strongCongruence :
    StrongCongruence S (fun q a b => ContextEquiv S O q (some a) (some b)) := by
  refine ⟨fun q => (contextEquiv_setoid S O q).iseqv, ?_⟩
  intro q f a b h
  have he := contextEquiv_strong S O f a b h
  have hd := contextEquiv_defined S O he
  cases ha : S.run f a with
  | none =>
    cases hb : S.run f b with
    | none => exact True.intro
    | some y => rw [ha, hb] at hd; simp at hd
  | some x =>
    cases hb : S.run f b with
    | none => rw [ha, hb] at hd; simp at hd
    | some y =>
      rw [ha, hb] at he
      exact he

theorem contextEquiv_observation (q : Q) (a b : C q)
    (h : ContextEquiv S O q (some a) (some b)) : O q a = O q b :=
  Option.some.inj (contextEquiv_observe S O h)

theorem induced_unique {q : Q} (f : S.Op q) :
    ∃! g : (∀ i, Quotient (contextEquiv_setoid S O (S.arg f i))) →
        Option (Quotient (contextEquiv_setoid S O q)),
      ∀ a, g (fun i => Quotient.mk _ (a i)) =
        (S.run f a).map (Quotient.mk (contextEquiv_setoid S O q)) := by
  have hq : Function.Surjective (fun a : (∀ i, C (S.arg f i)) =>
      fun i => Quotient.mk (contextEquiv_setoid S O (S.arg f i)) (a i)) := by
    intro s
    exact ⟨fun i => (s i).out, funext fun i => Quotient.out_eq (s i)⟩
  refine (P03.velocity_factors_iff _ _ hq).1 ?_
  intro a b hab
  apply quotient_operation_wellDefined S O f a b
  intro i
  exact Quotient.exact (congrFun hab i)

theorem inducedOp_mk {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) :
    inducedOp S O f (fun i => Quotient.mk _ (a i)) =
      (S.run f a).map (Quotient.mk (contextEquiv_setoid S O q)) := by
  unfold inducedOp
  apply quotient_operation_wellDefined S O f
  intro i
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (contextEquiv_setoid S O (S.arg f i)) (a i)))

theorem replaceArg_map {I : Type*} {A B : I → Type*} (φ : ∀ i, A i → B i) (a : ∀ i, A i)
    (j : I) (x : A j) :
    replaceArg (fun i => φ i (a i)) j (φ j x) = fun i => φ i (replaceArg a j x i) := by
  funext i
  by_cases h : j = i
  · subst h
    rw [replaceArg_same, replaceArg_same]
  · rw [replaceArg_other _ j i _ h, replaceArg_other _ j i _ h]

theorem induced_composition {r : Q} (g : S.Op r) (j : Fin (S.arity g)) (f : S.Op (S.arg g j))
    (a : ∀ i, C (S.arg g i)) (b : ∀ i, C (S.arg f i)) :
    ((S.run f b).bind (fun x => S.run g (replaceArg a j x))).map
        (Quotient.mk (contextEquiv_setoid S O r)) =
      (inducedOp S O f (fun i => Quotient.mk _ (b i))).bind (fun s =>
        inducedOp S O g (replaceArg (fun i => Quotient.mk _ (a i)) j s)) := by
  rw [inducedOp_mk]
  cases hb : S.run f b with
  | none => rfl
  | some x =>
    have := replaceArg_map (fun i (c : C (S.arg g i)) =>
      Quotient.mk (contextEquiv_setoid S O (S.arg g i)) c) a j x
    show (S.run g (replaceArg a j x)).map (Quotient.mk (contextEquiv_setoid S O r)) =
      inducedOp S O g (replaceArg (fun i => Quotient.mk _ (a i)) j
        (Quotient.mk (contextEquiv_setoid S O (S.arg g j)) x))
    rw [this, inducedOp_mk]

end Signatures

end
end LTIntRelease.LTInt.Ch4
