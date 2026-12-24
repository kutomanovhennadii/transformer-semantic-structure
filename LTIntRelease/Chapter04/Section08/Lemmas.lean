/- Lemmas of Section 4.8 (Chapter 4): the canonical operational system and its uniqueness, weak descent, the
example of a joint factor that is stronger than the separate factors (Theorem 444), and the inclusion of the
algebras of two factors (Lemma 445). -/
import LTIntRelease.Chapter04.Section01
import LTIntRelease.Chapter04.Section02
import LTIntRelease.Chapter04.Section08.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w

/-- Inclusion of the algebras of two factors is the reverse inclusion of the equality relations. -/
theorem factorAlgebra_subset_iff {D : Type u} {Z : Type v} {Q : Type w} (P : D → Z) (S : D → Q) :
    (factorAlgebra P : Set (D → ℝ)) ⊆ (factorAlgebra S : Set (D → ℝ)) ↔
      eqRel S ≤ eqRel P := by
  classical
  rw [eqRel_le_iff]
  constructor
  · intro hsub a b hab
    by_contra hne
    have hmem : (fun x => if P x = P a then (1 : ℝ) else 0) ∈ factorAlgebra P := by
      intro x y hxy
      simp only [hxy]
    have h := hsub hmem a b hab
    have hba : ¬ P b = P a := fun h => hne h.symm
    simp [hba] at h
  · intro h f hf a b hab
    exact hf a b (h a b hab)

/-- The canonical system of the maximal common factors of Definition 311. -/
def canonicalSystem (A : OperationalData.{u}) : OperationalSystem A where
  K q S J := CommonFactor (A.jointI q S) (A.jointR q J)
  k q S J := commonMap (A.jointI q S) (A.jointR q J)
  surjective q S J := commonMap_surjective _ _
  common q S J := (isCommonFactor_iff _ _ _).2 fun _ _ h => h
  maximal q S J _ H hH := (accessibleThrough_iff _ _).2 ((isCommonFactor_iff _ _ H).1 hH)

variable {A : OperationalData.{u}}

lemma system_fibers (𝒦 : OperationalSystem A) (q : A.Ty) (S : Set (A.Cl q)) (J : Set (A.Ob q))
    (a b : A.D q) : 𝒦.k q S J a = 𝒦.k q S J b ↔
      commonMap (A.jointI q S) (A.jointR q J) a = commonMap (A.jointI q S) (A.jointR q J) b :=
  ⟨(accessibleThrough_iff _ _).1 (𝒦.maximal q S J _ _ ((canonicalSystem A).common q S J)) a b,
    (isCommonFactor_iff _ _ _).1 (𝒦.common q S J) a b⟩

lemma system_eqRel (𝒦 : OperationalSystem A) (q : A.Ty) (S : Set (A.Cl q)) (J : Set (A.Ob q)) :
    eqRel (𝒦.k q S J) = commonSetoid (A.jointI q S) (A.jointR q J) :=
  Setoid.ext fun a b => (system_fibers 𝒦 q S J a b).trans (commonMap_eq_iff _ _ a b)

lemma system_algebra (𝒦 : OperationalSystem A) (q : A.Ty) (S : Set (A.Cl q)) (J : Set (A.Ob q)) :
    factorAlgebra (𝒦.k q S J) = factorAlgebra (commonMap (A.jointI q S) (A.jointR q J)) := by
  ext h
  rw [mem_factorAlgebra_iff, mem_factorAlgebra_iff]
  exact forall_congr' fun a => forall_congr' fun b => imp_congr (system_fibers 𝒦 q S J a b) Iff.rfl

/-- Two surjective maps with the same fibers differ by a bijection. -/
lemma exists_equiv_of_fibers {D K K' : Type*} (p : D → K) (p' : D → K') (hp : Function.Surjective p)
    (hp' : Function.Surjective p') (h : ∀ a b, p a = p b ↔ p' a = p' b) :
    ∃ φ : K ≃ K', ∀ d, φ (p d) = p' d := by
  have key : ∀ d, p' (Function.surjInv hp (p d)) = p' d := fun d =>
    (h _ _).1 (Function.surjInv_eq hp (p d))
  refine ⟨Equiv.ofBijective (fun x => p' (Function.surjInv hp x)) ⟨?_, ?_⟩, key⟩
  · intro x y hxy
    have h1 := (h _ _).2 hxy
    rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at h1
  · intro y
    obtain ⟨d, rfl⟩ := hp' y
    exact ⟨p d, key d⟩

theorem typed_iso_unique (𝒦 𝒦' : OperationalSystem A) :
    ∃! φ : ∀ q S J, 𝒦.K q S J ≃ 𝒦'.K q S J, IsTypedIso 𝒦 𝒦' φ := by
  have h : ∀ q S J, ∃ φ : 𝒦.K q S J ≃ 𝒦'.K q S J, ∀ d, φ (𝒦.k q S J d) = 𝒦'.k q S J d :=
    fun q S J => exists_equiv_of_fibers _ _ (𝒦.surjective q S J) (𝒦'.surjective q S J)
      fun a b => (system_fibers 𝒦 q S J a b).trans (system_fibers 𝒦' q S J a b).symm
  choose φ hφ using h
  refine ⟨φ, ⟨hφ, ?_, ?_⟩, ?_⟩
  · intro q S S' J J' s s' hs hs' x
    obtain ⟨d, rfl⟩ := 𝒦.surjective q S' J' x
    rw [hs, hφ, hφ, hs']
  · intro o c f f' hf hf' a
    rw [hf a, hf' a, Option.map_map]
    congr 1
    funext d
    exact (hφ _ _ _ d).symm
  · intro ψ hψ
    funext q S J
    refine Equiv.ext fun x => ?_
    obtain ⟨d, rfl⟩ := 𝒦.surjective q S J x
    rw [hψ.1, hφ]

/-- Weak descent: only the pairs of defined results are compared. -/
lemma weak_descent_iff {C P Y T : Type*} (Q : C → P) (F : C → Option Y) (r : Y → T) :
    (∃ f : Set.range Q → Option T,
        ∀ x y, F x = some y → f (Set.rangeFactorization Q x) = some (r y)) ↔
      ∀ x x' y y', Q x = Q x' → F x = some y → F x' = some y' → r y = r y' := by
  classical
  constructor
  · rintro ⟨f, hf⟩ x x' y y' hQ hy hy'
    have e : Set.rangeFactorization Q x = Set.rangeFactorization Q x' := Subtype.ext hQ
    have h1 := hf x y hy
    rw [e, hf x' y' hy'] at h1
    exact (Option.some.inj h1).symm
  · intro h
    refine ⟨fun s => if hs : ∃ t, ∃ x y, Q x = s.1 ∧ F x = some y ∧ r y = t then
      some (Classical.choose hs) else none, fun x y hy => ?_⟩
    have hs : ∃ t, ∃ x' y', Q x' = (Set.rangeFactorization Q x).1 ∧ F x' = some y' ∧ r y' = t :=
      ⟨r y, x, y, rfl, hy, rfl⟩
    obtain ⟨x', y', h1, h2, h3⟩ := Classical.choose_spec hs
    simp only [hs, dite_true]
    rw [← h3]
    exact congrArg some (h x' x y' y h1 h2 hy)

/-- The composition of induced operations is induced by the composition. -/
lemma induced_comp {C P Y T W V : Type*} {Q : C → P} {F : C → Option Y} {r : Y → T}
    {f : P → Option T} {G : Y → Option W} {r' : W → V} {g : T → Option V} (hf : IsInduced Q F r f)
    (hg : IsInduced r G r' g) :
    IsInduced Q (fun x => (F x).bind G) r' (fun p => (f p).bind g) := by
  intro x
  show (f (Q x)).bind g = ((F x).bind G).map r'
  rw [hf x]
  cases F x with
  | none => rfl
  | some y => exact hg y

/-- The joint factor is in general strictly stronger than the collection of the separate factors: on the four
pairs of bits with the classifier `a xor b` and the observations `a`, `b`. -/
lemma joint_stronger_example :
    ∃ (I : Bool × Bool → Bool) (R : Fin 2 → Bool × Bool → Bool),
      ¬ AccessibleThrough (fun d (j : Fin 2) => commonMap I (R j) d)
        (commonMap I (jointObs (Y := fun _ => Bool) R Set.univ)) := by
  let I : Bool × Bool → Bool := fun d => xor d.1 d.2
  let R : Fin 2 → Bool × Bool → Bool := fun j d => if j = 0 then d.1 else d.2
  refine ⟨I, R, fun h => ?_⟩
  have h1 : ∀ j, commonMap I (R j) (true, true) = commonMap I (R j) (true, false) := by
    intro j
    rw [commonMap_eq_iff]
    by_cases hj : j = 0
    · exact eqRel_le_commonSetoid_right I (R j) (show R j _ = R j _ by simp [R, hj])
    · exact (commonSetoid I (R j)).iseqv.trans
        (eqRel_le_commonSetoid_left I (R j) (show I (true, true) = I (false, false) from rfl))
        (eqRel_le_commonSetoid_right I (R j) (show R j _ = R j _ by simp [R, hj]))
  have h2 := (accessibleThrough_iff _ _).1 h (true, true) (true, false) (funext h1)
  rw [commonMap_eq_iff] at h2
  have h3 : commonSetoid I (jointObs (Y := fun _ => Bool) R Set.univ) ≤ eqRel I := by
    refine sup_le le_rfl fun a b hab => ?_
    have hab' : jointObs (Y := fun _ => Bool) R Set.univ a =
        jointObs (Y := fun _ => Bool) R Set.univ b := hab
    have e0 : a.1 = b.1 := congrFun hab' ⟨0, trivial⟩
    have e1 : a.2 = b.2 := congrFun hab' ⟨1, trivial⟩
    show I a = I b
    rw [Prod.ext e0 e1]
  have h4 : I (true, true) = I (true, false) := h3 h2
  exact Bool.noConfusion h4

end
end LTIntRelease.LTInt.Ch4
