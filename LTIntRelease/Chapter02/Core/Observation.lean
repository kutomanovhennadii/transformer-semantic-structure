/- Language and semantic patterns.
Related numbered paper statements: 84, 85, 86, 87, 96, 114, 202, 206, 207, 208, 209, 210, 211, 239, 388, 394, 427, 429. -/
import LTIntRelease.Chapter02.Core.Patterns

namespace LTIntRelease.LTInt.P01
noncomputable section
universe u v w t

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

noncomputable def replaceArg {I : Type*} {A : I → Type*}
    (a : ∀ i, A i) (j : I) (b : A j) : ∀ i, A i := by
  classical
  exact fun i => if h : j = i then h ▸ b else a i

/- Paper statement 209 (partial). -/
theorem replaceArg_same {I : Type*} {A : I → Type*}
    (a : ∀ i, A i) (j : I) (b : A j) : replaceArg a j b j = b := by
  classical
  simp [replaceArg]

/- Paper statement 209 (partial). -/
theorem replaceArg_other {I : Type*} {A : I → Type*}
    (a : ∀ i, A i) (j i : I) (b : A j) (h : j ≠ i) :
    replaceArg a j b i = a i := by
  classical
  simp [replaceArg,h]

/- Paper statement 84 (full). -/
def frame (S : Signature.{u,v,w} Q C) {q : Q} (f : S.Op q)
    (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f)) :
    Option (C (S.arg f j)) → Option (C q) :=
  fun x => x.bind (fun b => S.run f (replaceArg a j b))

-- Generated one-hole contexts, not arbitrary functions with an oracle.
/- Paper statements 84 (full), 210 (partial). -/
inductive IsContext (S : Signature.{u,v,w} Q C) :
    (q r : Q) → (Option (C q) → Option (C r)) → Prop
  | ident (q) : IsContext S q q id
  | cons {r s} (f : S.Op r) (a : ∀ i, C (S.arg f i))
      (j : Fin (S.arity f)) (D : Option (C r) → Option (C s))
      (hD : IsContext S r s D) :
      IsContext S (S.arg f j) s (D ∘ frame S f a j)

theorem context_strict (S : Signature.{u,v,w} Q C) {q r}
    {D : Option (C q) → Option (C r)} (hD : IsContext S q r D) :
    D none = none := by
  induction hD with
  | ident => rfl
  | cons f a j D hD ih => simpa [Function.comp_def,frame] using ih

/- Paper statements 84 (full), 96 (partial), 210 (partial). -/
def ContextEquiv (S : Signature.{u,v,w} Q C) (O : ∀ q, C q → Y q)
    (q : Q) (a b : Option (C q)) : Prop :=
  ∀ r (D : Option (C q) → Option (C r)), IsContext S q r D →
    (D a).map (O r) = (D b).map (O r)

theorem contextEquiv_refl (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (q : Q) (a : Option (C q)) :
    ContextEquiv S O q a a := fun _ _ _ => rfl

theorem contextEquiv_symm (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (q : Q) {a b : Option (C q)}
    (h : ContextEquiv S O q a b) : ContextEquiv S O q b a :=
  fun r D hD => (h r D hD).symm

theorem contextEquiv_trans (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (q : Q) {a b c : Option (C q)}
    (h : ContextEquiv S O q a b) (h' : ContextEquiv S O q b c) :
    ContextEquiv S O q a c := fun r D hD => (h r D hD).trans (h' r D hD)

/- Paper statements 84 (full), 85 (full), 96 (partial), 210 (partial). -/
def contextEquiv_setoid (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (q : Q) : Setoid (C q) where
  r a b := ContextEquiv S O q (some a) (some b)
  iseqv := ⟨fun a => contextEquiv_refl S O q (some a),
    fun h => contextEquiv_symm S O q h,
    fun h h' => contextEquiv_trans S O q h h'⟩

/- Paper statement 85 (full). -/
theorem contextEquiv_observe (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} {a b : Option (C q)}
    (h : ContextEquiv S O q a b) : a.map (O q) = b.map (O q) :=
  h q id (.ident q)

/- Paper statements 85 (full), 207 (full), 211 (partial). -/
theorem contextEquiv_defined (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} {a b : Option (C q)}
    (h : ContextEquiv S O q a b) : a.isSome = b.isSome := by
  have h' := contextEquiv_observe S O h
  cases a <;> cases b <;> simp_all

theorem contextEquiv_frame (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} (f : S.Op q)
    (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f))
    {x y : C (S.arg f j)}
    (h : ContextEquiv S O _ (some x) (some y)) :
    ContextEquiv S O q (S.run f (replaceArg a j x))
      (S.run f (replaceArg a j y)) := by
  intro r D hD
  exact h r (D ∘ frame S f a j) (.cons f a j D hD)

noncomputable def mixedArgs {I : Type*} {A : I → Type*}
    (J : Finset I) (a b : ∀ i, A i) : ∀ i, A i := by
  classical
  exact fun i => if i ∈ J then b i else a i

/- Paper statements 85 (full), 114 (full), 207 (full), 209 (partial), 211 (partial), 239 (partial), 394 (partial), 427 (partial). -/
theorem contextEquiv_strong (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} (f : S.Op q)
    (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, ContextEquiv S O _ (some (a i)) (some (b i))) :
    ContextEquiv S O q (S.run f a) (S.run f b) := by
  classical
  have step : ∀ J : Finset (Fin (S.arity f)),
      ContextEquiv S O q (S.run f a) (S.run f (mixedArgs J a b)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have he : mixedArgs (∅ : Finset (Fin (S.arity f))) a b = a := by
        funext i
        simp [mixedArgs]
      rw [he]
      exact contextEquiv_refl S O q _
    | @insert j J hj ih =>
      let m := mixedArgs J a b
      have h1 : replaceArg m j (a j) = m := by
        funext i
        by_cases hi : j = i
        · subst i
          simp [m,replaceArg,mixedArgs,hj]
        · exact replaceArg_other m j i (a j) hi
      have h2 : replaceArg m j (b j) = mixedArgs (insert j J) a b := by
        funext i
        by_cases hi : j = i
        · subst i
          simp [replaceArg,mixedArgs]
        · rw [replaceArg_other m j i (b j) hi]
          simp [m,mixedArgs,hi,Ne.symm hi]
      have hs := contextEquiv_frame S O f m j (h j)
      rw [h1,h2] at hs
      exact contextEquiv_trans S O q ih hs
  have hu : mixedArgs (Finset.univ : Finset (Fin (S.arity f))) a b = b := by
    funext i
    simp [mixedArgs]
  simpa only [hu] using step Finset.univ

-- Strong congruence on defined values, extended strictly with one undefined class.
/- Paper statements 207 (full), 239 (partial). -/
def LiftRel {A : Type*} (E : A → A → Prop) : Option A → Option A → Prop
  | none, none => True
  | some a, some b => E a b
  | _, _ => False

/- Paper statement 239 (partial). -/
def StrongCongruence (S : Signature.{u,v,w} Q C)
    (E : ∀ q, C q → C q → Prop) : Prop :=
  (∀ q, Equivalence (E q)) ∧
  ∀ q (f : S.Op q) (a b : ∀ i, C (S.arg f i)),
    (∀ i, E _ (a i) (b i)) → LiftRel (E q) (S.run f a) (S.run f b)

theorem liftRel_map {A B : Type*} {E : A → A → Prop} (O : A → B)
    (hO : ∀ a b, E a b → O a = O b) {a b : Option A}
    (h : LiftRel E a b) : a.map O = b.map O := by
  cases a <;> cases b <;> simp_all [LiftRel]
  exact hO _ _ h

/- Paper statements 85 (full), 211 (partial). -/
theorem contextEquiv_greatest (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (E : ∀ q, C q → C q → Prop)
    (hE : StrongCongruence S E) (hO : ∀ q a b, E q a b → O q a = O q b)
    {q} {a b : C q} (hab : E q a b) :
    ContextEquiv S O q (some a) (some b) := by
  have aux : ∀ q r (D : Option (C q) → Option (C r)), IsContext S q r D →
      ∀ x y, LiftRel (E q) x y → LiftRel (E r) (D x) (D y) := by
    intro q r D hD
    induction hD with
    | ident => exact fun x y h => h
    | cons f a j D hD ih =>
      intro x y h
      apply ih
      cases x with
      | none =>
        cases y <;> simp_all [frame,LiftRel,Function.comp_def]
      | some x =>
        cases y with
        | none => simp [LiftRel] at h
        | some y =>
          apply hE.2
          intro i
          by_cases hi : j = i
          · subst i
            simpa [replaceArg,LiftRel] using h
          · rw [replaceArg_other a j i x hi,replaceArg_other a j i y hi]
            exact (hE.1 _).refl _
  intro r D hD
  exact liftRel_map (O r) (hO r) (aux q r D hD _ _ hab)

/- Paper statements 85 (full), 96 (partial), 114 (full), 207 (full), 209 (partial), 211 (partial), 427 (partial). -/
theorem quotient_operation_wellDefined (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} (f : S.Op q)
    (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, ContextEquiv S O _ (some (a i)) (some (b i))) :
    (S.run f a).map (fun x => Quotient.mk (contextEquiv_setoid S O q) x) =
      (S.run f b).map (fun x => Quotient.mk (contextEquiv_setoid S O q) x) := by
  have he := contextEquiv_strong S O f a b h
  have hd := contextEquiv_defined S O he
  cases ha : S.run f a with
  | none =>
    cases hb : S.run f b with
    | none => rfl
    | some y => simp [ha,hb] at hd
  | some x =>
    cases hb : S.run f b with
    | none => simp [ha,hb] at hd
    | some y =>
      apply congrArg some
      apply Quotient.sound
      simpa only [ha,hb] using he

/- Paper statement 86 (full). -/
theorem sufficient_iff_kernel (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} {H : Type*} (h : C q → H) :
    (∀ a b, h a = h b → ∀ r D, IsContext S q r D →
       (D (some a)).map (O r) = (D (some b)).map (O r)) ↔
    (∀ a b, h a = h b → ContextEquiv S O q (some a) (some b)) := Iff.rfl

/- Paper statements 86 (full), 202 (partial), 388 (partial), 394 (partial), 429 (partial). -/
theorem sufficient_factor_exists_unique (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} {H : Type*} (h : C q → H) :
    (∀ a b, h a = h b → ContextEquiv S O q (some a) (some b)) ↔
    ∃! g : Set.range h → Quotient (contextEquiv_setoid S O q),
      ∀ a, g ⟨h a,⟨a,rfl⟩⟩ = Quotient.mk (contextEquiv_setoid S O q) a := by
  classical
  constructor
  · intro hs
    let g : Set.range h → Quotient (contextEquiv_setoid S O q) :=
      fun y => Quotient.mk _ (Classical.choose y.property)
    have hg : ∀ a, g ⟨h a,⟨a,rfl⟩⟩ = Quotient.mk (contextEquiv_setoid S O q) a := by
      intro a
      apply Quotient.sound
      exact hs _ _ (Classical.choose_spec (show h a ∈ Set.range h from ⟨a,rfl⟩))
    refine ⟨g,hg,?_⟩
    intro g' hg'
    funext y
    rcases y with ⟨y,⟨a,rfl⟩⟩
    exact (hg' a).trans (hg a).symm
  · rintro ⟨g,hg,_⟩ a b hab
    change (contextEquiv_setoid S O q).r a b
    apply Quotient.exact
    rw [← hg a,← hg b]
    exact congrArg g (Subtype.ext hab)

/- Paper statements 86 (full), 202 (partial). -/
theorem factor_surjective (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} {H : Type*} (h : C q → H)
    (g : Set.range h → Quotient (contextEquiv_setoid S O q))
    (hg : ∀ a, g ⟨h a,⟨a,rfl⟩⟩ = Quotient.mk (contextEquiv_setoid S O q) a) :
    Function.Surjective g := by
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact ⟨⟨h a,⟨a,rfl⟩⟩,hg a⟩

/- Paper statement 87 (full). -/
theorem finer_context_equiv {Y' : Q → Type*} (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (g : ∀ q, Y q → Y' q) {q} {a b : Option (C q)}
    (h : ContextEquiv S O q a b) :
    ContextEquiv S (fun q x => g q (O q x)) q a b := by
  intro r D hD
  have hh := congrArg (Option.map (g r)) (h r D hD)
  simpa only [Option.map_map, Function.comp_def] using hh

/- Paper statements 87 (full), 96 (partial). -/
def observationFactor {Y' : Q → Type*} (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) (g : ∀ q, Y q → Y' q) (q : Q) :
    Quotient (contextEquiv_setoid S O q) →
    Quotient (contextEquiv_setoid S (fun q x => g q (O q x)) q) :=
  Quotient.lift (fun a => Quotient.mk _ a) (fun _ _ h =>
    Quotient.sound (finer_context_equiv S O g h))

/- Paper statement 87 (full). -/
theorem observation_factor_surjective {Y' : Q → Type*}
    (S : Signature.{u,v,w} Q C) (O : ∀ q, C q → Y q)
    (g : ∀ q, Y q → Y' q) (q : Q) :
    Function.Surjective (observationFactor S O g q) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact ⟨Quotient.mk _ a,rfl⟩

/- Paper statement 206 (partial). -/
theorem collision_no_decoder {A B R : Type*} (observe : A → B) (answer : A → R)
    {a b : A} (hObs : observe a = observe b) (hAns : answer a ≠ answer b) :
    ¬ ∃ decode : B → R, ∀ x, decode (observe x) = answer x := by
  rintro ⟨decode, hd⟩
  exact hAns ((hd a).symm.trans ((congrArg decode hObs).trans (hd b)))

theorem collision_probability_bound (p q : ℝ) (h : p + q ≤ 1) :
    min p q ≤ (1 / 2 : ℝ) := by
  by_cases hp : p ≤ q
  · rw [min_eq_left hp]
    linarith
  · rw [min_eq_right (le_of_not_ge hp)]
    linarith

/- Paper statement 86 (full). -/
theorem sufficient_card_bound (S : Signature.{u,v,w} Q C)
    (O : ∀ q, C q → Y q) {q} {H : Type*} (h : C q → H)
    [Fintype (Set.range h)] [Fintype (Quotient (contextEquiv_setoid S O q))]
    (g : Set.range h → Quotient (contextEquiv_setoid S O q))
    (hg : ∀ a, g ⟨h a,⟨a,rfl⟩⟩ = Quotient.mk (contextEquiv_setoid S O q) a) :
    Fintype.card (Quotient (contextEquiv_setoid S O q)) ≤ Fintype.card (Set.range h) :=
  Fintype.card_le_of_surjective g (factor_surjective S O h g hg)

/- Paper statements 87 (full), 208 (partial). -/
theorem observation_factor_preserves {Y' : Q → Type*}
    (S : Signature.{u,v,w} Q C) (O : ∀ q, C q → Y q)
    (g : ∀ q, Y q → Y' q) {q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) :
    ((S.run f a).map (fun x => Quotient.mk (contextEquiv_setoid S O q) x)).map
      (observationFactor S O g q) =
    (S.run f a).map (fun x =>
      Quotient.mk (contextEquiv_setoid S (fun q x => g q (O q x)) q) x) := by
  cases S.run f a <;> rfl

theorem collision_disjoint_probability {Ω : Type*} (p : Set Ω → ℝ)
    (A B : Set Ω) (hD : Disjoint A B)
    (hadd : Disjoint A B → p (A ∪ B) = p A + p B)
    (hunit : p (A ∪ B) ≤ 1) :
    p A + p B ≤ 1 ∧ min (p A) (p B) ≤ (1/2 : ℝ) := by
  have h : p A + p B ≤ 1 := (hadd hD) ▸ hunit
  exact ⟨h,collision_probability_bound _ _ h⟩

end

end LTIntRelease.LTInt.P01
