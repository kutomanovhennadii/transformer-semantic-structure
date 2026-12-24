/- Auxiliary lemmas for the proof of Theorem 416 (Section 4.6). They are not statements of the paper;
the statement is in `Section06.lean`. -/
import LTIntRelease.Chapter04.Section06.Definitions
import LTIntRelease.Chapter04.Section01.Lemmas
import LTIntRelease.Chapter04.Core.OperationalExtension

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open LTIntRelease.LTInt.P01
universe u v w z

/-! ### Extensions of a factor -/

section Extension
variable {O : Type u}

theorem ker_quotient_mk (E : Setoid O) : Setoid.ker (Quotient.mk E) = E := by
  ext a b
  exact Quotient.eq (r := E)

theorem isTargetExtension_iff {Y : Type v} {Z : Type w} {W : Type z} {T : Type*} (D : Set O)
    (J : D → Y) (R : O → Z) (P : O → T) (Js : O → W) :
    IsTargetExtension D J R P Js ↔
      eqRel R ≤ Setoid.ker Js ∧ (∀ a b : D, Js a.1 = Js b.1 ↔ J a = J b) ∧
        Setoid.ker Js ≤ eqRel P := by
  unfold IsTargetExtension IsExtension SufficientFor
  rw [accessibleThrough_iff, accessibleThrough_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun a b h => h1 a b h, h2, fun a b h => h3 a b h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun a b h => h1 h, h2⟩, fun a b h => h3 h⟩

theorem isExtension_iff {Y : Type v} {Z : Type w} {W : Type z} (D : Set O) (J : D → Y)
    (R : O → Z) (Js : O → W) :
    IsExtension D J R Js ↔
      eqRel R ≤ Setoid.ker Js ∧ (∀ a b : D, Js a.1 = Js b.1 ↔ J a = J b) := by
  unfold IsExtension
  rw [accessibleThrough_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun a b h => h1 a b h, h2⟩, fun ⟨h1, h2⟩ => ⟨fun a b h => h1 h, h2⟩⟩

theorem mem_extensionRelations {Y : Type v} {Z : Type w} {T : Type*} (D : Set O) (J : D → Y)
    (R : O → Z) (P : O → T) (E : Setoid O) :
    E ∈ extensionRelations D J R P ↔
      eqRel R ≤ E ∧ (∀ a b : D, E.r a.1 b.1 ↔ J a = J b) ∧ E ≤ eqRel P := by
  constructor
  · rintro ⟨W, Js, h, rfl⟩
    exact (isTargetExtension_iff D J R P Js).1 h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Quotient E, Quotient.mk E, ?_, ker_quotient_mk E⟩
    rw [isTargetExtension_iff, ker_quotient_mk]
    exact ⟨h1, fun a b => (Quotient.eq (r := E)).trans (h2 a b), h3⟩

theorem exists_extension_iff {Y : Type v} {Z : Type w} {T : Type*} (D : Set O) (J : D → Y)
    (R : O → Z) (P : O → T) :
    (∃ (W : Type u) (Js : O → W), IsTargetExtension D J R P Js) ↔
      (eqRel R ≤ eqRel P ∧ (∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
        ∀ a b : D, J a = J b → P a.1 = P b.1) := by
  have key := P03.operationalExtension_iff D (eqRel R) (eqRel P) (Setoid.ker J)
  constructor
  · rintro ⟨W, Js, h⟩
    have hmem : Setoid.ker Js ∈ extensionRelations D J R P := ⟨W, Js, h, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (mem_extensionRelations D J R P _).1 hmem
    exact key.1 ⟨Setoid.ker Js, h1, h3, h2⟩
  · intro h
    obtain ⟨E, h1, h2, h3⟩ := key.2 h
    have hmem := (mem_extensionRelations D J R P E).2 ⟨h1, h3, h2⟩
    obtain ⟨W, Js, hJs, _⟩ := hmem
    exact ⟨W, Js, hJs⟩

theorem exists_extension_iff' {Y : Type v} {Z : Type w} (D : Set O) (J : D → Y) (R : O → Z) :
    (∃ (W : Type u) (Js : O → W), IsExtension D J R Js) ↔
      ∀ a b : D, R a.1 = R b.1 → J a = J b := by
  have h := exists_extension_iff D J R (fun _ : O => ())
  have e : ∀ (W : Type u) (Js : O → W),
      IsTargetExtension D J R (fun _ : O => ()) Js ↔ IsExtension D J R Js := by
    intro W Js
    rw [isTargetExtension_iff, isExtension_iff]
    exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, fun _ _ _ => rfl⟩⟩
  simp only [e] at h
  rw [h]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨fun _ _ _ => rfl, h, fun _ _ _ => trivial⟩⟩

theorem oldRelation_le {Y : Type v} (D : Set O) (J : D → Y) (E : Setoid O)
    (h : ∀ a b : D, J a = J b → E.r a.1 b.1) : oldRelation D J ≤ E := by
  intro x y hxy
  rcases hxy with rfl | ⟨a, b, rfl, rfl, hab⟩
  · exact E.iseqv.refl _
  · exact h a b hab

theorem le_of_mem_extensionRelations {Y : Type v} {Z : Type w} {T : Type*} (D : Set O)
    (J : D → Y) (R : O → Z) (P : O → T) {E : Setoid O} (hE : E ∈ extensionRelations D J R P) :
    eqRel R ⊔ oldRelation D J ≤ E := by
  obtain ⟨h1, h2, h3⟩ := (mem_extensionRelations D J R P E).1 hE
  exact sup_le h1 (oldRelation_le D J E fun a b hab => (h2 a b).2 hab)

theorem sup_old_mem {Y : Type v} {Z : Type w} {T : Type*} (D : Set O) (J : D → Y) (R : O → Z)
    (P : O → T) (hR : eqRel R ≤ eqRel P) (hRJ : ∀ a b : D, R a.1 = R b.1 → J a = J b)
    (hJP : ∀ a b : D, J a = J b → P a.1 = P b.1) :
    eqRel R ⊔ oldRelation D J ∈ extensionRelations D J R P := by
  rw [mem_extensionRelations]
  have hold : oldRelation D J ≤ eqRel P :=
    oldRelation_le D J _ fun a b hab => hJP a b hab
  have hold' : ∀ a b : D, J a = J b → (eqRel R ⊔ oldRelation D J).r a.1 b.1 :=
    fun a b hab => (le_sup_right : oldRelation D J ≤ eqRel R ⊔ oldRelation D J)
      (Or.inr ⟨a, b, rfl, rfl, hab⟩)
  refine ⟨le_sup_left, fun a b => ⟨fun h => ?_, hold' a b⟩, sup_le hR hold⟩
  have E0le : eqRel R ⊔ oldRelation D J ≤
      P03.operationalExtensionSetoid D (eqRel R) (Setoid.ker J) hRJ :=
    sup_le (fun x y h => Or.inl h)
      (oldRelation_le D J _ fun a b hab => Or.inr ⟨a, b, (eqRel R).refl' _, hab, (eqRel R).refl' _⟩)
  exact (P03.operationalExtension_old D (eqRel R) (Setoid.ker J) hRJ a b).1 (E0le h)

theorem coincide_ker {X : Type v} {Y : Type w} {D : Type u} (H : D → X) (H' : D → Y)
    (h : CoincideUpToBijection H H') : ∀ a b, H a = H b ↔ H' a = H' b := by
  obtain ⟨β, hβ⟩ := h
  intro a b
  constructor
  · intro hab
    rw [← hβ a, ← hβ b]
    exact congrArg Subtype.val (congrArg β (Subtype.ext hab))
  · intro hab
    rw [← hβ a, ← hβ b] at hab
    have := β.injective (Subtype.ext hab)
    exact congrArg Subtype.val this

theorem coincide_of_ker {X : Type v} {Y : Type w} {D : Type u} (H : D → X) (H' : D → Y)
    (h : ∀ a b, H a = H b ↔ H' a = H' b) : CoincideUpToBijection H H' :=
  (coincide_unique H H' h).exists

theorem mostDistinguishing_ker {Y : Type v} {Z : Type w} {T : Type*} {W : Type z} (D : Set O)
    (J : D → Y) (R : O → Z) (P : O → T) (Js : O → W)
    (h : IsMostDistinguishing (extensionRelations D J R P) Js) :
    Setoid.ker Js = eqRel R ⊔ oldRelation D J := by
  obtain ⟨hmem, hmin⟩ := h
  obtain ⟨h1, h2, h3⟩ := (mem_extensionRelations D J R P _).1 hmem
  have hRJ : ∀ a b : D, R a.1 = R b.1 → J a = J b := fun a b hab => (h2 a b).1 (h1 hab)
  have hJP : ∀ a b : D, J a = J b → P a.1 = P b.1 := fun a b hab => h3 ((h2 a b).2 hab)
  have hP : eqRel R ≤ eqRel P := h1.trans h3
  exact le_antisymm (hmin _ (sup_old_mem D J R P hP hRJ hJP))
    (le_of_mem_extensionRelations D J R P hmem)

end Extension

/-! ### A system with two coarsest extensions -/

/-- The old observation of the counterexample: two old points `0, 1` with distinct values. -/
def cexOld : {x : Fin 3 | x.val < 2} → Bool := fun a => decide (a.1.val = 1)

/-- The extension of the counterexample that merges the new point `2` with the old point `k`. -/
def cexJ (k : Fin 3) : Fin 3 → Bool := fun i => decide (i = k ∨ i = 2)

theorem cexJ_coarsest (k : Fin 3) (hk : k ≠ 2) :
    IsCoarsest (extensionRelations {x : Fin 3 | x.val < 2} cexOld (id : Fin 3 → Fin 3)
      (fun _ : Fin 3 => ())) (cexJ k) := by
  have key : ∀ k a b : Fin 3, k ≠ 2 → a.val < 2 → b.val < 2 →
      (decide (a = k ∨ a = 2) = decide (b = k ∨ b = 2) ↔
        decide (a.val = 1) = decide (b.val = 1)) := by decide
  constructor
  · rw [mem_extensionRelations]
    refine ⟨fun a b hab => ?_, fun a b => key k a.1 b.1 hk a.2 b.2, fun _ _ _ => rfl⟩
    have : a = b := hab
    subst this
    rfl
  · intro E hE hlt
    obtain ⟨h1, h2, -⟩ := (mem_extensionRelations _ _ _ _ E).1 hE
    have hn : ¬ E.r 0 1 := fun h =>
      absurd ((h2 ⟨0, by decide⟩ ⟨1, by decide⟩).1 h) (by decide)
    have hk2 : E.r k 2 := hlt.1 (show cexJ k k = cexJ k 2 by simp [cexJ])
    refine hlt.2 (fun x y hxy => ?_)
    have hs : ∀ {a b : Fin 3}, E.r a b → E.r b a := fun h => E.iseqv.symm h
    have ht : ∀ {a b c : Fin 3}, E.r a b → E.r b c → E.r a c := fun h h' => E.iseqv.trans h h'
    have hxy' : E.r x y := hxy
    have hcl : ∀ a, (a = k ∨ a = 2) → E.r a k := by
      rintro a (h | h)
      · rw [h]
      · rw [h]
        exact hs hk2
    have hcase : ∀ a k : Fin 3, k ≠ 2 → ¬ (a = k ∨ a = 2) →
        (a = 0 ∧ k = 1) ∨ (a = 1 ∧ k = 0) := by decide
    have hcl' : ∀ a, ¬ (a = k ∨ a = 2) → ¬ E.r a k := by
      intro a ha h
      rcases hcase a k hk ha with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1] at h
        exact hn h
      · rw [h0, h1] at h
        exact hn (hs h)
    show decide (x = k ∨ x = 2) = decide (y = k ∨ y = 2)
    exact decide_eq_decide.2
      ⟨fun hx => Decidable.byContradiction fun hy => hcl' y hy (ht (hs hxy') (hcl x hx)),
        fun hy => Decidable.byContradiction fun hx => hcl' x hx (ht hxy' (hcl y hy))⟩

theorem coarsest_not_unique :
    ∃ (D' : Set (Fin 3)) (J' : D' → Bool) (R' : Fin 3 → Fin 3) (W₁ W₂ : Type)
        (J₁ : Fin 3 → W₁) (J₂ : Fin 3 → W₂),
      IsCoarsest (extensionRelations D' J' R' (fun _ : Fin 3 => ())) J₁ ∧
      IsCoarsest (extensionRelations D' J' R' (fun _ : Fin 3 => ())) J₂ ∧
      ¬ CoincideUpToBijection J₁ J₂ := by
  refine ⟨{x : Fin 3 | x.val < 2}, cexOld, id, Bool, Bool, cexJ 0, cexJ 1,
    cexJ_coarsest 0 (by decide), cexJ_coarsest 1 (by decide), ?_⟩
  intro h
  have := coincide_ker _ _ h 0 2
  revert this
  decide

/-! ### The finite iteration of the closure procedure -/

section Closure
variable {Q : Type u} {X : Q → Type v} (S : Signature.{u, v, w} Q X)
  (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))

theorem le_closureStep (E : ∀ q, Setoid (X q)) : E ≤ closureStep S C E :=
  fun _ _ _ h => Relation.EqvGen.rel _ _ (Or.inl h)

theorem closureStep_le {E E' : ∀ q, Setoid (X q)} (hE' : P03.restrictedPositiveCongruence S C E')
    (h : E ≤ E') : closureStep S C E ≤ E' := fun q =>
  Setoid.eqvGen_le fun a b hab => hab.elim (fun h' => h q h')
    (fun ⟨f, x, y, hx, hy, hxy, ha, hb⟩ => hE' q f x y hx hy (fun i => h _ (hxy i)) a b ha hb)

theorem finite_setoid (α : Type*) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun s : Setoid α => (s.r : α → α → Prop))
    (fun s t h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

theorem closureIter_stable [Finite Q] [∀ q, Finite (X q)] (L : ∀ q, Setoid (X q)) :
    ∃ n, ∀ m, n ≤ m → closureIter S C L m = P03.restrictedPositiveClosure S C L := by
  haveI : ∀ q, Finite (Setoid (X q)) := fun q => finite_setoid _
  have hmono : Monotone (closureIter S C L) :=
    monotone_nat_of_le_succ fun n => le_closureStep S C _
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition
    (⟨closureIter S C L, hmono⟩ : ℕ →o (∀ q, Setoid (X q)))
  have hfix : closureIter S C L (n + 1) = closureIter S C L n :=
    (hn (n + 1) (Nat.le_succ n)).symm
  have hpos : P03.restrictedPositiveCongruence S C (closureIter S C L n) := by
    intro q f x y hx hy hxy a b ha hb
    have key : (closureIter S C L (n + 1) q).r a b :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨f, x, y, hx, hy, hxy, ha, hb⟩)
    exact Eq.mp (congrArg (fun E : ∀ q, Setoid (X q) => (E q).r a b) hfix) key
  have hle : P03.restrictedPositiveClosure S C L ≤ closureIter S C L n :=
    P03.restrictedClosure_least S C L _ (hmono (Nat.zero_le n)) hpos
  have hge : closureIter S C L n ≤ P03.restrictedPositiveClosure S C L := by
    have : ∀ k, closureIter S C L k ≤ P03.restrictedPositiveClosure S C L := by
      intro k
      induction k with
      | zero => exact P03.restrictedClosure_contains S C L
      | succ k ih => exact closureStep_le S C (P03.restrictedClosure_positive S C L) ih
    exact this n
  refine ⟨n, fun m hm => ?_⟩
  rw [← show closureIter S C L n = closureIter S C L m from hn m hm]
  exact le_antisymm hge hle

/-- A system `E` above `L` that is a positive congruence and has the definedness property forces
the same property on the closure. -/
theorem closure_definedness_of {L E : ∀ q, Setoid (X q)} (hL : ∀ q, L q ≤ E q)
    (hE : P03.restrictedPositiveCongruence S C E) (hd : P03.restrictedDefinedness S C E) :
    P03.restrictedDefinedness S C (P03.restrictedPositiveClosure S C L) :=
  fun q f x y hx hy hxy => hd q f x y hx hy
    (fun i => P03.restrictedClosure_least S C L E hL hE _ (hxy i))

/-- The upper bounds and the forbidden pairs hold on the closure when they hold on `E`. -/
theorem closure_checks_of {L E U : ∀ q, Setoid (X q)} {F : ∀ q, X q → X q → Prop}
    (hL : ∀ q, L q ≤ E q) (hE : P03.restrictedPositiveCongruence S C E) (hc : PairChecks U F E) :
    PairChecks U F (P03.restrictedPositiveClosure S C L) :=
  ⟨fun q => (P03.restrictedClosure_least S C L E hL hE q).trans (hc.1 q),
    fun q a b hab he => hc.2 q a b hab (P03.restrictedClosure_least S C L E hL hE q he)⟩

end Closure

end
end LTIntRelease.LTInt.Ch4
