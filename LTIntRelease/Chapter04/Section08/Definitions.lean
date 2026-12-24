/- Chapter 4, Section 4.8 "Completeness of the Operational System of Invariant Structures": Definition 443.
The statements are in `Section08.lean`. -/
import LTIntRelease.Chapter04.Section02.Definitions
import LTIntRelease.Chapter04.Section03.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u

/-! ### Definition 443. Operational data and operational system -/

/-- Definition 443. Operational data: the types `Ty` of labeled objects with the domains `D q`; on each type
a family of classifiers `I_i` and a family of actual observations `R_j`; and the actual partial operations of
the graph, each with its argument types, its result type, its compatible tuples and its value (`none` where it
is not defined). The candidate classes `V_i`, the target signatures `P` and the denominators of the relative
classes (items 3 and 5 of the definition) are arguments of the items of Theorem 444. -/
structure OperationalData where
  Ty : Type u
  D : Ty → Type u
  Cl : Ty → Type u
  ClVal : ∀ q, Cl q → Type u
  classifier : ∀ q i, D q → ClVal q i
  Ob : Ty → Type u
  ObVal : ∀ q, Ob q → Type u
  reading : ∀ q j, D q → ObVal q j
  Op : Type u
  arity : Op → ℕ
  arg : ∀ o, Fin (arity o) → Ty
  res : Op → Ty
  tuples : ∀ o, Set (∀ i, D (arg o i))
  op : ∀ o, tuples o → Option (D (res o))

/-- The joint classifier `I_S = (I_i)_{i ∈ S}` of the type `q`. -/
def OperationalData.jointI (A : OperationalData.{u}) (q : A.Ty) (S : Set (A.Cl q)) :
    A.D q → ∀ i : S, A.ClVal q i :=
  jointObs (A.classifier q) S

/-- The joint observation `R_J = (R_j)_{j ∈ J}` of the type `q`. -/
def OperationalData.jointR (A : OperationalData.{u}) (q : A.Ty) (J : Set (A.Ob q)) :
    A.D q → ∀ j : J, A.ObVal q j :=
  jointObs (A.reading q) J

/-- Definition 443. An operational system of invariant structures: for every type and all sets `S`, `J` of
classifiers and observations a maximal common factor `K_{S,J}` of `I_S` and `R_J`, with its natural surjection
`k_{S,J}`. The canonical surjections between the factors and the induced operations are determined by the maps
`k_{S,J}` (Theorem 444, item 2). -/
structure OperationalSystem (A : OperationalData.{u}) where
  K : ∀ q, Set (A.Cl q) → Set (A.Ob q) → Type u
  k : ∀ q S J, A.D q → K q S J
  surjective : ∀ q S J, Function.Surjective (k q S J)
  common : ∀ q S J, IsCommonFactor (A.jointI q S) (A.jointR q J) (k q S J)
  maximal : ∀ q S J (Z : Type u) (H : A.D q → Z),
    IsCommonFactor (A.jointI q S) (A.jointR q J) H → AccessibleThrough (k q S J) H

/-- A choice of a factor `K_{S,J}` on every type. -/
abbrev OperationalData.Choice (A : OperationalData.{u}) : Type u :=
  ∀ q, Set (A.Cl q) × Set (A.Ob q)

/-- The factor of the type `q` for the choice `c`. -/
abbrev OperationalSystem.factor {A : OperationalData.{u}} (𝒦 : OperationalSystem A) (c : A.Choice)
    (q : A.Ty) : Type u :=
  𝒦.K q (c q).1 (c q).2

/-- The classes of the arguments of a compatible tuple of the operation `o`. -/
def OperationalSystem.tuple {A : OperationalData.{u}} (𝒦 : OperationalSystem A) (c : A.Choice)
    (o : A.Op) (a : A.tuples o) : ∀ i, 𝒦.factor c (A.arg o i) :=
  fun i => 𝒦.k _ _ _ (a.1 i)

/-- Definition 443. A joint typed isomorphism of two operational systems: bijections of the factors of all
types that are consistent with the natural maps, with the canonical surjections and with the induced
operations. -/
def IsTypedIso {A : OperationalData.{u}} (𝒦 𝒦' : OperationalSystem A)
    (φ : ∀ q S J, 𝒦.K q S J ≃ 𝒦'.K q S J) : Prop :=
  (∀ q S J d, φ q S J (𝒦.k q S J d) = 𝒦'.k q S J d) ∧
  (∀ q S S' J J' (s : 𝒦.K q S' J' → 𝒦.K q S J) (s' : 𝒦'.K q S' J' → 𝒦'.K q S J),
    (∀ d, s (𝒦.k q S' J' d) = 𝒦.k q S J d) → (∀ d, s' (𝒦'.k q S' J' d) = 𝒦'.k q S J d) →
      ∀ x, φ q S J (s x) = s' (φ q S' J' x)) ∧
  (∀ (o : A.Op) (c : A.Choice) (f : Set.range (𝒦.tuple c o) → Option (𝒦.factor c (A.res o)))
      (f' : Set.range (𝒦'.tuple c o) → Option (𝒦'.factor c (A.res o))),
    IsInduced (Set.rangeFactorization (𝒦.tuple c o)) (A.op o) (𝒦.k _ _ _) f →
    IsInduced (Set.rangeFactorization (𝒦'.tuple c o)) (A.op o) (𝒦'.k _ _ _) f' →
      ∀ a, f' (Set.rangeFactorization (𝒦'.tuple c o) a) =
        (f (Set.rangeFactorization (𝒦.tuple c o) a)).map (φ _ _ _))

end
end LTIntRelease.LTInt.Ch4
