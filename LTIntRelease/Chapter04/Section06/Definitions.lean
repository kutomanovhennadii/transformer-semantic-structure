/- Chapter 4, Section 4.6 "Extension of Factor Systems and Consistent Interventions": definitions
used by the numbered results of the section. The statements are in `Section06.lean`.
Only the definitions that Theorems 416, 418, 421, 424 and 426 use are given here.

Conventions. A label set is a finite type `ι`; a table with columns indexed by labels is a function
`ι → E` into a real vector space `E` (its column at the label `ω` is the state of `ω`); a table
with rows indexed by coordinates is a `Matrix κ ι ℝ`. -/
import LTIntRelease.Chapter04.Section02.Definitions
import LTIntRelease.Chapter04.Core.OperationalClosure
import Mathlib

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open LTIntRelease.LTInt.P01
universe u v w z

/-! ### Definition 414. Extension of a factor -/

section Extension
variable {O : Type u}

/-- Definition 414, item 1. `Js` is an extension to `D*` of the factor `J` on `D ⊆ D*` (here `D*` is
the type `O` and `D` is a set in it): `Js` is accessible through `R*` and the restriction of its
equality relation to `D × D` is the equality relation of `J`. -/
def IsExtension {Y : Type v} {Z : Type w} {W : Type z} (D : Set O) (J : D → Y) (R : O → Z)
    (Js : O → W) : Prop :=
  AccessibleThrough R Js ∧ ∀ a b : D, Js a.1 = Js b.1 ↔ J a = J b

/-- Definition 414, item 2. An extension that is sufficient for the target signature `P*`. -/
def IsTargetExtension {Y : Type v} {Z : Type w} {W : Type z} {T : Type*} (D : Set O) (J : D → Y)
    (R : O → Z) (P : O → T) (Js : O → W) : Prop :=
  IsExtension D J R Js ∧ SufficientFor P Js

/-- Definition 414, item 3. The relation `Ẽ_J`: the old relation `E_J` on `D` supplemented by the
diagonal on the new points. -/
def oldRelation {Y : Type v} (D : Set O) (J : D → Y) : Setoid O where
  r x y := x = y ∨ ∃ a b : D, a.1 = x ∧ b.1 = y ∧ J a = J b
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨a, b, ha, hb, hab⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨b, a, hb, ha, hab.symm⟩
    · rintro x y z (h | ⟨a, b, ha, hb, hab⟩) (h' | ⟨c, d, hc, hd, hcd⟩)
      · exact Or.inl (h.trans h')
      · subst h
        exact Or.inr ⟨c, d, hc, hd, hcd⟩
      · subst h'
        exact Or.inr ⟨a, b, ha, hb, hab⟩
      · have hbc : b = c := Subtype.ext (hb.trans hc.symm)
        subst hbc
        exact Or.inr ⟨a, d, ha, hd, hab.trans hcd⟩

/-- Definition 414, items 2 and 5. The set of equality relations of the extensions of `J` that are
sufficient for the target `P*` (without a target take `P*` constant). -/
def extensionRelations {Y : Type v} {Z : Type w} {T : Type*} (D : Set O) (J : D → Y) (R : O → Z)
    (P : O → T) : Set (Setoid O) :=
  {E | ∃ (W : Type u) (Js : O → W), IsTargetExtension D J R P Js ∧ Setoid.ker Js = E}

/-- Definition 414, item 5. An extension `Js` is most distinguishing among the extensions with the
set of equality relations `Ext` if its equality relation is contained in that of every extension. -/
def IsMostDistinguishing {W : Type z} (Ext : Set (Setoid O)) (Js : O → W) : Prop :=
  Setoid.ker Js ∈ Ext ∧ ∀ E ∈ Ext, Setoid.ker Js ≤ E

/-- Definition 414, item 5. An extension `Js` is coarsest if its equality relation is not strictly
contained in the equality relation of any other extension. -/
def IsCoarsest {W : Type z} (Ext : Set (Setoid O)) (Js : O → W) : Prop :=
  Setoid.ker Js ∈ Ext ∧ ∀ E ∈ Ext, ¬ Setoid.ker Js < E

end Extension

/-! ### The closure procedure of Theorem 416, item 6 -/

section Closure
variable {Q : Type u} {X : Q → Type v}

/-- One step of the closure procedure: add to the current relations `E` the results of the operations
on pairs of compatible tuples that are componentwise `E`-equivalent and have defined results, and
take the equivalence closure. -/
def closureStep (S : Signature.{u, v, w} Q X)
    (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
    (E : ∀ q, Setoid (X q)) : ∀ q, Setoid (X q) :=
  fun q => Relation.EqvGen.setoid fun a b =>
    (E q).r a b ∨ ∃ (f : S.Op q) (x y : ∀ i : Fin (S.arity f), X (S.arg f i)),
      x ∈ C q f ∧ y ∈ C q f ∧ (∀ i, (E (S.arg f i)).r (x i) (y i)) ∧
        S.run f x = some a ∧ S.run f y = some b

/-- The iteration of the closure procedure started from the initial relations `L`. -/
def closureIter (S : Signature.{u, v, w} Q X)
    (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
    (L : ∀ q, Setoid (X q)) : ℕ → ∀ q, Setoid (X q)
  | 0 => L
  | n + 1 => closureStep S C (closureIter S C L n)

/-- The checks of Theorem 416, item 6, on a system of relations `E`: the upper bounds `U`
(the target relations) and the forbidden pairs `F` (the old classes and the forbidden
identifications). -/
def PairChecks (U : ∀ q, Setoid (X q)) (F : ∀ q, X q → X q → Prop) (E : ∀ q, Setoid (X q)) : Prop :=
  (∀ q, E q ≤ U q) ∧ ∀ q a b, F q a b → ¬ (E q).r a b

end Closure

/-! ### Definition 417. Natural domain and natural remainder -/

section Remainder
variable {X : Type u}

/-- Definition 417. The ideal `J_E` of the functions of the algebra `𝒜` that are equal to zero on
`E`. -/
def vanishingIdeal (A : Subalgebra ℝ (X → ℝ)) (E : Set X) : Ideal A where
  carrier := {f | ∀ x ∈ E, f.1 x = 0}
  add_mem' := fun {f g} hf hg x hx => by simp [hf x hx, hg x hx]
  zero_mem' := fun x _ => rfl
  smul_mem' := fun c f hf x hx => by simp [hf x hx]

/-- Definition 417. `J_E` as a real vector space (the ideal `vanishingIdeal A E` with the scalars
restricted to `ℝ`). -/
def vanishing (A : Subalgebra ℝ (X → ℝ)) (E : Set X) : Submodule ℝ A where
  carrier := (vanishingIdeal A E : Set A)
  add_mem' := fun ha hb => (vanishingIdeal A E).add_mem ha hb
  zero_mem' := (vanishingIdeal A E).zero_mem
  smul_mem' := fun c f hf => by
    have h := (vanishingIdeal A E).mul_mem_left (algebraMap ℝ A c) hf
    have e : c • f = algebraMap ℝ A c * f := Algebra.smul_def c f
    show c • f ∈ vanishingIdeal A E
    rw [e]
    exact h

/-- A function of the algebra lies in `J_E` iff it is zero on `E`. -/
theorem mem_vanishing {A : Subalgebra ℝ (X → ℝ)} {E : Set X} {f : A} :
    f ∈ vanishing A E ↔ ∀ x ∈ E, f.1 x = 0 :=
  Iff.rfl

/-- Definition 417. The natural remainder `J_N / J_{N ∪ I}`, realized as the image of `J_N` in
`𝒜 / J_{N ∪ I}`. -/
def naturalRemainder (A : Subalgebra ℝ (X → ℝ)) (N I : Set X) :
    Submodule ℝ (A ⧸ vanishing A (N ∪ I)) :=
  (vanishing A N).map (vanishing A (N ∪ I)).mkQ

/-- Definition 417. The transition `𝒜 / J_{N ∪ I} → 𝒜 / J_N`. -/
def naturalTransition (A : Subalgebra ℝ (X → ℝ)) (N I : Set X) :
    (A ⧸ vanishing A (N ∪ I)) →ₗ[ℝ] (A ⧸ vanishing A N) :=
  Submodule.mapQ _ _ LinearMap.id
    (fun _ hf => mem_vanishing.2 fun x hx => (mem_vanishing.1 hf) x (Or.inl hx))

/-- Definition 417. A linear response `ℓ` on `N ∪ I` (a linear map on `𝒜 / J_{N ∪ I}`) is determined
by the natural table if it factors through the transition to `𝒜 / J_N`. -/
def DeterminedByNatural {M : Type*} [AddCommGroup M] [Module ℝ M] (A : Subalgebra ℝ (X → ℝ))
    (N I : Set X) (ℓ : (A ⧸ vanishing A (N ∪ I)) →ₗ[ℝ] M) : Prop :=
  ∃ φ : (A ⧸ vanishing A N) →ₗ[ℝ] M, ℓ = φ.comp (naturalTransition A N I)

/-- The polynomials on `ℝ^ι`: the unital algebra generated by the coordinate functions. -/
def polynomialAlgebra (ι : Type*) : Subalgebra ℝ ((ι → ℝ) → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun i : ι => fun x : ι → ℝ => x i)

/-- A finite linear combination `f ↦ ∑ₖ cₖ f(xₖ)` of values of a function (the same point may occur
in several terms). -/
def combination {κ : Type*} [Fintype κ] (A : Subalgebra ℝ (X → ℝ)) (x : κ → X) (c : κ → ℝ) :
    A →ₗ[ℝ] ℝ :=
  ∑ k, c k • ((LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) (x k)).comp A.val.toLinearMap)

/-- The linear response on `N ∪ I` given by a finite linear combination of values at points of
`N ∪ I`. -/
def combinationResponse {κ : Type*} [Fintype κ] (A : Subalgebra ℝ (X → ℝ)) (N I : Set X)
    (x : κ → X) (c : κ → ℝ) (hx : ∀ k, x k ∈ N ∪ I) : (A ⧸ vanishing A (N ∪ I)) →ₗ[ℝ] ℝ :=
  (vanishing A (N ∪ I)).liftQ (combination A x c) (by
    intro f hf
    have h0 : ∀ k, f.1 (x k) = 0 := fun k => (mem_vanishing.1 hf) _ (hx k)
    change (combination A x c) f = 0
    simp [combination, h0])

end Remainder

/-- The row space `row Y = {wᵀ Y}` of a matrix. -/
def rowSpace {m n : Type*} [Fintype m] (Y : Matrix m n ℝ) : Submodule ℝ (n → ℝ) :=
  LinearMap.range Y.vecMulLinear

/-! ### Definition 420. Removal and mixed contrasts -/

section Removal

/-- Definition 420 (the data of the removal). The labels form a finite set `ι`; `D₀` is the space of
support functions on the labels and contains the constant; `P` is an orthogonal projector (in the
standard scalar product of the label functions) whose range lies in `D₀ᗮ`. -/
structure RemovalData (ι : Type*) [Fintype ι] where
  /-- the space of support functions -/
  D₀ : Submodule ℝ (ι → ℝ)
  /-- the projector -/
  P : Matrix ι ι ℝ
  const_mem : (fun _ => (1 : ℝ)) ∈ D₀
  symm : P.transpose = P
  idem : P * P = P
  orth : ∀ d ∈ D₀, ∀ x : ι → ℝ, d ⬝ᵥ (P.mulVec x) = 0

/-- Definition 420, item 3. The data of a family of partial removals: pairwise orthogonal projectors
`P₁, ..., P_m` with ranges in `D₀ᗮ`. -/
structure RemovalFamily (ι : Type*) [Fintype ι] (m : ℕ) where
  /-- the space of support functions -/
  D₀ : Submodule ℝ (ι → ℝ)
  /-- the projectors `P_i` -/
  P : Fin m → Matrix ι ι ℝ
  const_mem : (fun _ => (1 : ℝ)) ∈ D₀
  symm : ∀ i, (P i).transpose = P i
  idem : ∀ i, P i * P i = P i
  orth : ∀ i, ∀ d ∈ D₀, ∀ x : ι → ℝ, d ⬝ᵥ ((P i).mulVec x) = 0
  pairwise : ∀ i j, i ≠ j → P i * P j = 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `1 + ∑ᵢ (tᵢ - 1) Pᵢ` of the table `X(t) = X (1 + ∑ᵢ (tᵢ - 1) Pᵢ)`. -/
def RemovalFamily.matrix {m : ℕ} (R : RemovalFamily ι m) (t : Fin m → ℝ) : Matrix ι ι ℝ :=
  1 + ∑ i, (t i - 1) • R.P i

/-- The product `X M` of a table `X` with columns indexed by the labels (columns in a real vector
space `E`) with a matrix `M` on the labels: the column `j` of `X M` is `∑ₗ M l j • X l`. -/
def tableMul {E : Type*} [AddCommGroup E] [Module ℝ E] (s : ι → E) (M : Matrix ι ι ℝ) : ι → E :=
  fun j => ∑ l, M l j • s l

/-- Definition 420, item 1. The orthogonal projector `f fᵀ / ‖f‖²` onto the line spanned by `f`. -/
def rankOneProjector (f : ι → ℝ) : Matrix ι ι ℝ :=
  (∑ l, f l ^ 2)⁻¹ • Matrix.vecMulVec f f

/-- Definition 420, item 1. The rank-one removal along `f` of a table with columns in a real vector
space: the table `X (1 - P)` with `P = f fᵀ / ‖f‖²`. -/
def rankOneRemoval {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ι → ℝ) (s : ι → E) : ι → E :=
  tableMul s (1 - rankOneProjector f)

end Removal

section Dictionary

/-- Definition 420, item 2. A dictionary of supports: a finite set of `k` functions `h(a)` of the
supports `a ∈ ℝ^p` that includes the constant and the coordinates of `a`. -/
structure SupportDictionary (p k : ℕ) where
  /-- the values `h(a)` of the dictionary -/
  h : (Fin p → ℝ) → (Fin k → ℝ)
  /-- the index of the constant function -/
  const : Fin k
  /-- the indices of the coordinates of `a` -/
  coord : Fin p → Fin k
  h_const : ∀ a, h a const = 1
  h_coord : ∀ a j, h a (coord j) = a j

variable {ι : Type*} [Fintype ι] {p k : ℕ}

/-- Definition 420, item 2. The space `D_X` of the rows of the dictionary on a list of supports:
the span of the functions `l ↦ h_j(a_l)` on the labels. -/
def dictionaryRows (D : SupportDictionary p k) (a : ι → (Fin p → ℝ)) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin k => fun l : ι => D.h (a l) j)

/-- A label function `f` is orthogonal to `D_X` (standard scalar product). -/
def OrthToRows (D : SupportDictionary p k) (a : ι → (Fin p → ℝ)) (f : ι → ℝ) : Prop :=
  ∀ d ∈ dictionaryRows D a, f ⬝ᵥ d = 0

end Dictionary

section Contrast
variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The parameter vector equal to `t` on `T` and to one outside `T`. -/
def anchor (T : Finset (Fin m)) (t : Fin m → ℝ) : Fin m → ℝ :=
  fun i => open Classical in if i ∈ T then t i else 1

/-- Definition 420, item 4. The mixed contrast of order `|S|`:
`C_S(t) = ∑_{T ⊆ S} (-1)^{|S|-|T|} Y(t_T, 1)`. -/
def mixedContrast (Y : (Fin m → ℝ) → V) (S : Finset (Fin m)) (t : Fin m → ℝ) : V :=
  ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • Y (anchor T t)

end Contrast

/-! ### Definition 422. Relative transport norm -/

section Transport

/-- The positive part `ω⁺` of a finitely supported signed measure. -/
def posPart {α : Type*} (ω : α →₀ ℝ) : α →₀ ℝ :=
  ω.mapRange (fun x => max x 0) (by simp)

/-- The negative part `ω⁻` of a finitely supported signed measure. -/
def negPart {α : Type*} (ω : α →₀ ℝ) : α →₀ ℝ :=
  ω.mapRange (fun x => max (-x) 0) (by simp)

/-- A transport plan from `ω⁺` to `ω⁻`: a nonnegative finitely supported measure `π` on `α × α`
whose first marginal is `ω⁺` and whose second marginal is `ω⁻`. -/
def IsPlan {α : Type*} (ω : α →₀ ℝ) (π : α × α →₀ ℝ) : Prop :=
  (∀ p, 0 ≤ π p) ∧ Finsupp.mapDomain Prod.fst π = posPart ω ∧
    Finsupp.mapDomain Prod.snd π = negPart ω

/-- The cost of a plan `π` with the price `c`: `∑ π(x, y) c(x, y)`. -/
def planCost {α : Type*} (c : α → α → ℝ) (π : α × α →₀ ℝ) : ℝ :=
  π.sum fun p w => w * c p.1 p.2

/-- Definition 422, item 2. The minimal cost of transporting `ω⁺` to `ω⁻` with the price `c`, as the
infimum over the plans. -/
def transportCost {α : Type*} (c : α → α → ℝ) (ω : α →₀ ℝ) : ℝ :=
  sInf {x | ∃ π, IsPlan ω π ∧ x = planCost c π}

/-- Definition 422, item 2. The norm `‖ω‖_d` of a measure of zero mass on a metric space. -/
def transportNorm {V : Type*} [MetricSpace V] (ω : V →₀ ℝ) : ℝ :=
  transportCost (fun x y => dist x y) ω

/-- Definition 422, item 2. The sum of the absolute values of the atomic masses. -/
def totalVariation {V : Type*} (ν : V →₀ ℝ) : ℝ :=
  ν.sum fun _ w => |w|

variable {V : Type u} [MetricSpace V]

/-- Definition 422, item 3. The set of values with `N` collapsed to a single point `*`
(the point `none`). -/
def Collapsed (N : Finset V) : Type u :=
  Option {x : V // x ∉ N}

/-- Definition 422, item 3. The quotient map `c`. -/
def collapse (N : Finset V) (x : V) : Collapsed N :=
  open Classical in if h : x ∈ N then none else some ⟨x, h⟩

/-- Definition 422, item 3. The metric `d_N` of the collapsed set:
`d_N(c x, c y) = min {d(x, y), d(x, N) + d(y, N)}` and `d_N(c x, *) = d(x, N)`. -/
def collapsedDist (N : Finset V) : Collapsed N → Collapsed N → ℝ
  | none, none => 0
  | some x, none => Metric.infDist x.1 (N : Set V)
  | none, some y => Metric.infDist y.1 (N : Set V)
  | some x, some y => min (dist x.1 y.1) (Metric.infDist x.1 (N : Set V) + Metric.infDist y.1 (N : Set V))

/-- Definition 422, item 4. The relative transport norm `𝒟_N(ν) = ‖c_* ν‖_{d_N}`. -/
def relativeNorm (N : Finset V) (ν : V →₀ ℝ) : ℝ :=
  transportCost (collapsedDist N) (ν.mapDomain (collapse N))

/-- The dual representation of the relative transport norm (Theorem 424, item 2), as a proposition
about `N` and `ν`: `𝒟_N(ν) = sup {|∫ f dν| : f|_N = 0, Lip f ≤ 1}`. -/
def RelativeDuality (N : Finset V) (ν : V →₀ ℝ) : Prop :=
  relativeNorm N ν =
    sSup {x | ∃ f : V → ℝ, LipschitzWith 1 f ∧ (∀ n ∈ N, f n = 0) ∧
      x = |ν.sum fun v w => w * f v|}

end Transport

/-! ### Definition 425. Late and early mixed responses -/

section Mixed

/-- Definition 425. Two orthogonal projectors `P_U`, `P_V` of the label functions with
`P_U P_V = 0`. -/
structure ProjectorPair (ι : Type*) [Fintype ι] where
  /-- the projector `P_U` -/
  PU : Matrix ι ι ℝ
  /-- the projector `P_V` -/
  PV : Matrix ι ι ℝ
  symmU : PU.transpose = PU
  idemU : PU * PU = PU
  symmV : PV.transpose = PV
  idemV : PV * PV = PV
  mul_zero : PU * PV = 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S S' O : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S']
  [NormedSpace ℝ S'] [NormedAddCommGroup O] [NormedSpace ℝ O]

/-- The second derivative `D²g(x)[a, b]`: the derivative at `x` in the direction `b` of the map
`y ↦ Dg(y)[a]`. -/
def d2 {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (g : T → O) (x a b : T) : O :=
  fderiv ℝ (fun y => fderiv ℝ g y a) x b

/-- Definition 425, item 1. The late mixed response
`C_l(t, s) = g(X) - g(X - t Z_U) - g(X - s Z_V) + g(X - t Z_U - s Z_V)`. -/
def lateMixed (g : (ι → S) → O) (X ZU ZV : ι → S) (t s : ℝ) : O :=
  g X - g (X - t • ZU) - g (X - s • ZV) + g (X - t • ZU - s • ZV)

/-- Definition 425, item 2. The late table `Y(t) = F(X_a (1 - t P_U))` after the early removal. -/
def earlyTable (F : (ι → S') → (ι → S)) (Xa : ι → S') (PU : Matrix ι ι ℝ) (t : ℝ) : ι → S :=
  F (tableMul Xa (1 - t • PU))

/-- Definition 425, item 2. The transported direction `W = DF(X_a)[X_a P_U]`. -/
def transportedDirection (F : (ι → S') → (ι → S)) (Xa : ι → S') (PU : Matrix ι ι ℝ) : ι → S :=
  fderiv ℝ F Xa (tableMul Xa PU)

/-- Definition 425, item 2. The early mixed response
`C_e(t, s) = g(X) - g(Y(t)) - g(X (1 - s P_V)) + g(Y(t) (1 - s P_V))`, `X = F(X_a)`. -/
def earlyMixed (g : (ι → S) → O) (F : (ι → S') → (ι → S)) (Xa : ι → S') (PU PV : Matrix ι ι ℝ)
    (t s : ℝ) : O :=
  g (F Xa) - g (earlyTable F Xa PU t) - g (tableMul (F Xa) (1 - s • PV)) +
    g (tableMul (earlyTable F Xa PU t) (1 - s • PV))

/-- The weighted `L²` norm of a table over the labels: `(∑ₗ w(l) ‖F l‖²)^{1/2}`
(the weights `w ≥ 0`; the unweighted norm is `w = 1`). -/
def l2norm (w : ι → ℝ) (F : ι → S) : ℝ :=
  Real.sqrt (∑ l, w l * ‖F l‖ ^ 2)

/-- The operation `γ` applied columnwise to a table. -/
def colMap (γ : S → S') (X : ι → S) : ι → S' :=
  fun l => γ (X l)

/-- A continuous linear map applied columnwise, as a continuous linear map of tables. -/
def colCLM (a : S →L[ℝ] S') : (ι → S) →L[ℝ] (ι → S') :=
  ContinuousLinearMap.pi fun l => a.comp (ContinuousLinearMap.proj l)

end Mixed

end
end LTIntRelease.LTInt.Ch4
