/- Definitions of Section 4.3 of the paper ("Laws of Transformation of Operational Factors").
The statements are in `Section03.lean`. Only the definitions that the listed results use are
given here. -/
import LTIntRelease.Chapter02.Core.Observation
import LTIntRelease.Chapter02.Revised.Ladder
import LTIntRelease.Support.LTabs.A10.Mixtures
import Mathlib

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w

/-! ### Definition 345. Saturation and descent of a partial operation -/

/-- Definition 345. The set `U` is saturated with respect to `Q : C → P` relative to `C`:
`x ∈ U`, `Q x = Q x'` imply `x' ∈ U`. Here `C` is the type of compatible tuples and `Q` is the
coordinatewise application of the quotient maps (the paper's case: `C ⊆ ∏ X_i`, `Q = (q_i)|_C`). -/
def Saturated {C P : Type*} (Q : C → P) (U : Set C) : Prop :=
  ∀ x ∈ U, ∀ x', Q x = Q x' → x' ∈ U

/-- Definition 345. `f` is an operation induced by the partial operation `F : C → Option Y`
(`F x = none` outside the domain `U` of definition) along `Q` and the quotient map `r`: for every
tuple `x` one has `x ∈ U ↔ f (Q x)` is defined, and `f (Q x) = r (F x)` on `U`. For an operation
on the attained set `Q(C)` take `P = Set.range Q` and the corestriction of `Q`; for strong
correspondence take `f` on the whole product `P`; coverage is `Function.Surjective Q`. -/
def IsInduced {C P Y T : Type*} (Q : C → P) (F : C → Option Y) (r : Y → T)
    (f : P → Option T) : Prop :=
  ∀ x, f (Q x) = (F x).map r

/-! ### Typed computation graphs (Theorem 347) -/

/-- The shape of a finite typed computation graph with nodes `0, ..., n-1` in topological order:
the node `k` takes `arity k` arguments from the earlier nodes `parent k j`. A node of arity `0` is
an input node. -/
structure Shape (n : ℕ) where
  /-- number of arguments of the node `k`. -/
  arity : Fin n → ℕ
  /-- the node that delivers the argument `j` of the node `k`. -/
  parent : (k : Fin n) → Fin (arity k) → Fin n
  /-- topological order: arguments come from earlier nodes. -/
  parent_lt : ∀ k j, parent k j < k

/-- A tuple of optional values is defined when all its entries are. -/
def allSome {J : Type*} {A : J → Type*} (v : ∀ j, Option (A j)) : Option (∀ j, A j) :=
  open Classical in
  if h : ∀ j, (v j).isSome then some (fun j => (v j).get (h j)) else none

/-- The computation of the graph on an input `inp` (its values at the input nodes): the result at
the node `k`, `none` when some operation on the way is undefined. -/
def Shape.eval {n : ℕ} (sh : Shape n) {X : Fin n → Type u}
    (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k)) (inp : ∀ k, X k) :
    (k : Fin n) → Option (X k)
  | k =>
    if sh.arity k = 0 then some (inp k) else
      (allSome (fun j => Shape.eval sh op inp (sh.parent k j))).bind (op k)
termination_by k => k.val
decreasing_by exact sh.parent_lt k j

/-- A computation is admissible when every tuple of arguments that is actually delivered to an
operation lies in the domain of compatible tuples `C k` of this operation. -/
def Shape.Admissible {n : ℕ} (sh : Shape n) {X : Fin n → Type u}
    (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k))
    (C : ∀ k, Set (∀ j, X (sh.parent k j))) (inp : ∀ k, X k) : Prop :=
  ∀ k, 0 < sh.arity k → ∀ a, (∀ j, sh.eval op inp (sh.parent k j) = some (a j)) → a ∈ C k

/-! ### Definition 348. Contextual factor of a domain of arguments -/

section ContextFactor
variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {𝒞 Y : Type*}

/-- The tuple equal to `x` on `A` and to `z` outside `A`. -/
def overrideOn (A : Finset ι) (x z : ∀ i, X i) : ∀ i, X i :=
  fun i => if i ∈ A then x i else z i

/-- Definition 348. The contextual factor `s_A` of the domain `A` for the response `O`: the value
`s_A(x)` is the equality class of the responses `O(x_A, x_ext, c)` over all external arguments
`x_ext` and all contexts `c`. The class is represented by the profile of the responses, the
function `(z, c) ↦ O(x_A, z_{ℐ∖A}, c)` on all tuples `z` (only the coordinates of `z` outside `A`
matter), so `s_A x = s_A x'` exactly when `x_A` and `x'_A` lie in one class. -/
def contextualFactor (O : (∀ i, X i) → 𝒞 → Y) (A : Finset ι) (x : ∀ i, X i) :
    (∀ i, X i) → 𝒞 → Y :=
  fun z c => O (overrideOn A x z) c

end ContextFactor

/-! ### Definition 351. Induced operations on contextual factors -/

section InducedOp
open LTIntRelease.LTInt.P01
variable {Q : Type u} {C : Q → Type v} {Y : Q → Type*}

/-- The operation `f̄` induced by `f` on the classes of the contextual factor (Definition 351):
apply `f` to representatives of the classes and take the class of the result. -/
def inducedOp (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q} (f : S.Op q)
    (s : ∀ i, Quotient (contextEquiv_setoid S O (S.arg f i))) :
    Option (Quotient (contextEquiv_setoid S O q)) :=
  (S.run f (fun i => (s i).out)).map (Quotient.mk (contextEquiv_setoid S O q))

end InducedOp

/-! ### Definition 353. Compositions of actual relations -/

/-- A finite type-consistent composition of declared actions `a : i → j` (a path in the typed
graph of actions). -/
inductive Path {ι : Type u} (act : ι → ι → Type v) : ι → ι → Type (max u v)
  | nil (i : ι) : Path act i i
  | cons {i j k : ι} (a : act i j) (p : Path act j k) : Path act i k

namespace Path
variable {ι : Type u} {act : ι → ι → Type v}

/-- The relation of normal results of a composition: composition of the relations `R_a`. -/
def rel {X : ι → Type*} (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) :
    {i k : ι} → Path act i k → X i → X k → Prop
  | _, _, .nil _ => fun x y => x = y
  | _, _, .cons a p => fun x z => ∃ y, R a x y ∧ rel R p y z

/-- The composition of partial operations on factors along a path. -/
def apply {A : ι → Type*} (F : ∀ ⦃i j⦄, act i j → A i → Option (A j)) :
    {i k : ι} → Path act i k → A i → Option (A k)
  | _, _, .nil _ => some
  | _, _, .cons a p => fun s => (F a s).bind (apply F p)

/-- The composition of kernels along a path (finite types). -/
def kernel {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (K : ∀ ⦃i j⦄, act i j → X i → X j → ℝ) :
    {i k : ι} → Path act i k → X i → X k → ℝ
  | _, _, .nil _ => fun x y => if x = y then 1 else 0
  | _, _, .cons a p => fun x z => ∑ y, K a x y * kernel K p y z

/-- The sum of the uniform errors `ε_a` of the actions of a composition. -/
def errSum (ε : ∀ ⦃i j⦄, act i j → ℝ) : {i k : ι} → Path act i k → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons a p => ε a + errSum ε p

/-- The sum of the mean errors with respect to the actual input measure at each step: the error
of a step is the sum over `z` of `μ(z) · TV(π_* K_a(z, ·), k_a(π z, ·))` for the measure `μ`
that reaches it. -/
def meanError {X A : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (π : ∀ i, X i → A i)
    (K : ∀ ⦃i j⦄, act i j → X i → X j → ℝ) (k : ∀ ⦃i j⦄, act i j → A i → A j → ℝ) :
    {i l : ι} → Path act i l → (X i → ℝ) → ℝ
  | _, _, .nil _ => fun _ => 0
  | _, _, @Path.cons _ _ i j _ a p => fun μ =>
      (∑ z, μ z * LTIntRelease.LTabs.A10.tv (P01R.push (π j) (K a z)) (k a (π i z))) +
        meanError π K k p (P01R.interpreted (K a) μ)

end Path

/-! ### Definition 356. Refinement step and stable system of equivalences -/

section Refinement
variable {ι : Type u} {act : ι → ι → Type v} {X : ι → Type w}

/-- The set of classes `{[y]_{E_j} : z R_a y}` of the normal results of the action `a` at `z`. -/
def successorClasses (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) (E : ∀ i, Setoid (X i))
    {i j : ι} (a : act i j) (z : X i) : Set (Quotient (E j)) :=
  {c | ∃ y, R a z y ∧ Quotient.mk (E j) y = c}

/-- The relation (B3) of the refinement step: `z E^{n+1} z'` iff `z E^n z'` and the sets of
classes of the normal results of every declared action coincide. -/
def refineRel (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) (E : ∀ i, Setoid (X i)) (i : ι)
    (z z' : X i) : Prop :=
  (E i).r z z' ∧ ∀ (j : ι) (a : act i j),
    successorClasses R E a z = successorClasses R E a z'

theorem refineRel_equivalence (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop)
    (E : ∀ i, Setoid (X i)) (i : ι) : Equivalence (refineRel R E i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact ⟨(E i).iseqv.refl z, fun _ _ => rfl⟩
  · intro z z' h
    exact ⟨(E i).iseqv.symm h.1, fun j a => (h.2 j a).symm⟩
  · intro z z' z'' h h'
    exact ⟨(E i).iseqv.trans h.1 h'.1, fun j a => (h.2 j a).trans (h'.2 j a)⟩

/-- Definition 356. The refinement step from `(E_i^n)` to `(E_i^{n+1})`. -/
def refineStep (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) (E : ∀ i, Setoid (X i)) :
    ∀ i, Setoid (X i) := fun i => ⟨refineRel R E i, refineRel_equivalence R E i⟩

/-- The sequence `E^0, E^1, ...` of refinements of the initial equivalences `E^0`. -/
def refinementSeq (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) (E0 : ∀ i, Setoid (X i)) :
    ℕ → ∀ i, Setoid (X i)
  | 0 => E0
  | n + 1 => refineStep R (refinementSeq R E0 n)

end Refinement

/-! ### Definition 363. Relative module and evaluation -/

section Module
variable {H H' : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup H'] [Module ℝ H']

/-- Definition 363. The natural transition `W/D → E(W)/E(D)` of the relative spaces
(a relative space `W/D` is realized as the image `W.map D.mkQ` in `H/D`). -/
def evalTransition (E : H →ₗ[ℝ] H') (D W : Submodule ℝ H) :
    W.map D.mkQ →ₗ[ℝ] (W.map E).map (D.map E).mkQ := by
  let f := D.mapQ (D.map E) E (fun x hx => Submodule.mem_map_of_mem hx)
  refine (f.comp (W.map D.mkQ).subtype).codRestrict _ ?_
  intro z
  obtain ⟨w, hw, he⟩ := z.property
  refine ⟨E w, Submodule.mem_map_of_mem hw, ?_⟩
  change (D.map E).mkQ (E w) = f z.1
  rw [← he]
  rfl

end Module

/-! ### Definition 365. Characters, projectors and the support of a table -/

section Characters

/-- The group `G = {-1, 1}^n`. -/
abbrev SignGroup (n : ℕ) : Type := Fin n → ℤˣ

/-- The character `ξ_I(g) = ∏_{i ∈ I} g_i`. -/
def character {n : ℕ} (I : Finset (Fin n)) (g : SignGroup n) : ℝ :=
  ∏ i ∈ I, (((g i : ℤˣ) : ℤ) : ℝ)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The projector `P_I = |G|⁻¹ ∑_g ξ_I(g) ρ(g)` of the character `I` in the representation `ρ`. -/
def projector (ρ : Representation ℝ (SignGroup n) V) (I : Finset (Fin n)) : V →ₗ[ℝ] V :=
  (1 / (Fintype.card (SignGroup n) : ℝ)) • ∑ g, character I g • ρ g

/-- The coefficient `v_I = |G|⁻¹ ∑_g ξ_I(g) W(g)` of a table `W : G → V` at the character `I`
(for an equivariant table `W g = ρ g (W 1)` it equals `P_I (W 1)`). -/
def coefficient (W : SignGroup n → V) (I : Finset (Fin n)) : V :=
  (1 / (Fintype.card (SignGroup n) : ℝ)) • ∑ g, character I g • W g

/-- The character support of a table: the indices `I` with `v_I ≠ 0`. -/
def charSupport (W : SignGroup n → V) : Set (Finset (Fin n)) :=
  {I | coefficient W I ≠ 0}

/-- The order of a table: the maximal `|I|` in its character support (zero for the zero table). -/
def tableOrder (W : SignGroup n → V) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun I => coefficient W I ≠ 0)).sup Finset.card

/-- An index as its indicator vector in `𝔽₂ⁿ`; the symmetric difference is the sum. -/
def indexVector {n : ℕ} (I : Finset (Fin n)) : Fin n → ZMod 2 :=
  open Classical in fun i => if i ∈ I then 1 else 0

theorem character_mul {n : ℕ} (I : Finset (Fin n)) (g h : SignGroup n) :
    character I (g * h) = character I g * character I h := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

theorem character_one {n : ℕ} (I : Finset (Fin n)) : character I 1 = 1 := by
  unfold character
  simp

/-- The one-dimensional representation of `G` with the character `ξ_I`. -/
def charRep (n : ℕ) (I : Finset (Fin n)) : Representation ℝ (SignGroup n) ℝ where
  toFun g := character I g • LinearMap.id
  map_one' := by
    ext
    simp [character_one]
  map_mul' g h := by
    ext
    simp [character_mul, mul_comm]

/-- The permutation representation of `G` on the functions on a set `Chan` of channels on which
`G` acts. -/
def permRep (n : ℕ) (Chan : Type*) [MulAction (SignGroup n) Chan] :
    Representation ℝ (SignGroup n) (Chan → ℝ) where
  toFun g := LinearMap.funLeft ℝ ℝ (fun c : Chan => g⁻¹ • c)
  map_one' := by
    ext x c
    simp
  map_mul' g h := by
    ext x c
    simp [mul_smul]

/-- The normalized weights `w_j / ∑_{i ∈ M} w_i` of one head of an aggregation with the mask `M`,
where the weight `w_j(g) = ψ_j(β(ρ_Q(g) q, ρ_K(g) k_j))` is a function of the pairing of the
query and the key of the position `j`. -/
def attentionWeight {n : ℕ} {U U' J : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup U'] [Module ℝ U'] (β : U →ₗ[ℝ] U' →ₗ[ℝ] ℝ)
    (ρQ : Representation ℝ (SignGroup n) U) (ρK : Representation ℝ (SignGroup n) U')
    (ψ : J → ℝ → ℝ) (M : Finset J) (q : U) (k : J → U') (j : J) (g : SignGroup n) : ℝ :=
  ψ j (β (ρQ g q) (ρK g (k j))) / ∑ i ∈ M, ψ i (β (ρQ g q) (ρK g (k i)))

end Characters

end
end LTIntRelease.LTInt.Ch4
