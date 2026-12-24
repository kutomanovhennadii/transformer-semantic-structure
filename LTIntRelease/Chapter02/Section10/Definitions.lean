/- Definitions of Section 2.10 of the paper: "The Mass Algebra".
Definitions 168, 172, 175 and 178. The statements are in `Section10.lean`.

Assignments of a factor system are global, as in `Chapter02/Revised/Semiring.lean`: `Val(V)` is the
type `∀ x, X x` of all assignments, a factor `ψ_j` is a function of an assignment that depends only on
the variables `V_j` (`P01R.DependsOn`), and the sum over `w ∈ Val(V_A)` with `w|_{I_A} = i` is the sum
`P01R.sumOut (V_A \ I_A)` over the assignments that agree with `i` outside `V_A \ I_A`. -/
import LTIntRelease.Chapter02.Revised.Ident

namespace LTIntRelease.LTInt.Ch2
open Finset P01 P01R
open scoped NNReal
noncomputable section
universe u v w

/-! ### Definition 168. Factor system and block mass -/

/-- Definition 168. A finite factor system: a finite set `V` of typed variables with finite carriers `X x`
(the variables are all the elements of `Var`; `Val(V)` is `∀ x, X x`) and a family of nonnegative factors
`ψ_j : Val(V_j) → ℝ≥0`, `V_j ⊆ V`, `j ∈ J` (`scope j` is `V_j`; `ψ j` is a function of an assignment
that depends only on `V_j`). Each variable enters at least one factor: `V = ⋃_{j∈J} V_j`. -/
structure FactorSystem (Var : Type u) [Fintype Var] [DecidableEq Var] (X : Var → Type v)
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] where
  /-- the finite set `J` of indices of the factors. -/
  J : Type w
  /-- finiteness of `J`. -/
  [fintypeJ : Fintype J]
  /-- decidable equality on `J`. -/
  [decJ : DecidableEq J]
  /-- the variables `V_j` of the factor `ψ_j`. -/
  scope : J → Finset Var
  /-- the factors `ψ_j`. -/
  ψ : J → (∀ x, X x) → ℝ≥0
  /-- `ψ_j` is a function of `Val(V_j)`. -/
  dep : ∀ j, P01R.DependsOn (ψ j) (scope j)
  /-- every variable enters at least one factor. -/
  cover : ∀ x, ∃ j, x ∈ scope j

attribute [instance] FactorSystem.fintypeJ FactorSystem.decJ

namespace FactorSystem
variable {Var : Type u} [Fintype Var] [DecidableEq Var] {X : Var → Type v}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] (F : FactorSystem.{u, v, w} Var X)

/-- Definition 168. The unnormalized joint law `Ψ(v) = ∏_{j∈J} ψ_j(v|_{V_j})`. -/
def Ψ (v : ∀ x, X x) : ℝ≥0 := ∏ j, F.ψ j v

/-- Definition 168. The variables `V_A = ⋃_{j∈A} V_j` of a block `A ⊆ J` of factors. -/
def blockVars (A : Finset F.J) : Finset Var := A.biUnion F.scope

/-- Definition 168. The product `∏_{j∈A} ψ_j` of the factors of a block `A`. -/
def blockFactor (A : Finset F.J) (v : ∀ x, X x) : ℝ≥0 := ∏ j ∈ A, F.ψ j v

/-- Definition 168. `I` is an interface of the block `A` with the required observable and output roles
`R`: `I ⊆ V_A`, `I` contains all variables of `V_A` that enter factors outside `A`, and `I` contains
all required roles that lie in `V_A`. -/
def IsInterface (A : Finset F.J) (R I : Finset Var) : Prop :=
  I ⊆ F.blockVars A ∧ (∀ x ∈ F.blockVars A, (∃ j, j ∉ A ∧ x ∈ F.scope j) → x ∈ I) ∧
    ∀ x ∈ R, x ∈ F.blockVars A → x ∈ I

/-- Definition 168. The mass of the block `A` on the interface `I`,
`m_A(i) = ∑_{w ∈ Val(V_A), w|_I = i} ∏_{j∈A} ψ_j(w|_{V_j})`; the assignment `i` stands for a value of the
interface (only its values on `I` matter). -/
def blockMass (A : Finset F.J) (I : Finset Var) (i : ∀ x, X x) : ℝ≥0 :=
  sumOut (F.blockVars A \ I) (F.blockFactor A) i

/-- Definition 168 (notation of Theorem 170). The continuation law of the variable `yB`:
`P(y | x, c)` is the share of the unnormalized joint law with `v(Y_B) = y`; it is a law for a positive
total mass. -/
def continuationLaw (yB : Var) (y : X yB) : ℝ≥0 :=
  (∑ v ∈ univ.filter (fun v : ∀ x, X x => v yB = y), F.Ψ v) / ∑ v, F.Ψ v

/-- Theorem 170 (notation). The mass `k_c(i, y)` of the block `B` at the value `i` of the interface of the
block `A` and the value `y` of the continuation variable `Y_B`:
the sum of `∏_{j∈B} ψ_j(w|_{V_j})` over `w ∈ Val(V_B)` with `w|_{V_B ∩ I_A} = i|_{V_B ∩ I_A}` and
`w(Y_B) = y`. -/
def kc (B : Finset F.J) (IA : Finset Var) (yB : Var) (i : ∀ x, X x) (y : X yB) : ℝ≥0 :=
  sumOut (F.blockVars B \ insert yB IA) (F.blockFactor B) (Function.update i yB y)

end FactorSystem

/-! ### Definition 172. Kernel of a fragment and its operator -/

/-- Definition 172. The kernel of an unfinished fragment: a nonnegative matrix `K : S × T → ℝ≥0`, where
`K(s, t)` is the joint likelihood of observing the fragment and of the transition from the input state
`s` to the output state `t`. -/
structure FragmentKernel (S : Type u) (T : Type v) where
  /-- the matrix `K`. -/
  mat : Matrix S T ℝ
  /-- the entries are nonnegative. -/
  nonneg : ∀ s t, 0 ≤ mat s t

namespace FragmentKernel
variable {S : Type u} {T : Type v}

/-- Definition 172. The fragment operator `Φ_K(π) = πK / (πK𝟏)` (the paper takes distributions `π` with
`πK𝟏 > 0`). -/
def operator [Fintype S] [Fintype T] (K : FragmentKernel S T) (π : S → ℝ) : T → ℝ :=
  P01R.fragOp K.mat π

/-- The product `KL` of kernels `K : S × T` and `L : T × U` is a kernel. -/
def comp {U : Type w} [Fintype T] (K : FragmentKernel S T) (L : FragmentKernel T U) :
    FragmentKernel S U where
  mat := K.mat * L.mat
  nonneg s u := Finset.sum_nonneg (fun t _ => mul_nonneg (K.nonneg s t) (L.nonneg t u))

/-- The kernel `λK` for `λ > 0`. -/
def smul (c : ℝ) (hc : 0 < c) (K : FragmentKernel S T) : FragmentKernel S T where
  mat := c • K.mat
  nonneg s t := mul_nonneg hc.le (K.nonneg s t)

end FragmentKernel

/-- Definition 172. Two nonnegative masses on `S` are proportional with a positive factor. -/
def ProjRel {S : Type u} (m m' : S → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ m' = c • m

/-- Definition 172. The nonzero nonnegative masses on `S`. -/
def NonzeroMass (S : Type u) : Type u := {m : S → ℝ // (∀ s, 0 ≤ m s) ∧ m ≠ 0}

/-- Definition 172. Proportionality with a positive factor is an equivalence on nonzero masses. -/
def projSetoid (S : Type u) : Setoid (NonzeroMass S) where
  r m m' := ProjRel m.1 m'.1
  iseqv :=
    { refl := fun m => ⟨1, one_pos, (one_smul ℝ m.1).symm⟩
      symm := fun {m m'} h => by
        obtain ⟨c, hc, e⟩ := h
        refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
        rw [e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      trans := fun {m m' m''} h h' => by
        obtain ⟨c, hc, e⟩ := h
        obtain ⟨c', hc', e'⟩ := h'
        exact ⟨c' * c, mul_pos hc' hc, by rw [e', e, smul_smul]⟩ }

/-- Definition 172. A projective object `[m]`: a nonzero nonnegative mass up to a positive factor. -/
def ProjectiveObject (S : Type u) : Type u := Quotient (projSetoid S)

/-! ### Definition 175. Deterministic kernel -/

section Deterministic
variable {T : Type u} {B : Type v}

/-- Definition 175. The deterministic kernel `K_f(b; a) = 𝟙{f⁺(a) = b}` of a constructor. A typed partial
constructor `f : A₁ × ⋯ × A_k ⇀ B` on finite carriers is given by its strict totalization
`f⁺ : A₁ × ⋯ × A_k → B ∪ {⊥}` with `⊥ = none` outside the domain of definition; `T` is the set of tuples of
arguments (for a `k`-ary constructor `T = ∀ i : Fin k, A i`). -/
def detKernel [DecidableEq B] (f : T → Option B) (b : Option B) (a : T) : ℝ≥0 :=
  if f a = b then 1 else 0

/-- Definition 175. The action on masses `(L_f m)(b) = ∑_a K_f(b; a) m(a)`. -/
def massAction [Fintype T] [DecidableEq B] (f : T → Option B) (m : T → ℝ≥0) (b : Option B) : ℝ≥0 :=
  ∑ a, detKernel f b a * m a

/-- Definition 175 (Proposition 177). The strict extension `g⁺ : B ∪ {⊥} → C ∪ {⊥}` of a partial unary
constructor `g : B ⇀ C`. -/
def strictExt {C : Type w} (g : B → Option C) : Option B → Option C := fun b => b.bind g

/-- Proposition 177. The domain of definition of a partial constructor. -/
def ctorDomain (f : T → Option B) : Set T := {a | (f a).isSome}

/-- Proposition 177, item 3. The Boolean variant of the action on masses: the sum is replaced by a
disjunction and the product by a conjunction, applied to the indicator of a set `D` of tuples. -/
def boolAction (f : T → Option B) (D : Set T) (b : Option B) : Prop := ∃ a, a ∈ D ∧ f a = b

end Deterministic

/-! ### Definition 178. Mass algebra -/

section MassAlgebra
variable {Q : Type u} (Sx : Q → Type v) [∀ q, Fintype (Sx q)]

/-- Definition 178. The operations of the mass algebra with the result of type `q`: application of a kernel
`m ↦ mK` for a nonnegative matrix `K : S × T → ℝ≥0`; multiplication by a likelihood `m ↦ m ⊙ e`; multilinear
composition `(m_A, m_B) ↦ m_C`, `m_C(t) = ∑_{i,j} L(t, i, j) m_A(i) m_B(j)` with nonnegative `L`; the sum of
alternatives `(m₁, m₂) ↦ m₁ + m₂` on one type. -/
inductive MassOp : Q → Type (max u v) where
  /-- application of a kernel. -/
  | kernel {s t : Q} (K : Matrix (Sx s) (Sx t) ℝ≥0) : MassOp t
  /-- multiplication by a likelihood. -/
  | likelihood {q : Q} (e : Sx q → ℝ≥0) : MassOp q
  /-- multilinear composition. -/
  | multilinear {a b t : Q} (L : Sx t → Sx a → Sx b → ℝ≥0) : MassOp t
  /-- the sum of alternatives. -/
  | sum (q : Q) : MassOp q

namespace MassOp
variable {Sx}

/-- Number of arguments of an operation. -/
@[reducible] def arity : {q : Q} → MassOp Sx q → ℕ
  | _, .kernel _ => 1
  | _, .likelihood _ => 1
  | _, .multilinear _ => 2
  | _, .sum _ => 2

/-- The types of the arguments of an operation. -/
def arg : {q : Q} → (f : MassOp Sx q) → Fin f.arity → Q
  | _, .kernel (s := s) _, _ => s
  | _, .likelihood (q := q) _, _ => q
  | _, .multilinear (a := a) (b := b) _, i => if i.1 = 0 then a else b
  | _, .sum q, _ => q

/-- The value of an operation: a nonnegative mass of the result type. All operations are total. -/
def eval : {q : Q} → (f : MassOp Sx q) → (∀ i : Fin f.arity, Mass Sx (f.arg i)) → Mass Sx q
  | _, .kernel K, a => fun t => ∑ s, a ⟨0, Nat.one_pos⟩ s * K s t
  | _, .likelihood e, a => fun s => a ⟨0, Nat.one_pos⟩ s * e s
  | _, .multilinear L, a => fun t =>
      ∑ i, ∑ j, L t i j * a ⟨0, Nat.zero_lt_two⟩ i * a ⟨1, Nat.one_lt_two⟩ j
  | _, .sum _, a => fun s => a ⟨0, Nat.zero_lt_two⟩ s + a ⟨1, Nat.one_lt_two⟩ s

end MassOp

/-- Definition 178. A declared subsignature of the mass algebra: a set of operations `D q` of each result
type `q` that are available as contexts. Its signature in the sense of `P01.Signature` has the masses as
carriers; all operations are total (`run` returns `some`). -/
def massSignature (D : ∀ q, Set (MassOp Sx q)) : P01.Signature Q (Mass Sx) where
  Op q := {f : MassOp Sx q // f ∈ D q}
  arity f := f.1.arity
  arg f := f.1.arg
  run f a := some (f.1.eval a)

/-- Definition 178. The values of the closed expressions (expressions without a hole) built from the
operations of `D` and the declared constants `Cst`. -/
inductive ClosedVal (D : ∀ q, Set (MassOp Sx q)) (Cst : ∀ q, Set (Mass Sx q)) :
    ∀ q, Mass Sx q → Prop
  /-- a declared constant. -/
  | const {q : Q} {n : Mass Sx q} (hn : n ∈ Cst q) : ClosedVal D Cst q n
  /-- an operation applied to closed expressions. -/
  | op {q : Q} (f : MassOp Sx q) (hf : f ∈ D q) (a : ∀ i : Fin f.arity, Mass Sx (f.arg i))
      (ha : ∀ i, ClosedVal D Cst (f.arg i) (a i)) : ClosedVal D Cst q (f.eval a)

/-- Definition 178. The contexts of the mass algebra with the declared subsignature `D` and the declared
constants `Cst`: finite expressions with one occurrence of the hole, built from operations of `D`, in which
the arguments that do not contain the hole are closed expressions, that is, their values are `ClosedVal`.
(If `Cst q` is the set of all masses of type `q`, these are the contexts of `P01.IsContext` of the signature
`massSignature Sx D`: `massEquiv_univ_iff` in `Section10/Lemmas.lean`.) -/
inductive IsMassContext (D : ∀ q, Set (MassOp Sx q)) (Cst : ∀ q, Set (Mass Sx q)) :
    (q r : Q) → (Mass Sx q → Mass Sx r) → Prop
  /-- the identity context. -/
  | ident (q : Q) : IsMassContext D Cst q q id
  /-- a context `E ∘ f(c₁, …, -, …, c_m)` with the hole at the position `j`. -/
  | cons {r s : Q} (f : MassOp Sx r) (hf : f ∈ D r) (a : ∀ i : Fin f.arity, Mass Sx (f.arg i))
      (j : Fin f.arity) (ha : ∀ i, i ≠ j → ClosedVal Sx D Cst (f.arg i) (a i))
      (E : Mass Sx r → Mass Sx s)
      (hE : IsMassContext D Cst r s E) :
      IsMassContext D Cst (f.arg j) s (fun x => E (f.eval (P01.replaceArg a j x)))

/-- Definition 178. The contextual equivalence `≈` of the mass algebra with the declared subsignature `D`
and the declared constants `Cst`: two masses of type `q` are equivalent if the observations
`O(E[m])`, `O(E[m'])` coincide in every context `E`. The observation is `O_S(m) = m / ∑ m` for `m ≠ 0`
and `O_S(0) = ∗` (`none`): `P01R.massObs`. -/
def MassEquiv (D : ∀ q, Set (MassOp Sx q)) (Cst : ∀ q, Set (Mass Sx q)) (q : Q) (m m' : Mass Sx q) :
    Prop :=
  ∀ r (E : Mass Sx q → Mass Sx r), IsMassContext Sx D Cst q r E → massObs Sx r (E m) = massObs Sx r (E m')

/-- Corollary 180 (notation). The equivalence `≈^𝒦` of a system of contexts `𝒦` of the mass algebra on
the masses of type `q`, as a setoid. -/
def kSetoid (D : ∀ q, Set (MassOp Sx q)) (K : ContextSystem (massSignature Sx D)) (q : Q) :
    Setoid (Mass Sx q) where
  r a b := KEquiv (massSignature Sx D) (massObs Sx) K q (some a) (some b)
  iseqv :=
    { refl := fun _ _ _ _ => rfl
      symm := fun h r E hE => (h r E hE).symm
      trans := fun h h' r E hE => (h r E hE).trans (h' r E hE) }

end MassAlgebra

end

end LTIntRelease.LTInt.Ch2
