/- Definitions of Section 2.3 of the paper: "Algebra of Operations on Patterns".
Definitions 109, 111 and 113. The numbered results are in `Section03.lean`.

Relational blocks use the existing vocabulary of `Chapter02/Core/Relations.lean`:
`P01.Assignment`, `P01.restrict`, `P01.project`, `P01.UnionScope`, `P01.Interface`,
`P01.joinOut`. -/
import LTIntRelease.Chapter02.Section02.Lemmas
import LTIntRelease.Chapter02.Core.Relations

namespace LTIntRelease.LTInt.Ch2
universe u v w z

/-! ### Definition 109. Partial composition of patterns -/

section Composition
variable {Q : Type u} {C : Q → Type v}

/-- Definition 109. `D = R ∩ Dom(f) ∩ ∏ A_i`: the set of jointly admissible tuples, for the
constructor `f`, the sets of instances `A_i` of the arguments and the joint constraint `R`
(the whole product if there is no separate constraint). -/
def jointDomain (S : P01.Signature.{u, v, w} Q C) {q : Q} (f : S.Op q)
    (A : ∀ i, Set (C (S.arg f i))) (R : Set (∀ i, C (S.arg f i))) :
    Set (∀ i, C (S.arg f i)) :=
  R ∩ ctorDom S f ∩ {a | ∀ i, a i ∈ A i}

/-- Definition 109. `B = f[D]`: the set of instances of the result. -/
def compositionInstances (S : P01.Signature.{u, v, w} Q C) {q : Q} (f : S.Op q)
    (A : ∀ i, Set (C (S.arg f i))) (R : Set (∀ i, C (S.arg f i))) : Set (C q) :=
  {b | ∃ a ∈ jointDomain S f A R, S.run f a = some b}

/-- Lemma 112. `D_joint`: the tuples of argument values that are obtained by one admissible common
substitution `w ∈ U` (the argument `i` has the value `val w i`) and belong to `Dom(f)`. -/
def jointTuples (S : P01.Signature.{u, v, w} Q C) {q : Q} (f : S.Op q) {W : Type z}
    (U : Set W) (val : W → ∀ i, Option (C (S.arg f i))) : Set (∀ i, C (S.arg f i)) :=
  {a | a ∈ ctorDom S f ∧ ∃ w ∈ U, ∀ i, val w i = some (a i)}

end Composition

/-! #### The scheme of the result of a composition

"The scheme of the result uses a joint set of variables and the expression `f` over the schemes of
the arguments" (Definition 109). For constructive arguments `P_1, …, P_m` the joint set of
variables is the disjoint union of the sets of variables of the arguments, the expression is
`f(e_1, …, e_m)`, and a joint substitution is admissible if its restriction to every argument is
admissible for that argument and the tuple of the values of the arguments satisfies the joint
constraint `R`. -/

section ComposeScheme
variable {Q : Type u} (S : LangSignature.{u, v, w} Q) {q : Q} (f : S.ctor.Op q)
  (P : ∀ i, ConstructiveScheme S (S.ctor.arg f i))

/-- Definition 109. The joint variables of the composition: the disjoint union of the variables of
the arguments, with their types. -/
abbrev ConstructiveScheme.composeTy : (Σ j, (P j).X) → Q :=
  fun x => (P x.1).ty x.2

/-- Definition 109. The restriction of a joint substitution to the variables of the argument `i`. -/
def ConstructiveScheme.composeVal (i : Fin (S.ctor.arity f))
    (u : Valuation S (ConstructiveScheme.composeTy S f P)) : Valuation S (P i).ty :=
  fun x => u ⟨i, x⟩

/-- Definition 109. The variable `x` of the argument `i`, as a joint variable. -/
def ConstructiveScheme.composeVar (i : Fin (S.ctor.arity f)) (x : (P i).X) :
    SchemeExpr S (ConstructiveScheme.composeTy S f P) ((P i).ty x) :=
  SchemeExpr.var (⟨i, x⟩ : Σ j, (P j).X)

/-- Definition 109. The expression `e_i` of the argument `i`, written over the joint variables. -/
def ConstructiveScheme.composeArg (i : Fin (S.ctor.arity f)) :
    SchemeExpr S (ConstructiveScheme.composeTy S f P) (S.ctor.arg f i) :=
  (P i).e.subst (ConstructiveScheme.composeVar S f P i)

/-- Definition 109. The scheme of the composition of the constructive schemes `P_1, …, P_m` by the
constructor `f` under the joint constraint `R`: the joint set of variables, the expression
`f(e_1, …, e_m)` and the predicate of the admissible joint substitutions. -/
def ConstructiveScheme.compose (R : Set (∀ i, S.C (S.ctor.arg f i))) : ConstructiveScheme S q where
  X := Σ j, (P j).X
  ty := ConstructiveScheme.composeTy S f P
  finite := by
    haveI : ∀ i, Finite (P i).X := fun i => (P i).finite
    infer_instance
  e := SchemeExpr.app f (ConstructiveScheme.composeArg S f P)
  H := {u | (∀ i, ConstructiveScheme.composeVal S f P i u ∈ (P i).H) ∧
    ∃ a ∈ R, ∀ i, (P i).e.eval (ConstructiveScheme.composeVal S f P i u) = some (a i)}

/-- The value of the expression `e_i` over the joint variables is the value of `e_i` at the
restriction of the joint substitution. -/
theorem ConstructiveScheme.composeArg_eval (i : Fin (S.ctor.arity f))
    (u : Valuation S (ConstructiveScheme.composeTy S f P)) :
    (ConstructiveScheme.composeArg S f P i).eval u =
      (P i).e.eval (ConstructiveScheme.composeVal S f P i u) :=
  SchemeExpr.eval_subst (ConstructiveScheme.composeVar S f P i) u
    (ConstructiveScheme.composeVal S f P i u) (fun _ => rfl) (P i).e

/-- Lemma 112, item 1 (the general form): for a constructive scheme whose expression is
`f(e_1, …, e_m)`, the set of values is `f[D_joint]`. -/
theorem inst_app_eq_image (P : ConstructiveScheme S q) (args : ∀ i, SchemeExpr S P.ty (S.ctor.arg f i))
    (h : P.e = SchemeExpr.app f args) :
    P.inst = {b | ∃ a ∈ jointTuples S.ctor f P.H (fun u i => (args i).eval u),
      S.ctor.run f a = some b} := by
  ext b
  constructor
  · rintro ⟨u, hu, hb⟩
    rw [h] at hb
    simp only [SchemeExpr.eval] at hb
    by_cases hdef : ∀ i, ((args i).eval u).isSome
    · rw [dif_pos hdef] at hb
      exact ⟨fun i => ((args i).eval u).get (hdef i), ⟨⟨b, hb⟩, u, hu,
        fun i => (Option.some_get (hdef i)).symm⟩, hb⟩
    · rw [dif_neg hdef] at hb
      exact absurd hb (by simp)
  · rintro ⟨a, ⟨-, u, hu, hev⟩, hrun⟩
    have hev' : ∀ i, (args i).eval u = some (a i) := hev
    have hdef : ∀ i, ((args i).eval u).isSome := fun i => by rw [hev' i]; rfl
    refine ⟨u, hu, ?_⟩
    rw [h]
    simp only [SchemeExpr.eval]
    rw [dif_pos hdef]
    have : (fun i => ((args i).eval u).get (hdef i)) = a := by
      funext i
      simp [hev' i]
    rw [this]
    exact hrun

/-- Lemma 112, item 2: for the composition of constructive schemes, whose variables are the
disjoint union of the variables of the arguments (independent variables) and whose joint
constraint `R` depends only on the values of the arguments, `D_joint = D`. -/
theorem jointTuples_independent (R : Set (∀ i, S.C (S.ctor.arg f i))) :
    jointTuples S.ctor f (ConstructiveScheme.compose S f P R).H
      (fun u i => (ConstructiveScheme.composeArg S f P i).eval u) =
    jointDomain S.ctor f (fun i => (P i).inst) R := by
  ext a
  constructor
  · rintro ⟨hdom, u, ⟨hH, a', haR, hev'⟩, hev⟩
    have hev0 : ∀ i, (ConstructiveScheme.composeArg S f P i).eval u = some (a i) := hev
    have haa : a' = a := by
      funext i
      refine Option.some.inj ((hev' i).symm.trans ?_)
      rw [← ConstructiveScheme.composeArg_eval S f P i u]
      exact hev0 i
    subst haa
    exact ⟨⟨haR, hdom⟩, fun i => ⟨ConstructiveScheme.composeVal S f P i u, hH i, hev' i⟩⟩
  · rintro ⟨⟨haR, hdom⟩, hA⟩
    choose v hH hev using hA
    let u : Valuation S (ConstructiveScheme.composeTy S f P) := fun x => v x.1 x.2
    have hu : ∀ i, ConstructiveScheme.composeVal S f P i u = v i := fun i => rfl
    refine ⟨hdom, u, ⟨fun i => hH i, a, haR, fun i => hev i⟩, fun i => ?_⟩
    show (ConstructiveScheme.composeArg S f P i).eval u = some (a i)
    rw [ConstructiveScheme.composeArg_eval S f P i u, hu i]
    exact hev i

/-- The set of instances of the composition scheme is `B = f[D]` of Definition 109 (Lemma 112,
items 1 and 2). -/
theorem ConstructiveScheme.compose_inst (R : Set (∀ i, S.C (S.ctor.arg f i))) :
    (ConstructiveScheme.compose S f P R).inst =
      compositionInstances S.ctor f (fun i => (P i).inst) R := by
  calc (ConstructiveScheme.compose S f P R).inst
      = {b | ∃ a ∈ jointTuples S.ctor f (ConstructiveScheme.compose S f P R).H
          (fun u i => (ConstructiveScheme.composeArg S f P i).eval u),
          S.ctor.run f a = some b} :=
        inst_app_eq_image S f (ConstructiveScheme.compose S f P R)
          (ConstructiveScheme.composeArg S f P) rfl
    _ = compositionInstances S.ctor f (fun i => (P i).inst) R := by
        rw [jointTuples_independent S f P R]
        rfl

end ComposeScheme

/-- Definition 109. The constructive scheme of a scheme, if it is constructive. -/
def PatternScheme.constructive? {Q : Type u} {S : LangSignature.{u, v, w} Q} {q : Q} :
    PatternScheme S q → Option (ConstructiveScheme S q)
  | .constructive P => some P
  | .structural _ => none

/-- A constructive scheme has the instances of the scheme that it came from. -/
theorem PatternScheme.inst_get_constructive? {Q : Type u} {S : LangSignature.{u, v, w} Q} {q : Q}
    {P : PatternScheme S q} (h : P.constructive?.isSome = true) :
    (P.constructive?.get h).inst = P.inst := by
  cases P with
  | constructive Pc => rfl
  | structural pred => simp [PatternScheme.constructive?] at h

/-- Definition 109. The scheme of the result of the composition by `f` of the schemes `P_i` under
the joint constraint `R`. If all the arguments are constructive schemes, the result is the
constructive scheme with the joint set of variables and the expression `f(e_1, …, e_m)`
(`ConstructiveScheme.compose`); if some argument is a structural predicate, the result is the
structural predicate `B`, whose membership is determined by the existence of a tuple from `D`. -/
noncomputable def PatternScheme.compose {Q : Type u} (S : LangSignature.{u, v, w} Q) {q : Q}
    (f : S.ctor.Op q) (P : ∀ i, PatternScheme S (S.ctor.arg f i))
    (R : Set (∀ i, S.C (S.ctor.arg f i))) : PatternScheme S q := by
  classical
  exact if h : ∀ i, (P i).constructive?.isSome = true then
    .constructive (ConstructiveScheme.compose S f (fun i => ((P i).constructive?).get (h i)) R)
  else .structural (compositionInstances S.ctor f (fun i => (P i).inst) R)

/-- The scheme of the result of a composition has the set of instances `B = f[D]`. -/
theorem PatternScheme.compose_inst {Q : Type u} (S : LangSignature.{u, v, w} Q) {q : Q}
    (f : S.ctor.Op q) (P : ∀ i, PatternScheme S (S.ctor.arg f i))
    (R : Set (∀ i, S.C (S.ctor.arg f i))) :
    (PatternScheme.compose S f P R).inst =
      compositionInstances S.ctor f (fun i => (P i).inst) R := by
  classical
  unfold PatternScheme.compose
  by_cases h : ∀ i, (P i).constructive?.isSome = true
  · rw [dif_pos h]
    exact (ConstructiveScheme.compose_inst S f (fun i => ((P i).constructive?).get (h i)) R).trans
      (congrArg (fun A => compositionInstances S.ctor f A R)
        (funext fun i => PatternScheme.inst_get_constructive? (h i)))
  · rw [dif_neg h]
    rfl

/-- Definition 109. The composition of the realizable patterns `P_1, …, P_m` by the constructor `f`
under the joint constraint `R`. It is defined when `D ≠ ∅` (the hypothesis `hD`); its set of
instances is `B = f[D]`, and its scheme is `PatternScheme.compose`: a constructive scheme with the
joint set of variables when all the arguments are constructive. -/
noncomputable def composePattern {Q : Type u} (S : LangSignature.{u, v, w} Q) {q : Q}
    (f : S.ctor.Op q) (P : ∀ i, Pattern S (S.ctor.arg f i))
    (R : Set (∀ i, S.C (S.ctor.arg f i)))
    (hD : (jointDomain S.ctor f (fun i => (P i).inst) R).Nonempty) : Pattern S q where
  scheme := PatternScheme.compose S f (fun i => (P i).scheme) R
  realizable := by
    obtain ⟨a, haD⟩ := hD
    obtain ⟨x, hx⟩ := haD.1.2
    change (PatternScheme.compose S f (fun i => (P i).scheme) R).inst.Nonempty
    rw [PatternScheme.compose_inst]
    exact ⟨x, a, haD, hx⟩

/-! ### Definition 111. Specialization and abstraction -/

/-- Definition 111. A specialization of a constructive scheme: the value of the variable `x` is
fixed to `c`. -/
def ConstructiveScheme.specialize {Q : Type u} {S : LangSignature.{u, v, w} Q} {q : Q}
    (P : ConstructiveScheme S q) (x : P.X) (c : S.C (P.ty x)) : ConstructiveScheme S q :=
  { P with H := {u | u ∈ P.H ∧ u x = c} }

/-- Definition 111. Abstraction: the class `E` of configurations (the instances of a scheme, or a
single configuration as `{c}`) is passed to an explicitly given more general class `G`. -/
def IsAbstraction {Q : Type u} {S : LangSignature.{u, v, w} Q} {q : Q} (E G : Set (S.C q)) :
    Prop :=
  E ⊆ G

/-! ### Definition 113. Relational block, joint relation, and interface -/

section Relational
variable {Var : Type u} (A : Var → Type v)

/-- A scope of a family of blocks lies in the union of the scopes. -/
theorem scope_subset_union {ι : Type w} (scope : ι → Set Var) (j : ι) :
    scope j ⊆ P01.UnionScope scope :=
  fun _ hv => ⟨j, hv⟩

/-- Definition 113. The joint relation `J` (the join of the blocks): the assignments `v` of the
variables `V = ⋃ V_j` with `v|_{V_j} ∈ R_j` for all `j`. -/
def jointRelation {ι : Type w} (scope : ι → Set Var)
    (R : ∀ j, Set (P01.Assignment A (scope j))) : Set (P01.Assignment A (P01.UnionScope scope)) :=
  {v | ∀ j, P01.restrict A (scope_subset_union scope j) v ∈ R j}

/-- Definition 113. The variables `V' = ⋃ I_j` of all retained interfaces
`I_j = (V_j ∩ O) ∪ (V_j ∩ ⋃_{k ≠ j} V_k)` (the retained interface is `P01.Interface`). -/
def interfaceVariables {ι : Type w} (scope : ι → Set Var) (O : Set Var) : Set Var :=
  P01.UnionScope (P01.Interface scope O)

/-- Definition 113. The relation on the interface variables `V'`: the assignments `u` with
`u|_{I_j} ∈ π_{I_j}(R_j)` for all `j`. -/
def interfaceRelation {ι : Type w} (scope : ι → Set Var)
    (R : ∀ j, Set (P01.Assignment A (scope j))) (O : Set Var) :
    Set (P01.Assignment A (interfaceVariables scope O)) :=
  {u | ∀ j, P01.restrict A (scope_subset_union (P01.Interface scope O) j) u ∈
    P01.project A (P01.interface_subset scope O j) (R j)}

/-- The required outputs `O ⊆ V` lie in the interface variables `V'` (Definition 113). -/
theorem output_subset_interfaceVariables {ι : Type w} (scope : ι → Set Var) (O : Set Var)
    (hO : O ⊆ P01.UnionScope scope) : O ⊆ interfaceVariables scope O := by
  intro v hv
  obtain ⟨j, hj⟩ := hO hv
  exact ⟨j, hj, Or.inl hv⟩

/-- If every interface `I_j` contains the retained interface `(V_j ∩ O) ∪ (V_j ∩ ⋃_{k ≠ j} V_k)`,
then the outputs `O ⊆ V` lie in `⋃ I_j` (Theorem 117). -/
theorem output_subset_union_interface {ι : Type w} {scope : ι → Set Var} {O : Set Var}
    (hO : O ⊆ P01.UnionScope scope) {I : ι → Set Var}
    (hI : ∀ j, P01.Interface scope O j ⊆ I j) : O ⊆ P01.UnionScope I := by
  intro v hv
  obtain ⟨j, hj⟩ := hO hv
  exact ⟨j, hI j ⟨hj, Or.inl hv⟩⟩

/-- A relational block: a relation `rel` on the assignments of its set of variables `scope`. -/
structure RelBlock where
  /-- the variables `V_j` of the block. -/
  scope : Set Var
  /-- the relation `R_j ⊆ Val(V_j)`. -/
  rel : Set (P01.Assignment A scope)

/-- Definition 113. An external relational context: a family of relations (blocks) together with
the external outputs `out` that it observes; `out = ∅` is the observation of the nonemptiness of
the join. It meets the block `B` only in the variables `I` if each of its relations shares with `B`
only variables of `I`, and it does not observe the hidden variables of the block if `out` lies in
`I` and the variables of the context. -/
structure ExternalContext where
  /-- the index set of the family. -/
  κ : Type
  /-- the family is finite. -/
  finite : Finite κ
  /-- the relations of the context. -/
  blocks : κ → RelBlock A
  /-- the external outputs that the context observes; `∅` means the nonemptiness of the join. -/
  out : Set Var

/-- The variables of a context. -/
def ExternalContext.scopes {A : Var → Type v} (K : ExternalContext A) : Set Var :=
  ⋃ k, (K.blocks k).scope

/-- The context meets the block `B` only in the variables `I`. -/
def ExternalContext.MeetsOnlyIn {A : Var → Type v} (K : ExternalContext A) (B : RelBlock A)
    (I : Set Var) : Prop :=
  ∀ k, (K.blocks k).scope ∩ B.scope ⊆ I

/-- The context does not observe the hidden variables of a block with interface `I`: the observed
outputs are variables of the interface and of the context. -/
def ExternalContext.ObservesOnly {A : Var → Type v} (K : ExternalContext A) (I : Set Var) : Prop :=
  K.out ⊆ I ∪ K.scopes

/-- The system formed by the block `B` and the relations of the context. -/
def ExternalContext.system {A : Var → Type v} (K : ExternalContext A) (B : RelBlock A) :
    Option K.κ → RelBlock A
  | none => B
  | some k => K.blocks k

/-- Definition 113. What the context observes of the block `B`: the projection of the join of `B`
and the context onto the external outputs `O`; for `O = ∅` this is the nonemptiness of the join. -/
def ExternalContext.observe {A : Var → Type v} (K : ExternalContext A) (B : RelBlock A)
    (O : Set Var) : Set (P01.Assignment A O) :=
  P01.joinOut A (fun j => (K.system B j).scope) (fun j => (K.system B j).rel) O

/-- Definition 113. The test `I = u`: the context that consists of one relation, the one-element
relation `{u}` on the variables `I`. -/
def testContext (I : Set Var) (u : P01.Assignment A I) : ExternalContext A where
  κ := PUnit
  finite := inferInstance
  blocks := fun _ => ⟨I, {u}⟩
  out := ∅

/-- Definition 113. Two blocks are indistinguishable in the external relational contexts of the
class `𝒦` with interface `I`: every context of `𝒦` that meets both blocks only in `I` and observes
only the variables of `I` and of the context observes the same set of outputs `out` from both. -/
def Indistinguishable (𝒦 : Set (ExternalContext A)) (I : Set Var) (B B' : RelBlock A) : Prop :=
  ∀ K ∈ 𝒦, K.ObservesOnly I → K.MeetsOnlyIn B I → K.MeetsOnlyIn B' I →
    K.observe B K.out = K.observe B' K.out

end Relational

/-! ### Grouping of blocks (used by Theorem 115, item 3) -/

section Grouping
variable {Var : Type u} (A : Var → Type v)

/-- The variables of the blocks of a group `G`. -/
def groupScope {ι : Type w} (B : ι → RelBlock A) (G : Set ι) : Set Var :=
  {v | ∃ i ∈ G, v ∈ (B i).scope}

/-- The internal join of a group `G` of blocks. -/
def groupJoin {ι : Type w} (B : ι → RelBlock A) (G : Set ι) :
    Set (P01.Assignment A (groupScope A B G)) :=
  {w | ∀ i (hi : i ∈ G),
    P01.restrict A (show (B i).scope ⊆ groupScope A B G from fun _ hv => ⟨i, hi, hv⟩) w ∈
      (B i).rel}

/-- The variables of the group that must be preserved: the outputs `O` and the variables shared
with the rest of the system. -/
def retainedScope {ι : Type w} (B : ι → RelBlock A) (O : Set Var) (G : Set ι) : Set Var :=
  {v | v ∈ groupScope A B G ∧ (v ∈ O ∨ ∃ j, j ∉ G ∧ v ∈ (B j).scope)}

/-- The projection of the internal join of the group onto a set `J` of variables of the group, as
a block. The set `J` is chosen by the grouping; it must contain the preserved variables (see
`GroupingChain.step`). -/
def groupedBlock {ι : Type w} (B : ι → RelBlock A) (G : Set ι) (J : Set Var)
    (hJ : J ⊆ groupScope A B G) : RelBlock A :=
  ⟨J, P01.project A hJ (groupJoin A B G)⟩

/-- The system obtained by one grouping: the blocks of `G` are replaced by one block, the
projection of their internal join onto the set `J` of variables of the group. -/
def groupSystem {ι : Type w} (B : ι → RelBlock A) (G : Set ι) (J : Set Var)
    (hJ : J ⊆ groupScope A B G) : Option {i // i ∉ G} → RelBlock A
  | none => groupedBlock A B G J hJ
  | some i => B i.1

/-- The relation of a system of blocks on the required outputs `O`. -/
def systemOut {ι : Type w} (B : ι → RelBlock A) (O : Set Var) : Set (P01.Assignment A O) :=
  P01.joinOut A (fun j => (B j).scope) (fun j => (B j).rel) O

/-- A finite sequence of groupings: the second system arises from the first one by a finite
number of groupings. In a grouping of the set `G` of blocks of the current system the block that
replaces them is the projection of their internal join onto a set `J` of variables of the group
that preserves the required outputs `O` and all variables shared with the rest of the system
(`hret`); `J` may contain more variables. -/
inductive GroupingChain (O : Set Var) :
    ∀ {ι ι' : Type w}, (ι → RelBlock A) → (ι' → RelBlock A) → Prop
  /-- the empty sequence. -/
  | refl {ι : Type w} (B : ι → RelBlock A) : GroupingChain O B B
  /-- one more grouping of a set `G` of blocks of the current system. -/
  | step {ι ι' : Type w} {B : ι → RelBlock A} {B' : ι' → RelBlock A} (G : Set ι')
      (J : Set Var) (hJ : J ⊆ groupScope A B' G) (hret : retainedScope A B' O G ⊆ J) :
      GroupingChain O B B' → GroupingChain O B (groupSystem A B' G J hJ)

end Grouping

/-! ### Notation of Theorem 117: the marginal of a factor -/

section Marginal
variable {Var : Type u} (A : Var → Type v) {K : Type z} [CommSemiring K]

/-- Theorem 117. The marginal `ψ̂(i) = ⨁_{w ∈ Val(V), w|_I = i} ψ(w)` of a factor `ψ` on the
variables `V` at the interface `I ⊆ V`. -/
noncomputable def blockMarginal (V I : Set Var) (hI : I ⊆ V) (ψ : P01.Assignment A V → K) :
    P01.Assignment A I → K :=
  fun i => ∑ᶠ (w : P01.Assignment A V) (_ : P01.restrict A hI w = i), ψ w

/-- Corollary 118. The full sum of a system that consists of the factor `ψ` of a block on the
variables `V` and a finite family of remaining factors `ε k` on the variables `W k`: the sum over
all assignments of the variables of the system of the product of all factors. -/
noncomputable def externalFullSum (V : Set Var) {κ : Type} [Fintype κ] (W : κ → Set Var)
    (ψ : P01.Assignment A V → K) (ε : ∀ k, P01.Assignment A (W k) → K) : K :=
  ∑ᶠ v : P01.Assignment A (V ∪ ⋃ k, W k),
    ψ (P01.restrict A Set.subset_union_left v) *
      ∏ k, ε k (P01.restrict A (fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)) v)

end Marginal

end LTIntRelease.LTInt.Ch2
