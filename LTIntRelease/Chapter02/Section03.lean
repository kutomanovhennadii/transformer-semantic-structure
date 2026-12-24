/- Chapter 2, Section 2.3 of the paper: "Algebra of Operations on Patterns".
Definitions 109, 111, 113; Lemma 112, Theorem 114, Theorem 115, Theorem 117, Corollary 118. -/
import LTIntRelease.Chapter02.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch2
universe u v w z

/-! ### Definition 109. Partial composition of patterns -/

/- Definition 109: `jointDomain` (the set `D`), `compositionInstances` (the set `B = f[D]`, equal to
`P01.jointImage` by `compositionInstances_eq_jointImage`), `ConstructiveScheme.compose` (the scheme
of the result with the joint set of variables and the expression `f(e_1, …, e_m)`),
`PatternScheme.compose` (the scheme of the result: constructive when all the arguments are
constructive, structural otherwise) and `composePattern` (the composition, defined when `D ≠ ∅`,
with the instances `B` by `composePattern_inst`) in `Section03/Definitions.lean`. -/

/-! ### Definition 111. Specialization and abstraction -/

/- Definition 111: `ConstructiveScheme.specialize` and `IsAbstraction` in
`Section03/Definitions.lean`. -/

/-! ### Lemma 112. Joint composition of schemes -/

/-- Lemma 112. The set of values of `f(e_1, …, e_m)` is `f[D_joint]`, where `D_joint` is the set of
tuples of argument values obtained by one admissible common substitution (a substitution from the
predicate `H` of the scheme) and belonging to `Dom(f)`; for independent variables (the disjoint
union of the variables of the arguments) and a joint constraint that depends only on the values of
the arguments, `D_joint = D` of Definition 109, for the scheme `ConstructiveScheme.compose` of the
result. -/
theorem joint_composition {Q : Type u} (S : LangSignature.{u, v, w} Q) {q : Q}
    (f : S.ctor.Op q) :
    -- 1. the values of `f(e_1, …, e_m)` are `f[D_joint]`
    (∀ (P : ConstructiveScheme S q) (args : ∀ i, SchemeExpr S P.ty (S.ctor.arg f i)),
      P.e = SchemeExpr.app f args →
        P.inst = {b | ∃ a ∈ jointTuples S.ctor f P.H (fun u i => (args i).eval u),
          S.ctor.run f a = some b}) ∧
    -- 2. independent variables and a constraint on the values: `D_joint = D`
    (∀ (P : ∀ i, ConstructiveScheme S (S.ctor.arg f i))
        (R : Set (∀ i, S.C (S.ctor.arg f i))),
      jointTuples S.ctor f (ConstructiveScheme.compose S f P R).H
        (fun u i => (ConstructiveScheme.composeArg S f P i).eval u) =
      jointDomain S.ctor f (fun i => (P i).inst) R) :=
  ⟨fun P args h => inst_app_eq_image S f P args h, fun P R => jointTuples_independent S f P R⟩

/-! ### Definition 113. Relational block, joint relation, and interface -/

/- Definition 113: `RelBlock`, `jointRelation` (the joint relation `J`), `P01.Interface` (the
retained interface `I_j`), `interfaceVariables` (the variables `V'`), `interfaceRelation`,
`ExternalContext`, `ExternalContext.observe`, `testContext` and `Indistinguishable` in
`Section03/Definitions.lean`. -/

/-! ### Theorem 114. Exact projection of a relational block -/

/-- Theorem 114. The projection to `O` of the joint relation equals the projection to `O` of the
relation of the assignments of the interface variables `V'` whose restriction to each `I_j` lies
in the projection `π_{I_j}(R_j)`. -/
theorem exact_projection {Var : Type u} (A : Var → Type v) {ι : Type w} (scope : ι → Set Var)
    (R : ∀ j, Set (P01.Assignment A (scope j))) (O : Set Var) (hO : O ⊆ P01.UnionScope scope) :
    P01.project A hO (jointRelation A scope R) =
      P01.project A (output_subset_interfaceVariables scope O hO)
        (interfaceRelation A scope R O) := by
  ext y
  have h1 := P01.joinOut_global_iff A scope R hO y
  have h2 := P01.joinOut_global_iff A (P01.Interface scope O)
    (fun j => P01.project A (P01.interface_subset scope O j) (R j))
    (output_subset_interfaceVariables scope O hO) y
  have h3 : y ∈ P01.joinOut A scope R O ↔
      y ∈ P01.joinOut A (P01.Interface scope O)
        (fun j => P01.project A (P01.interface_subset scope O j) (R j)) O := by
    rw [P01.project_join_interfaces A scope R O]
  exact h1.symm.trans (h3.trans h2)

/-! ### Theorem 115. Sufficiency of the interface and repeated encapsulation -/

/-- Theorem 115. Let `R` and `R'` be relational blocks and `I` a set of their variables.
1. Equal projections onto `I` suffice for indistinguishability of the blocks in external
relational contexts with interface `I`. 2. If all tests `I = u` are available, equality of the
projections is necessary. 3. In any finite sequence of groupings, replacing blocks by the
projection of their internal join onto a set of variables that contains the required outputs and
the variables shared with the rest of the system (it may contain more) preserves the resulting
relation. -/
theorem interface_sufficiency {Var : Type u} (A : Var → Type v) :
    -- 1. equal projections suffice
    (∀ (B B' : RelBlock A) (I : Set Var) (hI : I ⊆ B.scope) (hI' : I ⊆ B'.scope),
      P01.project A hI B.rel = P01.project A hI' B'.rel →
        ∀ 𝒦 : Set (ExternalContext A), Indistinguishable A 𝒦 I B B') ∧
    -- 2. if all tests are available, equal projections are necessary
    (∀ (B B' : RelBlock A) (I : Set Var) (hI : I ⊆ B.scope) (hI' : I ⊆ B'.scope)
        (𝒦 : Set (ExternalContext A)), (∀ u, testContext A I u ∈ 𝒦) →
      Indistinguishable A 𝒦 I B B' → P01.project A hI B.rel = P01.project A hI' B'.rel) ∧
    -- 3. a finite sequence of groupings preserves the resulting relation
    (∀ (O : Set Var) {ι ι' : Type w} (B : ι → RelBlock A) (B' : ι' → RelBlock A),
      GroupingChain A O B B' → systemOut A B O = systemOut A B' O) :=
  ⟨fun B B' I hI hI' h 𝒦 => indistinguishable_of_proj_eq A B B' I hI hI' h 𝒦,
    fun B B' I hI hI' 𝒦 hT h => proj_eq_of_tests A B B' I hI hI' 𝒦 hT h,
    fun O _ _ _ _ h => systemOut_chain A O h⟩

/-! ### Theorem 117. Variable elimination over a commutative semiring -/

/-- Theorem 117. For a commutative semiring `K`, blocks with finite variable sets `V_j`, finite
carriers, outputs `O ⊆ V` and interfaces `I_j ⊆ V_j` that contain `(V_j ∩ O) ∪ (V_j ∩ ⋃_{k ≠ j}
V_k)`, the sum over `v ∈ Val(V)` with `v|_O = o` of the product of the factors equals the sum over
`u ∈ Val(V')` with `u|_O = o` of the product of the marginals. -/
theorem variable_elimination {Var : Type u} {A : Var → Type v} [∀ x, Fintype (A x)]
    {K : Type z} [CommSemiring K] {ι : Type w} [Fintype ι] (scope : ι → Set Var)
    (hfin : ∀ j, (scope j).Finite) (O : Set Var) (hO : O ⊆ P01.UnionScope scope)
    (I : ι → Set Var) (hI : ∀ j, P01.Interface scope O j ⊆ I j) (hIV : ∀ j, I j ⊆ scope j)
    (ψ : ∀ j, P01.Assignment A (scope j) → K) (o : P01.Assignment A O) :
    (∑ᶠ (v : P01.Assignment A (P01.UnionScope scope)) (_ : P01.restrict A hO v = o),
        ∏ j, ψ j (P01.restrict A (scope_subset_union scope j) v)) =
      ∑ᶠ (u : P01.Assignment A (P01.UnionScope I))
        (_ : P01.restrict A (output_subset_union_interface hO hI) u = o),
        ∏ j, blockMarginal A (scope j) (I j) (hIV j) (ψ j)
          (P01.restrict A (scope_subset_union I j) u) :=
  variable_elimination_core A scope hfin O hO I hI hIV ψ o

/-! ### Corollary 118. Sufficiency and necessity of the block marginal -/

/-- Corollary 118. Under the conditions of Theorem 117 the factor `ψ_{j0}` is replaced by `ψ'_{j0}`
on the same variables with the same interface. 1. If the marginals are equal, both sides of
the equality of Theorem 117 do not change, for any remaining factors. 2. If the full sums
coincide for all systems of remaining factors on finite sets of variables that meet the block only
in `I_{j0}`, the marginals are equal. -/
theorem block_marginal {Var : Type u} {A : Var → Type v} [∀ x, Fintype (A x)]
    {K : Type z} [CommSemiring K] {ι : Type w} [Fintype ι] (scope : ι → Set Var)
    (hfin : ∀ j, (scope j).Finite) (O : Set Var) (hO : O ⊆ P01.UnionScope scope)
    (I : ι → Set Var) (hI : ∀ j, P01.Interface scope O j ⊆ I j) (hIV : ∀ j, I j ⊆ scope j)
    (ψ ψ' : ∀ j, P01.Assignment A (scope j) → K) (j0 : ι)
    (hrest : ∀ j, j ≠ j0 → ψ' j = ψ j) :
    -- 1. equal marginals leave both sides unchanged
    (blockMarginal A (scope j0) (I j0) (hIV j0) (ψ' j0) =
        blockMarginal A (scope j0) (I j0) (hIV j0) (ψ j0) →
      ∀ o : P01.Assignment A O,
        eliminationLeft A scope O hO ψ' o = eliminationLeft A scope O hO ψ o ∧
        eliminationRight A scope I hIV O (output_subset_union_interface hO hI) ψ' o =
          eliminationRight A scope I hIV O (output_subset_union_interface hO hI) ψ o) ∧
    -- 2. equal full sums for all such systems of remaining factors give equal marginals
    ((∀ (κ : Type) [Fintype κ] (W : κ → Set Var) (ε : ∀ k, P01.Assignment A (W k) → K),
        (∀ k, (W k).Finite) → (∀ k, W k ∩ scope j0 ⊆ I j0) →
          externalFullSum A (scope j0) W (ψ j0) ε = externalFullSum A (scope j0) W (ψ' j0) ε) →
      blockMarginal A (scope j0) (I j0) (hIV j0) (ψ' j0) =
        blockMarginal A (scope j0) (I j0) (hIV j0) (ψ j0)) := by
  classical
  refine ⟨fun hm o => ?_, fun hall => ?_⟩
  · have hR : eliminationRight A scope I hIV O (output_subset_union_interface hO hI) ψ' o =
        eliminationRight A scope I hIV O (output_subset_union_interface hO hI) ψ o := by
      unfold eliminationRight
      refine finsum_congr (fun u => finsum_congr (fun _ => ?_))
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j = j0
      · subst hj
        rw [hm]
      · rw [hrest j hj]
    exact ⟨(variable_elimination_core A scope hfin O hO I hI hIV ψ' o).trans
        (hR.trans (variable_elimination_core A scope hfin O hO I hI hIV ψ o).symm), hR⟩
  · funext i
    have h := hall PUnit (fun _ => I j0) (fun _ w => if w = i then 1 else 0)
      (fun _ => (hfin j0).subset (hIV j0)) (fun _ => Set.inter_subset_left)
    rw [externalFullSum_test A (hIV j0) (ψ j0) i,
      externalFullSum_test A (hIV j0) (ψ' j0) i] at h
    exact h.symm

end LTIntRelease.LTInt.Ch2
