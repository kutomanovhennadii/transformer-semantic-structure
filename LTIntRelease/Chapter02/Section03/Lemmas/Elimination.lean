/- Helper lemmas of Section 2.3 of the paper: variable elimination (Theorem 117) and the
sufficiency and necessity of the block marginal (Corollary 118).

Assignments to sets of variables are `P01.Assignment`. The elimination equality is derived from
`P01R.variable_elimination` (global assignments on the finite type of the variables of the system)
by passing to the type `↥V` of the variables of the system. -/
import LTIntRelease.Chapter02.Section03.Definitions
import LTIntRelease.Chapter02.Revised.Semiring

namespace LTIntRelease.LTInt.Ch2
universe u v w z

section Elimination
variable {Var : Type u} (A : Var → Type v) [∀ x, Fintype (A x)] {K : Type z} [CommSemiring K]

open Classical in
/-- The set of the variables of `S` as a finset of the type of the variables of `V`. -/
noncomputable def subFinset (V S : Set Var) [Fintype V] : Finset V :=
  Finset.univ.filter (fun x : V => x.1 ∈ S)

theorem mem_subFinset {V S : Set Var} [Fintype V] {x : V} : x ∈ subFinset V S ↔ x.1 ∈ S := by
  classical
  simp [subFinset]

open Classical in
/-- The summation over the private variables `S \ I` of a block is the marginal. -/
theorem sumOut_block {V S I : Set Var} [Fintype V] [Fintype S] (hSV : S ⊆ V) (hIS : I ⊆ S)
    (ψ : P01.Assignment A S → K) (u : ∀ x : V, A x.1) :
    P01R.sumOut (X := fun x : V => A x.1) (subFinset V S \ subFinset V I)
      (fun v => ψ (P01.restrict A hSV v)) u =
    ∑ᶠ (w : ∀ x : S, A x.1) (_ : P01.restrict A hIS w = P01.restrict A (hIS.trans hSV) u),
      ψ w := by
  have hR : (∑ᶠ (w : ∀ x : S, A x.1)
      (_ : P01.restrict A hIS w = P01.restrict A (hIS.trans hSV) u), ψ w) =
      ∑ w ∈ Finset.univ.filter (fun w : ∀ x : S, A x.1 =>
        P01.restrict A hIS w = P01.restrict A (hIS.trans hSV) u), ψ w := by
    simp_rw [finsum_eq_if]
    rw [finsum_eq_sum_of_fintype, Finset.sum_filter]
  rw [hR]
  unfold P01R.sumOut
  refine Finset.sum_nbij' (fun w => P01.restrict A hSV w)
    (fun w' x => if h : x.1 ∈ S then w' ⟨x.1, h⟩ else u x) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [P01R.mem_fiber] at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    funext x
    exact hw ⟨x.1, hSV (hIS x.2)⟩ (by
      simp only [Finset.mem_sdiff, mem_subFinset, not_and, not_not]
      exact fun _ => x.2)
  · intro w' hw'
    rw [Finset.mem_filter] at hw'
    rw [P01R.mem_fiber]
    intro x hx
    simp only [Finset.mem_sdiff, mem_subFinset, not_and, not_not] at hx
    by_cases h : x.1 ∈ S
    · exact (dif_pos h).trans (congrFun hw'.2 ⟨x.1, hx h⟩)
    · exact dif_neg h
  · intro w hw
    rw [P01R.mem_fiber] at hw
    funext x
    by_cases h : x.1 ∈ S
    · exact (dif_pos h).trans rfl
    · exact (dif_neg h).trans (hw x (by simp [mem_subFinset, h])).symm
  · intro w' _
    funext x
    exact (dif_pos x.2).trans rfl
  · intro w _
    rfl

open Classical in
/-- A sum over the elements that satisfy a condition, as a sum over a filtered finset. -/
theorem finsum_cond_eq {α : Type*} [Fintype α] (p : α → Prop) (f : α → K) :
    ∑ᶠ (a : α) (_ : p a), f a = ∑ a ∈ Finset.univ.filter p, f a := by
  simp_rw [finsum_eq_if]
  rw [finsum_eq_sum_of_fintype, Finset.sum_filter]

/-- Theorem 117. The left side of the elimination equality, for the output assignment `o`:
`⨁_{v ∈ Val(V), v|_O = o} ⨂_j ψ_j(v|_{V_j})`. -/
noncomputable def eliminationLeft {ι : Type w} [Fintype ι] (scope : ι → Set Var) (O : Set Var)
    (hO : O ⊆ P01.UnionScope scope) (ψ : ∀ j, P01.Assignment A (scope j) → K)
    (o : P01.Assignment A O) : K :=
  ∑ᶠ (v : P01.Assignment A (P01.UnionScope scope)) (_ : P01.restrict A hO v = o),
    ∏ j, ψ j (P01.restrict A (scope_subset_union scope j) v)

/-- Theorem 117. The right side of the elimination equality, for the output assignment `o`:
`⨁_{u ∈ Val(V'), u|_O = o} ⨂_j ψ̂_j(u|_{I_j})`. -/
noncomputable def eliminationRight {ι : Type w} [Fintype ι] (scope I : ι → Set Var)
    (hIV : ∀ j, I j ⊆ scope j) (O : Set Var) (hO' : O ⊆ P01.UnionScope I)
    (ψ : ∀ j, P01.Assignment A (scope j) → K) (o : P01.Assignment A O) : K :=
  ∑ᶠ (u : P01.Assignment A (P01.UnionScope I)) (_ : P01.restrict A hO' u = o),
    ∏ j, blockMarginal A (scope j) (I j) (hIV j) (ψ j)
      (P01.restrict A (scope_subset_union I j) u)

open Classical in
/-- Theorem 117, the elimination equality in the representation of the paper. -/
theorem variable_elimination_core {ι : Type w} [Fintype ι] (scope : ι → Set Var)
    (hfin : ∀ j, (scope j).Finite) (O : Set Var) (hO : O ⊆ P01.UnionScope scope)
    (I : ι → Set Var) (hI : ∀ j, P01.Interface scope O j ⊆ I j) (hIV : ∀ j, I j ⊆ scope j)
    (ψ : ∀ j, P01.Assignment A (scope j) → K) (o : P01.Assignment A O) :
    eliminationLeft A scope O hO ψ o =
      eliminationRight A scope I hIV O (output_subset_union_interface hO hI) ψ o := by
  unfold eliminationLeft eliminationRight
  have hVfin : (P01.UnionScope scope).Finite := by
    have : P01.UnionScope scope = ⋃ j, scope j := by
      ext x
      simp [P01.UnionScope]
    rw [this]
    exact Set.finite_iUnion hfin
  haveI : Fintype (P01.UnionScope scope) := hVfin.fintype
  have hVpV : P01.UnionScope I ⊆ P01.UnionScope scope := fun x ⟨j, hj⟩ => ⟨j, hIV j hj⟩
  haveI : Fintype (P01.UnionScope I) := (hVfin.subset hVpV).fintype
  haveI : ∀ j, Fintype (scope j) := fun j => (hfin j).fintype
  haveI : Fintype (P01.Assignment A (P01.UnionScope scope)) :=
    inferInstanceAs (Fintype (∀ x : P01.UnionScope scope, A x.1))
  haveI : Fintype (P01.Assignment A (P01.UnionScope I)) :=
    inferInstanceAs (Fintype (∀ x : P01.UnionScope I, A x.1))
  have hO' := output_subset_union_interface hO hI
  by_cases hne : Nonempty (∀ x : P01.UnionScope scope, A x.1)
  · obtain ⟨g0⟩ := hne
    -- the data in the global representation of `P01R`
    let Vj : ι → Finset (P01.UnionScope scope) := fun j => subFinset _ (scope j)
    let Ij : ι → Finset (P01.UnionScope scope) := fun j => subFinset _ (I j)
    let O' : Finset (P01.UnionScope scope) := subFinset _ O
    let ψ' : ι → (∀ x : P01.UnionScope scope, A x.1) → K :=
      fun j v => ψ j (P01.restrict A (scope_subset_union scope j) v)
    let og : ∀ x : P01.UnionScope scope, A x.1 :=
      fun x => if hx : x.1 ∈ O then o ⟨x.1, hx⟩ else g0 x
    have key := P01R.variable_elimination (X := fun x : P01.UnionScope scope => A x.1)
      Vj Ij O'
      (fun x => by
        obtain ⟨j, hj⟩ := x.2
        exact ⟨j, mem_subFinset.mpr hj⟩)
      (fun j x hx => mem_subFinset.mpr (hIV j (mem_subFinset.mp hx)))
      (fun j x hx => by
        rw [Finset.mem_inter] at hx
        exact mem_subFinset.mpr (hI j ⟨mem_subFinset.mp hx.1,
          Or.inl (mem_subFinset.mp hx.2)⟩))
      (fun j k hjk x hx => by
        rw [Finset.mem_inter] at hx
        exact mem_subFinset.mpr (hI j ⟨mem_subFinset.mp hx.1,
          Or.inr ⟨k, Ne.symm hjk, mem_subFinset.mp hx.2⟩⟩))
      ψ'
      (fun j v w hvw => by
        show ψ j (P01.restrict A (scope_subset_union scope j) v) =
          ψ j (P01.restrict A (scope_subset_union scope j) w)
        congr 1
        funext x
        exact hvw ⟨x.1, scope_subset_union scope j x.2⟩ (mem_subFinset.mpr x.2))
      og
    have hog : ∀ (x : P01.UnionScope scope) (hx : x.1 ∈ O), og x = o ⟨x.1, hx⟩ :=
      fun x hx => dif_pos hx
    have hiff : ∀ v : ∀ x : P01.UnionScope scope, A x.1,
        P01.restrict A hO v = o ↔ ∀ x ∈ O', v x = og x := by
      intro v
      constructor
      · intro h x hx
        have hxO : x.1 ∈ O := mem_subFinset.mp hx
        exact (congrFun h ⟨x.1, hxO⟩).trans (hog x hxO).symm
      · intro h
        funext x
        exact (h ⟨x.1, hO x.2⟩ (mem_subFinset.mpr x.2)).trans (hog _ x.2)
    have hL : (∑ᶠ (v : P01.Assignment A (P01.UnionScope scope)) (_ : P01.restrict A hO v = o),
        ∏ j, ψ j (P01.restrict A (scope_subset_union scope j) v)) =
        P01R.totalSum O' ψ' og := by
      unfold P01R.totalSum
      rw [finsum_cond_eq]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff v
    -- the extension of an assignment of `V'` to an assignment of `V`
    let ext : (∀ x : P01.UnionScope I, A x.1) → ∀ x : P01.UnionScope scope, A x.1 :=
      fun u' x => if h : x.1 ∈ P01.UnionScope I then u' ⟨x.1, h⟩ else og x
    have hext_in : ∀ u' (x : P01.UnionScope scope) (h : x.1 ∈ P01.UnionScope I),
        ext u' x = u' ⟨x.1, h⟩ := fun u' x h => dif_pos h
    have hext_out : ∀ u' (x : P01.UnionScope scope), x.1 ∉ P01.UnionScope I →
        ext u' x = og x := fun u' x h => dif_neg h
    have hbi : ∀ x : P01.UnionScope scope, x ∈ Finset.univ.biUnion Ij ↔
        x.1 ∈ P01.UnionScope I := by
      intro x
      constructor
      · intro h
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
        exact ⟨j, mem_subFinset.mp hj⟩
      · rintro ⟨j, hj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, mem_subFinset.mpr hj⟩
    have hR : (∑ᶠ (u : P01.Assignment A (P01.UnionScope I))
        (_ : P01.restrict A hO' u = o),
        ∏ j, blockMarginal A (scope j) (I j) (hIV j) (ψ j)
          (P01.restrict A (scope_subset_union I j) u)) =
        P01R.reducedSum Vj Ij O' ψ' og := by
      unfold P01R.reducedSum
      rw [finsum_cond_eq]
      refine Finset.sum_nbij' ext (fun u => P01.restrict A hVpV u) ?_ ?_ ?_ ?_ ?_
      · intro u' hu'
        rw [Finset.mem_filter] at hu' ⊢
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        by_cases hxV' : x.1 ∈ P01.UnionScope I
        · have hxO : x.1 ∈ O := by
            refine Classical.byContradiction (fun hnO => hx ?_)
            exact Finset.mem_sdiff.mpr ⟨(hbi x).mpr hxV', fun h => hnO (mem_subFinset.mp h)⟩
          rw [hext_in u' x hxV']
          exact (congrFun hu'.2 ⟨x.1, hxO⟩).trans (hog x hxO).symm
        · exact hext_out u' x hxV'
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        funext x
        have hxO : x.1 ∈ O := x.2
        have := hu.2 ⟨x.1, hVpV (hO' hxO)⟩ (fun h => (Finset.mem_sdiff.mp h).2 (mem_subFinset.mpr hxO))
        exact this.trans (hog _ hxO)
      · intro u' _
        funext x
        exact hext_in u' ⟨x.1, hVpV x.2⟩ x.2
      · intro u hu
        rw [Finset.mem_filter] at hu
        funext x
        by_cases hxV' : x.1 ∈ P01.UnionScope I
        · exact hext_in _ x hxV'
        · exact (hext_out _ x hxV').trans (hu.2 x (fun h =>
            hxV' ((hbi x).mp (Finset.mem_sdiff.mp h).1))).symm
      · intro u' _
        refine Finset.prod_congr rfl (fun j _ => ?_)
        show _ = P01R.sumOut (subFinset _ (scope j) \ subFinset _ (I j))
          (fun v => ψ j (P01.restrict A (scope_subset_union scope j) v)) (ext u')
        rw [sumOut_block A (scope_subset_union scope j) (hIV j) (ψ j) (ext u')]
        unfold blockMarginal
        refine finsum_congr (fun w => ?_)
        have hres : P01.restrict A (scope_subset_union I j) u' =
            P01.restrict A ((hIV j).trans (scope_subset_union scope j)) (ext u') := by
          funext x
          exact (hext_in u' ⟨x.1, scope_subset_union scope j (hIV j x.2)⟩
            (scope_subset_union I j x.2)).symm
        rw [hres]
    rw [hL, hR]
    exact key
  · -- the set of assignments of the system is empty: both sides vanish
    have hemp : IsEmpty (∀ x : P01.UnionScope scope, A x.1) := not_nonempty_iff.mp hne
    obtain ⟨x0, hx0⟩ := isEmpty_pi.mp hemp
    haveI : IsEmpty (P01.Assignment A (P01.UnionScope scope)) := hemp
    rw [finsum_of_isEmpty]
    obtain ⟨j, hj⟩ := x0.2
    haveI : IsEmpty (P01.Assignment A (scope j)) := isEmpty_pi.mpr ⟨⟨x0.1, hj⟩, hx0⟩
    have h0 : ∀ i, blockMarginal A (scope j) (I j) (hIV j) (ψ j) i = 0 := by
      intro i
      unfold blockMarginal
      exact finsum_of_isEmpty _
    have : ∀ u : P01.Assignment A (P01.UnionScope I),
        ∏ j', blockMarginal A (scope j') (I j') (hIV j') (ψ j')
          (P01.restrict A (scope_subset_union I j') u) = 0 :=
      fun u => Finset.prod_eq_zero (Finset.mem_univ j) (h0 _)
    simp only [this, finsum_zero]

end Elimination

end LTIntRelease.LTInt.Ch2
