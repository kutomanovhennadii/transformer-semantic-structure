/- Language and semantic patterns.
In the paper: Sections 2.3, 2.10.
Related paper statements: Theorem 117, Corollary 118, Remark 119, Definition 168. -/
import Mathlib

/-!
# Chapter 2 of the paper: variable elimination over a commutative semiring

Formalization of the statements of the paper listed in the header.

Assignments are represented globally: the variables form a finite type `α` equal to the union of
the sets `V_j` (condition `hcover`), and an assignment to a set of variables is a function `∀ x, X x`, of which
only the values on that set are used. The sum over assignments to a set `s` with the
remaining variables fixed is `sumOut s`. In this representation the marginal of a block on the interface
`ψ̂_j(u|_{I_j}) = Σ_{w|_{I_j} = u|_{I_j}} ψ_j(w)` is `sumOut (V_j \ I_j) ψ_j u`, and the sum over `u ∈ Val(V')`
with `u|_O = o` is the sum over global `u` that coincide with `o` outside `V' \ O`.
-/

namespace LTIntRelease.LTInt.P01R
noncomputable section
open Finset

section Elim
variable {α : Type*} [Fintype α] [DecidableEq α] {X : α → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

/- Paper: Definition 168 "Factor system and block mass" (Section 2.10). -/
/-- A function of global assignments depends only on the variables `A`. -/
def DependsOn {β : Type*} (g : (∀ x, X x) → β) (A : Finset α) : Prop :=
  ∀ v w : (∀ x, X x), (∀ x ∈ A, v x = w x) → g v = g w

omit [Fintype α] [DecidableEq α] [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] in
theorem DependsOn.mono {β : Type*} {g : (∀ x, X x) → β} {A B : Finset α}
    (h : DependsOn g A) (hAB : A ⊆ B) : DependsOn g B :=
  fun v w hvw => h v w (fun x hx => hvw x (hAB hx))

omit [Fintype α] [DecidableEq α] [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] in
theorem dependsOn_prod {ι K : Type*} [CommMonoid K] (T : Finset ι) {f : ι → (∀ x, X x) → K}
    {A : Finset α} (h : ∀ j ∈ T, DependsOn (f j) A) : DependsOn (fun v => ∏ j ∈ T, f j v) A :=
  fun v w hvw => Finset.prod_congr rfl (fun j hj => h j hj v w hvw)

/-- Assignments that coincide with `v` outside the set `s`. -/
def fiber (s : Finset α) (v : ∀ x, X x) : Finset (∀ x, X x) :=
  univ.filter (fun w => ∀ x, x ∉ s → w x = v x)

theorem mem_fiber {s : Finset α} {v w : ∀ x, X x} : w ∈ fiber s v ↔ ∀ x, x ∉ s → w x = v x := by
  simp [fiber]

theorem fiber_congr {s : Finset α} {v v' : ∀ x, X x} (h : ∀ x, x ∉ s → v x = v' x) :
    fiber s v = fiber s v' := by
  ext w
  simp only [mem_fiber]
  constructor
  · intro hw x hx; rw [hw x hx, h x hx]
  · intro hw x hx; rw [hw x hx, h x hx]

theorem fiber_empty (v : ∀ x, X x) : fiber (∅ : Finset α) v = {v} := by
  ext w
  simp only [mem_fiber, Finset.not_mem_empty, not_false_eq_true, true_implies, mem_singleton]
  exact ⟨fun h => funext h, fun h x => by rw [h]⟩

variable {K : Type*} [CommSemiring K]

/- Paper: Definition 168 "Factor system and block mass" (Section 2.10). -/
/-- Sum over the assignments of the variables `s` with the remaining ones fixed. -/
def sumOut (s : Finset α) (g : (∀ x, X x) → K) (v : ∀ x, X x) : K :=
  ∑ w ∈ fiber s v, g w

theorem sumOut_empty (g : (∀ x, X x) → K) (v : ∀ x, X x) : sumOut ∅ g v = g v := by
  simp [sumOut, fiber_empty]

/-- The result of summation over `s` does not depend on the variables `s`. -/
theorem sumOut_dependsOn (s : Finset α) (g : (∀ x, X x) → K) : DependsOn (sumOut s g) sᶜ := by
  intro v w h
  unfold sumOut
  rw [fiber_congr (s := s) (fun x hx => h x (mem_compl.mpr hx))]

/-- If `g` depends only on `A`, then the result of summation over `s` depends only on `A \ s`. -/
theorem sumOut_dependsOn_of {s A : Finset α} {g : (∀ x, X x) → K} (hg : DependsOn g A) :
    DependsOn (sumOut s g) (A \ s) := by
  intro v w h
  unfold sumOut
  refine Finset.sum_nbij' (fun u x => if x ∈ s then u x else w x)
    (fun u x => if x ∈ s then u x else v x) ?_ ?_ ?_ ?_ ?_
  · intro u _
    rw [mem_fiber]
    intro x hx
    simp [hx]
  · intro u _
    rw [mem_fiber]
    intro x hx
    simp [hx]
  · intro u hu
    rw [mem_fiber] at hu
    funext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, hu x hx]
  · intro u hu
    rw [mem_fiber] at hu
    funext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, hu x hx]
  · intro u hu
    rw [mem_fiber] at hu
    apply hg
    intro x hxA
    by_cases hx : x ∈ s
    · simp [hx]
    · simp only [hx, if_false]
      rw [hu x hx]
      exact h x (mem_sdiff.mpr ⟨hxA, hx⟩)

/-- Pulling out a factor that does not depend on the summation variables. -/
theorem sumOut_mul_left {s : Finset α} {g h : (∀ x, X x) → K} (hg : DependsOn g sᶜ)
    (v : ∀ x, X x) : sumOut s (fun w => g w * h w) v = g v * sumOut s h v := by
  unfold sumOut
  rw [mul_sum]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  show g w * h w = g v * h w
  rw [hg w v (fun x hx => (mem_fiber.mp hw) x (mem_compl.mp hx))]

/-- Summation over a union of disjoint sets is iterated summation. -/
theorem sumOut_union {s t : Finset α} (hst : Disjoint s t) (g : (∀ x, X x) → K)
    (v : ∀ x, X x) : sumOut (s ∪ t) g v = sumOut s (sumOut t g) v := by
  unfold sumOut
  rw [sum_sigma']
  refine Finset.sum_nbij' (fun w => ⟨fun x => if x ∈ s then w x else v x, w⟩) (fun p => p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_fiber] at hw
    rw [mem_sigma, mem_fiber, mem_fiber]
    refine ⟨fun x hx => by simp [hx], fun x hx => ?_⟩
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp only [hxs, if_false]
      exact hw x (by simp [hxs, hx])
  · intro p hp
    rw [mem_sigma, mem_fiber, mem_fiber] at hp
    rw [mem_fiber]
    intro x hx
    simp only [mem_union, not_or] at hx
    show p.2 x = v x
    rw [hp.2 x hx.2, hp.1 x hx.1]
  · intro w _
    rfl
  · intro p hp
    rw [mem_sigma, mem_fiber, mem_fiber] at hp
    obtain ⟨p1, p2⟩ := p
    simp only at hp ⊢
    have e : (fun x => if x ∈ s then p2 x else v x) = p1 := by
      funext x
      by_cases hxs : x ∈ s
      · simp only [hxs, if_true]
        exact hp.2 x (Finset.disjoint_left.mp hst hxs)
      · simp only [hxs, if_false]
        exact (hp.1 x hxs).symm
    rw [e]
  · intro w _
    rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left-hand side of the elimination equality: the sum of the product of factors over the assignments with `v|_O = o`. -/
def totalSum (O : Finset α) (ψ : ι → (∀ x, X x) → K) (o : ∀ x, X x) : K :=
  ∑ v ∈ univ.filter (fun v => ∀ x ∈ O, v x = o x), ∏ j, ψ j v

/- Paper: Theorem 117 "Variable elimination over a commutative semiring" (Section 2.3);
   Definition 168 "Factor system and block mass" (Section 2.10). -/
/-- Marginal of a block on the variables `V` at the interface `I`. -/
def marginal (V I : Finset α) (ψ : (∀ x, X x) → K) : (∀ x, X x) → K := sumOut (V \ I) ψ

/- Paper: Theorem 117 "Variable elimination over a commutative semiring" (Section 2.3). -/
/-- Right-hand side of the elimination equality: the sum of the product of marginals over the assignments `u ∈ Val(V')`
with `u|_O = o`, where `V' = ⋃ I_j`. -/
def reducedSum (V I : ι → Finset α) (O : Finset α) (ψ : ι → (∀ x, X x) → K)
    (o : ∀ x, X x) : K :=
  ∑ u ∈ univ.filter (fun u => ∀ x, x ∉ (univ.biUnion I) \ O → u x = o x),
    ∏ j, marginal (V j) (I j) (ψ j) u

omit [Fintype ι] in
/- Paper: Theorem 117 "Variable elimination over a commutative semiring" (Section 2.3). -/
/-- Key lemma: summation over pairwise disjoint private parts of the blocks enters
the corresponding factors. -/
theorem sumOut_biUnion_prod (P V : ι → Finset α) (ψ : ι → (∀ x, X x) → K)
    (hψ : ∀ j, DependsOn (ψ j) (V j)) (hPV : ∀ j, P j ⊆ V j)
    (hdisj : ∀ j k, j ≠ k → Disjoint (P j) (V k)) (T : Finset ι) :
    sumOut (T.biUnion P) (fun v => ∏ j ∈ T, ψ j v) = fun v => ∏ j ∈ T, sumOut (P j) (ψ j) v := by
  induction T using Finset.induction_on with
  | empty =>
    funext v
    simp [sumOut_empty]
  | @insert a T ha ih =>
    funext v
    rw [biUnion_insert]
    have hdisjB : Disjoint (P a) (T.biUnion P) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      exact Finset.disjoint_of_subset_right (hPV k) (hdisj a k hak)
    rw [sumOut_union hdisjB]
    -- inner summation: `ψ a` does not depend on the variables `⋃_{k∈T} P k`
    have hin : sumOut (T.biUnion P) (fun w => ∏ j ∈ insert a T, ψ j w) =
        fun u => ψ a u * ∏ j ∈ T, sumOut (P j) (ψ j) u := by
      funext u
      simp only [prod_insert ha]
      have hdep : DependsOn (ψ a) (T.biUnion P)ᶜ := by
        refine (hψ a).mono ?_
        intro x hx
        rw [mem_compl, mem_biUnion]
        rintro ⟨k, hk, hxk⟩
        have hak : a ≠ k := fun h => ha (h ▸ hk)
        exact Finset.disjoint_left.mp (hdisj k a (Ne.symm hak)) hxk hx
      rw [sumOut_mul_left hdep, ih]
    rw [hin]
    -- outer summation: the product over `T` does not depend on the variables `P a`
    have hdepF : DependsOn (fun u => ∏ j ∈ T, sumOut (P j) (ψ j) u) (P a)ᶜ := by
      refine dependsOn_prod T (fun k hk => ?_)
      refine (sumOut_dependsOn_of (s := P k) (hψ k)).mono ?_
      intro x hx
      rw [mem_compl]
      intro hxa
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      exact Finset.disjoint_left.mp (hdisj a k hak) hxa (mem_sdiff.mp hx).1
    have hcomm : sumOut (P a) (fun u => ψ a u * ∏ j ∈ T, sumOut (P j) (ψ j) u) v =
        sumOut (P a) (fun u => (∏ j ∈ T, sumOut (P j) (ψ j) u) * ψ a u) v := by
      unfold sumOut
      exact Finset.sum_congr rfl (fun w _ => mul_comm _ _)
    rw [hcomm, sumOut_mul_left hdepF, prod_insert ha, mul_comm]

/- Paper: Theorem 117 "Variable elimination over a commutative semiring" (Section 2.3);
   Definition 168 "Factor system and block mass" (Section 2.10). -/
/-- Left-hand side of the elimination equality for a system whose variables `⋃ V_j` need not exhaust `α`:
summation over the variables of the system outside `O`, the remaining variables fixed. -/
def blockSum (V : ι → Finset α) (O : Finset α) (ψ : ι → (∀ x, X x) → K) (o : ∀ x, X x) : K :=
  sumOut ((univ.biUnion V) \ O) (fun v => ∏ j, ψ j v) o

/- Paper: Theorem 117 "Variable elimination over a commutative semiring" (Section 2.3). -/
/-- The elimination equality in general form: the variables outside the system are fixed. -/
theorem variable_elimination_gen (V I : ι → Finset α) (O : Finset α)
    (hIV : ∀ j, I j ⊆ V j)
    (hIO : ∀ j, V j ∩ O ⊆ I j)
    (hIshare : ∀ j k, j ≠ k → V j ∩ V k ⊆ I j)
    (ψ : ι → (∀ x, X x) → K) (hψ : ∀ j, DependsOn (ψ j) (V j)) (o : ∀ x, X x) :
    blockSum V O ψ o = reducedSum V I O ψ o := by
  set P : ι → Finset α := fun j => V j \ I j with hP
  set V' : Finset α := univ.biUnion I with hV'
  have hPV : ∀ j, P j ⊆ V j := fun j => sdiff_subset
  have hdisj : ∀ j k, j ≠ k → Disjoint (P j) (V k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxP hxV
    have hx := mem_sdiff.mp hxP
    exact hx.2 (hIshare j k hjk (mem_inter.mpr ⟨hx.1, hxV⟩))
  have hPV' : ∀ j, Disjoint (P j) V' := by
    intro j
    rw [Finset.disjoint_left]
    intro x hxP hxV'
    obtain ⟨k, -, hxk⟩ := mem_biUnion.mp hxV'
    by_cases hjk : j = k
    · subst hjk; exact (mem_sdiff.mp hxP).2 hxk
    · exact Finset.disjoint_left.mp (hdisj j k hjk) hxP (hIV k hxk)
  have hsplit : (univ.biUnion V) \ O = (V' \ O) ∪ univ.biUnion P := by
    ext x
    simp only [mem_union, mem_sdiff, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hxO⟩
      by_cases hxI : x ∈ I j
      · exact Or.inl ⟨mem_biUnion.mpr ⟨j, mem_univ _, hxI⟩, hxO⟩
      · exact Or.inr ⟨j, mem_sdiff.mpr ⟨hj, hxI⟩⟩
    · rintro (⟨hxV', hxO⟩ | ⟨j, hxP⟩)
      · obtain ⟨k, -, hxk⟩ := mem_biUnion.mp hxV'
        exact ⟨⟨k, hIV k hxk⟩, hxO⟩
      · have hx := mem_sdiff.mp hxP
        refine ⟨⟨j, hx.1⟩, fun hxO' => ?_⟩
        exact hx.2 (hIO j (mem_inter.mpr ⟨hx.1, hxO'⟩))
  have hdisjS : Disjoint (V' \ O) (univ.biUnion P) := by
    rw [Finset.disjoint_biUnion_right]
    intro j _
    exact Finset.disjoint_of_subset_left sdiff_subset (hPV' j).symm
  unfold blockSum
  rw [hsplit, sumOut_union hdisjS, sumOut_biUnion_prod P V ψ hψ hPV hdisj univ]
  rfl

/- Paper: Theorem 117 "Variable elimination over a commutative semiring" (Section 2.3). -/
/-- Variable elimination over a commutative semiring
(the variables of the system exhaust `α`, as in the paper: `V = ⋃ V_j`). -/
theorem variable_elimination (V I : ι → Finset α) (O : Finset α)
    (hcover : ∀ x, ∃ j, x ∈ V j)
    (hIV : ∀ j, I j ⊆ V j)
    (hIO : ∀ j, V j ∩ O ⊆ I j)
    (hIshare : ∀ j k, j ≠ k → V j ∩ V k ⊆ I j)
    (ψ : ι → (∀ x, X x) → K) (hψ : ∀ j, DependsOn (ψ j) (V j)) (o : ∀ x, X x) :
    totalSum O ψ o = reducedSum V I O ψ o := by
  rw [← variable_elimination_gen V I O hIV hIO hIshare ψ hψ o]
  have hU : univ.biUnion V = univ := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact hcover x
  unfold totalSum blockSum sumOut fiber
  rw [hU]
  congr 1
  ext v
  simp

/- Paper: Corollary 118 "Sufficiency and necessity of the block marginal" (Section 2.3). -/
/-- Sufficiency: replacing the factor of a block by a factor with the same marginal
does not change either side of the elimination equality. -/
theorem marginal_sufficient (V I : ι → Finset α) (O : Finset α)
    (hcover : ∀ x, ∃ j, x ∈ V j) (hIV : ∀ j, I j ⊆ V j) (hIO : ∀ j, V j ∩ O ⊆ I j)
    (hIshare : ∀ j k, j ≠ k → V j ∩ V k ⊆ I j)
    (ψ : ι → (∀ x, X x) → K) (hψ : ∀ j, DependsOn (ψ j) (V j)) (j0 : ι)
    (ψ' : (∀ x, X x) → K) (hψ' : DependsOn ψ' (V j0))
    (hm : marginal (V j0) (I j0) ψ' = marginal (V j0) (I j0) (ψ j0)) (o : ∀ x, X x) :
    reducedSum V I O (Function.update ψ j0 ψ') o = reducedSum V I O ψ o ∧
    totalSum O (Function.update ψ j0 ψ') o = totalSum O ψ o := by
  have hR : reducedSum V I O (Function.update ψ j0 ψ') o = reducedSum V I O ψ o := by
    unfold reducedSum
    refine Finset.sum_congr rfl (fun u _ => Finset.prod_congr rfl (fun j _ => ?_))
    by_cases hj : j = j0
    · subst hj; simp [hm]
    · simp [Function.update_of_ne hj]
  have hψu : ∀ j, DependsOn (Function.update ψ j0 ψ' j) (V j) := by
    intro j
    by_cases hj : j = j0
    · subst hj; simpa using hψ'
    · simpa [Function.update_of_ne hj] using hψ j
  refine ⟨hR, ?_⟩
  rw [variable_elimination V I O hcover hIV hIO hIshare _ hψu o, hR,
    variable_elimination V I O hcover hIV hIO hIshare ψ hψ o]

/- Paper: Corollary 118 "Sufficiency and necessity of the block marginal" (Section 2.3). -/
/-- Necessity: if a block on all variables `α` with interface `I` gives
the same total sums as another one, for every external factor on `I`, then the marginals coincide. -/
theorem marginal_necessary (I : Finset α) (ψ ψ' : (∀ x, X x) → K)
    (h : ∀ ε : (∀ x, X x) → K, DependsOn ε I →
      ∑ v, ψ v * ε v = ∑ v, ψ' v * ε v) :
    marginal univ I ψ = marginal univ I ψ' := by
  funext u
  set ε : (∀ x, X x) → K := fun v => if ∀ x ∈ I, v x = u x then 1 else 0 with hε
  have hdep : DependsOn ε I := by
    intro v w hvw
    simp only [hε]
    have : (∀ x ∈ I, v x = u x) ↔ (∀ x ∈ I, w x = u x) := by
      constructor
      · intro hv x hx; rw [← hvw x hx]; exact hv x hx
      · intro hw x hx; rw [hvw x hx]; exact hw x hx
    simp only [this]
  have key : ∀ g : (∀ x, X x) → K, ∑ v, g v * ε v = marginal univ I g u := by
    intro g
    simp only [hε, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    unfold marginal sumOut fiber
    congr 1
    ext v
    simp
  rw [← key ψ, ← key ψ']
  exact h ε hdep

end Elim

/-! ## Remark on overlapping blocks -/

/- Paper: Remark 119 "A shared variable on the interface" (Section 2.3). -/
/-- The reaction `x₁x₂x₃` is recovered from the local factors and a common variable. -/
theorem overlap_identity (x1 x2 x3 : ℤ) (h2 : x2 = 1 ∨ x2 = -1) :
    x1 * x2 * x3 = (x1 * x2) * (x2 * x3) * x2 := by
  rcases h2 with rfl | rfl <;> ring

/- Paper: Remark 119 "A shared variable on the interface" (Section 2.3). -/
/-- The assignments `(+,+,+)` and `(−,−,−)` have the same local factors and different reactions. -/
theorem overlap_local_factors :
    ((1 : ℤ) * 1, (1 : ℤ) * 1) = ((-1 : ℤ) * -1, (-1 : ℤ) * -1) ∧
      (1 : ℤ) * 1 * 1 ≠ (-1) * (-1) * (-1) := by
  norm_num

end

end LTIntRelease.LTInt.P01R
