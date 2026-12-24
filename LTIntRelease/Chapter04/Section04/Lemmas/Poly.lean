/- Helper lemmas for items 2, 3 and 4 of Theorem 379: polynomial operators and the order of
interaction, the sign-product expansion, and the degree of a composition. -/
import LTIntRelease.Chapter04.Section04.Lemmas.Order

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module

namespace Poly

/-! ### Item 2: a polynomial operator on inputs of bounded order -/

section OrderPoly

variable {ι : Type*} {X : ι → Type*} (D : Set (∀ i, X i))

theorem one_mem_orderSpace : (1 : D → ℝ) ∈ orderSpace D ((0 : ℕ) : ℤ) :=
  coordSpace_le_orderSpace D (S := ∅) (by simp) (fun x y _ => rfl)

theorem pow_mem_orderSpace {y : D → ℝ} (m : ℕ) (hy : y ∈ orderSpace D m) (n : ℕ) :
    y ^ n ∈ orderSpace D ((n * m : ℕ) : ℤ) := by
  induction n with
  | zero => simpa using one_mem_orderSpace D
  | succ n ih =>
    have h := orderSpace_mul_add D (n * m) m ih hy
    rw [pow_succ, show (n + 1) * m = n * m + m by ring]
    exact h

theorem monomial_mem_orderSpace {κ : Type*} (y : κ → (D → ℝ)) (m : ℕ)
    (hy : ∀ j, y j ∈ orderSpace D m) [DecidableEq κ] (s : κ →₀ ℕ) (t : Finset κ) :
    ∏ i ∈ t, y i ^ s i ∈ orderSpace D (((∑ i ∈ t, s i) * m : ℕ) : ℤ) := by
  induction t using Finset.induction_on with
  | empty => simpa using one_mem_orderSpace D
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
    exact orderSpace_mul_add D _ _ (pow_mem_orderSpace D m (hy a) (s a)) ih

end OrderPoly

/-- The value of a polynomial on a family of functions, as a sum over its monomials. -/
theorem eval_fun_eq {A κ : Type*} (y : κ → (A → ℝ)) (P : MvPolynomial κ ℝ) :
    (fun x => MvPolynomial.eval (fun j => y j x) P) =
      ∑ s ∈ P.support, P.coeff s • ∏ i ∈ s.support, y i ^ s i := by
  funext x
  rw [MvPolynomial.eval_eq]
  simp [Finset.sum_apply, Finset.prod_apply]

/-- Item 2 of Theorem 379. -/
theorem poly_order {ι : Type*} {X : ι → Type*} (D : Set (∀ i, X i)) {κ : Type*}
    (y : κ → (D → ℝ)) (m d : ℕ) (hy : ∀ j, y j ∈ orderSpace D m) (P : MvPolynomial κ ℝ)
    (hP : P.totalDegree ≤ d) :
    (fun x => MvPolynomial.eval (fun j => y j x) P) ∈ orderSpace D ((d * m : ℕ) : ℤ) := by
  classical
  rw [eval_fun_eq]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  have h1 : ∑ i ∈ s.support, s i ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
  refine orderSpace_mono D ?_ (monomial_mem_orderSpace D y m hy s s.support)
  exact_mod_cast Nat.mul_le_mul_right m (h1.trans hP)

/-! ### Item 3: the sign-product expansion -/

section Sign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unit_sq (u : ℤˣ) : (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := by
  have h : (u : ℤ) * (u : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  exact_mod_cast h

theorem signChar_mul (I J : Finset ι) :
    signChar I * signChar J = (signChar (symmDiff I J) : (ι → ℤˣ) → ℝ) := by
  funext x
  simp only [Pi.mul_apply, signChar]
  set a : ι → ℝ := fun i => (((x i : ℤˣ) : ℤ) : ℝ) with ha
  have hI : ∏ i ∈ I, a i = (∏ i ∈ I \ J, a i) * ∏ i ∈ I ∩ J, a i := by
    rw [← Finset.prod_union (Finset.disjoint_left.2 fun i h1 h2 =>
      (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2)]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hJ : ∏ i ∈ J, a i = (∏ i ∈ J \ I, a i) * ∏ i ∈ I ∩ J, a i := by
    rw [← Finset.prod_union (Finset.disjoint_left.2 fun i h1 h2 =>
      (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1)]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hS : ∏ i ∈ symmDiff I J, a i = (∏ i ∈ I \ J, a i) * ∏ i ∈ J \ I, a i := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union]
    exact Finset.disjoint_left.2 fun i h1 h2 =>
      (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  have hsq : (∏ i ∈ I ∩ J, a i) * ∏ i ∈ I ∩ J, a i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => unit_sq (x i)
  rw [hI, hJ, hS]
  calc (∏ i ∈ I \ J, a i) * (∏ i ∈ I ∩ J, a i) * ((∏ i ∈ J \ I, a i) * ∏ i ∈ I ∩ J, a i)
      = (∏ i ∈ I \ J, a i) * ((∏ i ∈ I ∩ J, a i) * ∏ i ∈ I ∩ J, a i) * ∏ i ∈ J \ I, a i := by ring
    _ = _ := by rw [hsq, mul_one]

/-- The characters of the binary sign product are linearly independent. -/
theorem signChar_linearIndependent :
    LinearIndependent ℝ (fun I : Finset ι => (signChar I : (ι → ℤˣ) → ℝ)) := by
  let χ : Finset ι → ((ι → ℤˣ) →* ℝ) := fun I =>
    { toFun := signChar I
      map_one' := by simp [signChar]
      map_mul' := by
        intro x y
        simp only [signChar, Pi.mul_apply, Units.val_mul, Int.cast_mul]
        exact Finset.prod_mul_distrib }
  have hinj : Function.Injective χ := by
    intro I J h
    ext i
    have key : ∀ K : Finset ι, signChar K (Function.update (1 : ι → ℤˣ) i (-1)) =
        if i ∈ K then -1 else 1 := by
      intro K
      simp only [signChar, Function.update_apply]
      by_cases hi : i ∈ K
      · rw [Finset.prod_eq_single_of_mem i hi]
        · simp [hi]
        · intro j _ hj
          simp [hj]
      · rw [if_neg hi]
        refine Finset.prod_eq_one fun j hj => ?_
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]
    have h1 := congrArg (fun f : (ι → ℤˣ) →* ℝ => f (Function.update (1 : ι → ℤˣ) i (-1))) h
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, key] at h1
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J
    · exact ⟨fun _ => hJ, fun _ => hI⟩
    · rw [if_pos hI, if_neg hJ] at h1
      norm_num at h1
    · rw [if_neg hI, if_pos hJ] at h1
      norm_num at h1
    · exact ⟨fun h => absurd h hI, fun h => absurd h hJ⟩
  exact (linearIndependent_monoidHom (ι → ℤˣ) ℝ).comp χ hinj

/-- The coefficient map. -/
theorem coef_injective {c c' : Finset ι → ℝ}
    (h : ∑ J, c J • (signChar J : (ι → ℤˣ) → ℝ) = ∑ J, c' J • signChar J) : c = c' := by
  have := (Fintype.linearIndependent_iff.1 (signChar_linearIndependent (ι := ι))) (c - c')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext J
  exact sub_eq_zero.1 (this J)

/-- If a function lies in the span of the characters of `T`, every expansion is supported
in `T`. -/
theorem support_of_mem_span (T : Set (Finset ι)) {f : (ι → ℤˣ) → ℝ}
    (hf : f ∈ Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' T))
    (c : Finset ι → ℝ) (hc : f = ∑ J, c J • signChar J) : ∀ J, c J ≠ 0 → J ∈ T := by
  let M : Submodule ℝ ((ι → ℤˣ) → ℝ) :=
    { carrier := {f | ∃ a : Finset ι → ℝ, (∀ J, J ∉ T → a J = 0) ∧ f = ∑ J, a J • signChar J}
      add_mem' := by
        rintro f g ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a + b, fun J hJ => by simp [ha J hJ, hb J hJ], ?_⟩
        simp [add_smul, Finset.sum_add_distrib]
      zero_mem' := ⟨0, fun _ _ => rfl, by simp⟩
      smul_mem' := by
        rintro r f ⟨a, ha, rfl⟩
        refine ⟨r • a, fun J hJ => by simp [ha J hJ], ?_⟩
        simp [Finset.smul_sum, smul_smul] }
  have hle : Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' T) ≤ M := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    refine ⟨Pi.single I 1, fun J hJ => ?_, ?_⟩
    · have : J ≠ I := fun h => hJ (h ▸ hI)
      simp [Pi.single_apply, this]
    · simp [Pi.single_apply]
  obtain ⟨a, ha, hfa⟩ := hle hf
  have := coef_injective (hc.symm.trans hfa)
  intro J hJ
  by_contra hJT
  exact hJ ((congrFun this J).trans (ha J hJT))

variable {κ : Type*} (c : κ → Finset ι → ℝ)

/-- The set of the symmetric differences of `e` supports of the coefficient families. -/
def reach (e : ℕ) : Set (Finset ι) :=
  {J | ∃ I : Fin e → Finset ι, (∀ s, ∃ j, c j (I s) ≠ 0) ∧ J = (List.ofFn I).foldr symmDiff ∅}

theorem empty_mem_reach : (∅ : Finset ι) ∈ reach c 0 :=
  ⟨Fin.elim0, fun s => s.elim0, by simp⟩

theorem reach_cons {e : ℕ} {I₀ J : Finset ι} (h₀ : ∃ j, c j I₀ ≠ 0) (hJ : J ∈ reach c e) :
    symmDiff I₀ J ∈ reach c (e + 1) := by
  obtain ⟨I, hI, rfl⟩ := hJ
  refine ⟨Fin.cons I₀ I, fun s => ?_, ?_⟩
  · refine Fin.cases ?_ (fun t => ?_) s
    · simpa using h₀
    · simpa using hI t
  · rw [List.ofFn_succ]
    simp

theorem reach_of_succ {e : ℕ} {J : Finset ι} (hJ : J ∈ reach c (e + 1)) :
    ∃ I₀ J', (∃ j, c j I₀ ≠ 0) ∧ J' ∈ reach c e ∧ J = symmDiff I₀ J' := by
  obtain ⟨I, hI, rfl⟩ := hJ
  refine ⟨I 0, (List.ofFn fun i : Fin e => I i.succ).foldr symmDiff ∅, hI 0,
    ⟨fun i => I i.succ, fun s => hI _, rfl⟩, ?_⟩
  rw [List.ofFn_succ]
  simp

theorem reach_add {e f : ℕ} : ∀ {J K : Finset ι}, J ∈ reach c e → K ∈ reach c f →
    symmDiff J K ∈ reach c (e + f) := by
  induction e with
  | zero =>
    intro J K hJ hK
    obtain ⟨I, -, rfl⟩ := hJ
    have : symmDiff ((List.ofFn I).foldr symmDiff (∅ : Finset ι)) K = K := by
      ext a
      simp [Finset.mem_symmDiff]
    rw [this, Nat.zero_add]
    exact hK
  | succ e ih =>
    intro J K hJ hK
    obtain ⟨I₀, J', h₀, hJ', rfl⟩ := reach_of_succ c hJ
    have := reach_cons c (J := symmDiff J' K) h₀ (ih hJ' hK)
    rw [symmDiff_assoc]
    rwa [show e + 1 + f = e + f + 1 by omega]

theorem mem_span_reach_mul {e f : ℕ} {a b : (ι → ℤˣ) → ℝ}
    (ha : a ∈ Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' reach c e))
    (hb : b ∈ Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' reach c f)) :
    a * b ∈ Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' reach c (e + f)) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨J, hJ, rfl⟩, _, ⟨K, hK, rfl⟩, rfl⟩
  exact ⟨symmDiff J K, reach_add c hJ hK, (signChar_mul J K).symm⟩

theorem pow_mem_span_reach {y : κ → ((ι → ℤˣ) → ℝ)}
    (hy : ∀ j, y j = ∑ I, c j I • signChar I) (j : κ) (n : ℕ) :
    y j ^ n ∈ Submodule.span ℝ
      ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' reach c n) := by
  induction n with
  | zero =>
    refine Submodule.subset_span ⟨∅, empty_mem_reach c, ?_⟩
    funext x
    simp [signChar]
  | succ n ih =>
    have h1 : y j ∈ Submodule.span ℝ
        ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' reach c 1) := by
      rw [hy j]
      refine Submodule.sum_mem _ fun I _ => ?_
      by_cases h0 : c j I = 0
      · rw [h0, zero_smul]
        exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, ?_, rfl⟩)
        exact ⟨fun _ => I, fun _ => ⟨j, h0⟩, by simp; exact (symmDiff_bot I).symm⟩
    rw [pow_succ]
    exact mem_span_reach_mul c ih h1

theorem prod_mem_span_reach {y : κ → ((ι → ℤˣ) → ℝ)} [DecidableEq κ]
    (hy : ∀ j, y j = ∑ I, c j I • signChar I) (s : κ →₀ ℕ) (t : Finset κ) :
    ∏ i ∈ t, y i ^ s i ∈ Submodule.span ℝ
      ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' reach c (∑ i ∈ t, s i)) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine Submodule.subset_span ⟨∅, empty_mem_reach c, ?_⟩
    funext x
    simp [signChar]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mem_span_reach_mul c (pow_mem_span_reach c hy a (s a)) ih

/-- Item 3 of Theorem 379. -/
theorem sign_expansion {y : κ → ((ι → ℤˣ) → ℝ)} (hy : ∀ j, y j = ∑ I, c j I • signChar I)
    (d : ℕ) (P : MvPolynomial κ ℝ) (hP : P.totalDegree ≤ d) :
    (∃ c' : Finset ι → ℝ,
        (fun x => MvPolynomial.eval (fun j => y j x) P) = ∑ J, c' J • signChar J) ∧
      ∀ c' : Finset ι → ℝ,
        (fun x => MvPolynomial.eval (fun j => y j x) P) = ∑ J, c' J • signChar J →
        ∀ J, c' J ≠ 0 → ∃ (e : ℕ) (_ : e ≤ d) (I : Fin e → Finset ι),
          (∀ s, ∃ j, c j (I s) ≠ 0) ∧ J = (List.ofFn I).foldr symmDiff ∅ := by
  classical
  set T : Set (Finset ι) := {J | ∃ e ≤ d, J ∈ reach c e} with hT
  have hmem : (fun x => MvPolynomial.eval (fun j => y j x) P) ∈
      Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' T) := by
    rw [eval_fun_eq]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have h1 : ∑ i ∈ s.support, s i ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    refine Submodule.span_mono ?_ (prod_mem_span_reach c hy s s.support)
    rintro _ ⟨J, hJ, rfl⟩
    exact ⟨J, ⟨_, h1.trans hP, hJ⟩, rfl⟩
  refine ⟨?_, fun c' hc' J hJ => ?_⟩
  · -- existence of an expansion
    have hall : ∀ f ∈ Submodule.span ℝ ((fun I => (signChar I : (ι → ℤˣ) → ℝ)) '' T),
        ∃ c' : Finset ι → ℝ, f = ∑ J, c' J • signChar J := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨I, -, rfl⟩ := hx
        exact ⟨Pi.single I 1, by simp [Pi.single_apply]⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, by simp [add_smul, Finset.sum_add_distrib]⟩
      | smul r x _ hx =>
        obtain ⟨a, rfl⟩ := hx
        exact ⟨r • a, by simp [Finset.smul_sum, smul_smul]⟩
    exact hall _ hmem
  · obtain ⟨e, he, hJe⟩ := support_of_mem_span T hmem c' hc' J hJ
    obtain ⟨I, hI, hIJ⟩ := hJe
    exact ⟨e, he, I, hI, hIJ⟩

end Sign

/-! ### Item 4: the degree of a composition along the graph -/

theorem totalDegree_aeval_le {σ τ : Type*} (q : σ → MvPolynomial τ ℝ) (M : ℕ)
    (hq : ∀ i, (q i).totalDegree ≤ M) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval q P).totalDegree ≤ P.totalDegree * M := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h0 : (algebraMap ℝ (MvPolynomial τ ℝ) (P.coeff s)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.totalDegree_C _
  rw [h0, zero_add]
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
  calc ∑ i ∈ s.support, (q i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * M :=
        Finset.sum_le_sum fun i _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hq i))
    _ = (∑ i ∈ s.support, s i) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ P.totalDegree * M :=
        Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

/-- Item 4 of Theorem 379. -/
theorem compPoly_degree {n : ℕ} (G : PolyGraph n) :
    ∀ (v : Fin n) (c : G.κ v), (G.compPoly v c).totalDegree ≤ G.compositionDegree v
  | v, c => by
    rw [PolyGraph.compPoly, PolyGraph.compositionDegree]
    by_cases hv : G.isInput v = true
    · rw [if_pos hv, if_pos hv, MvPolynomial.totalDegree_X]
    · rw [if_neg hv, if_neg hv]
      have ih : ∀ pi : (Σ p : G.pred v, G.κ p.1),
          (G.compPoly pi.1.1 pi.2).totalDegree ≤
            (G.pred v).attach.sup (fun p => G.compositionDegree p.1) := fun pi =>
        (compPoly_degree G pi.1.1 pi.2).trans
          (Finset.le_sup (f := fun p : G.pred v => G.compositionDegree p.1)
            (Finset.mem_attach _ pi.1))
      exact (totalDegree_aeval_le _ _ ih _).trans (Nat.mul_le_mul_right _ (G.P_deg v c))
termination_by v => v.val
decreasing_by exact G.pred_lt v pi.1.1 pi.1.2

/-! ### Item 5: the recursion of the composition error -/

/-- Item 5 of Theorem 379. -/
theorem error_recursion {n : ℕ} (G : PolyGraph n) (x : ∀ v, G.κ v → ℝ) (δ L : Fin n → NNReal)
    (h1 : ∀ v, G.isInput v = false →
      ‖G.F v (fun p => G.actual x p.1) - G.applyP v (fun p => G.actual x p.1)‖₊ ≤ δ v)
    (h2 : ∀ v, G.isInput v = false →
      ‖G.applyP v (fun p => G.actual x p.1) - G.applyP v (fun p => G.approx x p.1)‖₊ ≤
        L v * ‖(fun p : G.pred v => G.actual x p.1 - G.approx x p.1)‖₊)
    (v : Fin n) (hv : G.isInput v = false) :
    ‖G.actual x v - G.approx x v‖₊ ≤
      δ v + L v * (G.pred v).sup (fun p => ‖G.actual x p - G.approx x p‖₊) := by
  have hv' : ¬ G.isInput v = true := by simp [hv]
  have ha : G.actual x v = G.F v (fun p => G.actual x p.1) := by
    rw [PolyGraph.actual, if_neg hv']
  have hb : G.approx x v = G.applyP v (fun p => G.approx x p.1) := by
    rw [PolyGraph.approx, if_neg hv']
  have hsup : ‖(fun p : G.pred v => G.actual x p.1 - G.approx x p.1)‖₊ ≤
      (G.pred v).sup (fun p => ‖G.actual x p - G.approx x p‖₊) := by
    refine (Pi.nnnorm_def _).le.trans (Finset.sup_le fun b _ => ?_)
    exact Finset.le_sup (f := fun p => ‖G.actual x p - G.approx x p‖₊) b.2
  have hsplit : G.actual x v - G.approx x v =
      (G.F v (fun p => G.actual x p.1) - G.applyP v (fun p => G.actual x p.1)) +
        (G.applyP v (fun p => G.actual x p.1) - G.applyP v (fun p => G.approx x p.1)) := by
    rw [ha, hb]
    abel
  rw [hsplit]
  refine (nnnorm_add_le _ _).trans (add_le_add (h1 v hv) ((h2 v hv).trans ?_))
  exact mul_le_mul_left' hsup _

end Poly

end
end LTIntRelease.LTInt.Ch4
