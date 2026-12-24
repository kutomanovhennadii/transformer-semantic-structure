/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): the
regularity classes and the polynomial readings (Theorem 283 and Proposition 284). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u

/-! ### Theorem 283 -/

section Regularity
variable {O : Type u} {m : ℕ}

/-- Theorem 283, Item 2 (the construction of the alignment): if the coordinates of `Q` lie in `𝒜_r(P)`
and the coordinates of `P` lie in `𝒜_r(Q)`, then `Q = C P` for a bijection `C` such that `C` and its
inverse have the regularity `r`. -/
theorem regular_align_of_coords {P Q : O → Fin m → ℝ} (hP : Function.Surjective P)
    (hQ : Function.Surjective Q) (r : WithTop ℕ∞)
    (h1 : ∀ j, (fun a => Q a j) ∈ regularReadings r P)
    (h2 : ∀ j, (fun a => P a j) ∈ regularReadings r Q) :
    ∃ C : (Fin m → ℝ) ≃ (Fin m → ℝ), ContDiff ℝ r C ∧ ContDiff ℝ r C.symm ∧
      ∀ a, Q a = C (P a) := by
  simp only [regularReadings, Set.mem_setOf_eq] at h1 h2
  choose c hc hcq using h1
  choose d hd hdp using h2
  have hCP : ∀ a, (fun j => c j (P a)) = Q a := fun a => funext fun j => (congrFun (hcq j) a).symm
  have hDQ : ∀ a, (fun j => d j (Q a)) = P a := fun a => funext fun j => (congrFun (hdp j) a).symm
  have hl : Function.LeftInverse (fun y j => d j y) (fun x j => c j x) := by
    intro x
    obtain ⟨a, rfl⟩ := hP x
    show (fun j => d j (fun j' => c j' (P a))) = P a
    rw [hCP, hDQ]
  have hr : Function.RightInverse (fun y j => d j y) (fun x j => c j x) := by
    intro y
    obtain ⟨a, rfl⟩ := hQ y
    show (fun j => c j (fun j' => d j' (Q a))) = Q a
    rw [hDQ, hCP]
  exact ⟨⟨fun x j => c j x, fun y j => d j y, hl, hr⟩, contDiff_pi.2 hc, contDiff_pi.2 hd,
    fun a => (hCP a).symm⟩

/-- Theorem 283, Item 1 (sufficiency): a regular alignment with a regular inverse gives the equality of
the spaces of functions. -/
theorem regular_eq_of_align {P Q : O → Fin m → ℝ} (r : WithTop ℕ∞)
    (C : (Fin m → ℝ) ≃ (Fin m → ℝ)) (hC : ContDiff ℝ r C) (hC' : ContDiff ℝ r C.symm)
    (hPQ : ∀ a, Q a = C (P a)) : regularReadings r P = regularReadings r Q := by
  ext f
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h ∘ C.symm, hh.comp hC', ?_⟩
    funext a
    simp [Function.comp, hPQ]
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h ∘ C, hh.comp hC, funext fun a => by simp [Function.comp, hPQ]⟩

end Regularity

/-! ### Proposition 284 -/

section Polynomials
variable {m : ℕ}

theorem degree_nsmul_eq (d : Fin m →₀ ℕ) (n : ℕ) : (n • d).degree = n * d.degree := by
  induction n with
  | zero => simp [Finsupp.degree_zero]
  | succ n ih => rw [succ_nsmul, Finsupp.degree_add, ih]; ring

/-- The total degree of a power in the polynomial ring over `ℝ`: `deg (c ^ n) = n deg c`. -/
theorem totalDegree_pow_eq (c : MvPolynomial (Fin m) ℝ) (n : ℕ) :
    (c ^ n).totalDegree = n * c.totalDegree := by
  have key : ∀ f : MvPolynomial (Fin m) ℝ, f ≠ 0 →
      f.totalDegree = (MonomialOrder.degLex.degree f).degree := by
    intro f hf
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      have h1 := MonomialOrder.degLex.le_degree hs
      rw [MonomialOrder.degLex_le_iff] at h1
      exact Finsupp.DegLex.monotone_degree h1
    · exact MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.2 (MonomialOrder.coeff_degree_ne_zero_iff.2 hf))
  by_cases hc : c = 0
  · subst hc
    cases n <;> simp
  · have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
    rw [key _ hcn, key _ hc, MonomialOrder.degree_pow, degree_nsmul_eq]

/-- A monomial exponent of degree at most `1` is `0` or a single variable. -/
theorem eq_zero_or_single_of_degree_le_one (d : Fin m →₀ ℕ) (h : d.degree ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  have hdeg : d.degree = ∑ i, d i := by
    unfold Finsupp.degree
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.1 hi)
  rw [hdeg] at h
  by_cases h0 : ∀ i, d i = 0
  · left
    ext i
    simp [h0 i]
  · right
    push_neg at h0
    obtain ⟨i, hi⟩ := h0
    have hle : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hi1 : d i = 1 := by omega
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hi1]
    · have h2 : d i + d j ≤ ∑ k, d k := by
        rw [← Finset.sum_pair (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 : d j = 0 := by omega
      simp [h3, Finsupp.single_apply, Ne.symm hj]

/-- A polynomial of total degree at most `1` is affine. -/
theorem eval_of_totalDegree_le_one (f : MvPolynomial (Fin m) ℝ) (hf : f.totalDegree ≤ 1)
    (x : Fin m → ℝ) :
    MvPolynomial.eval x f =
      MvPolynomial.coeff 0 f + ∑ i, MvPolynomial.coeff (Finsupp.single i 1) f * x i := by
  have hrepr : f = MvPolynomial.C (MvPolynomial.coeff 0 f) +
      ∑ i, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single i 1) f) * MvPolynomial.X i := by
    ext d
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    by_cases hd : d.degree ≤ 1
    · rcases eq_zero_or_single_of_degree_le_one d hd with rfl | ⟨i, rfl⟩
      · have : ∀ i : Fin m, (Finsupp.single i 1 : Fin m →₀ ℕ) ≠ 0 := fun i => by simp
        simp [this]
      · have h1 : ∀ k : Fin m, (Finsupp.single k 1 : Fin m →₀ ℕ) = Finsupp.single i 1 ↔ k = i :=
          fun k => Finsupp.single_left_inj one_ne_zero
        have h0 : (0 : Fin m →₀ ℕ) ≠ Finsupp.single i 1 := fun h => by
          have := congrArg (fun f => f i) h
          simp at this
        simp only [h1]
        simp [h0]
    · have hlt : f.totalDegree < d.sum fun _ e => e := by
        have : d.degree = d.sum fun _ e => e := rfl
        omega
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt]
      have hne0 : (0 : Fin m →₀ ℕ) ≠ d := by
        rintro rfl
        simp at hd
      have hne : ∀ i : Fin m, (Finsupp.single i 1 : Fin m →₀ ℕ) ≠ d := by
        rintro i rfl
        simp at hd
      simp [hne0, hne]
  conv_lhs => rw [hrepr]
  simp

/-- Hadamard-free polynomial calculus: the composition of a polynomial with polynomials of total
degree at most `1` has total degree at most that of the polynomial. -/
theorem totalDegree_bind₁_le {n : ℕ} (c : Fin m → MvPolynomial (Fin n) ℝ)
    (hc : ∀ j, (c j).totalDegree ≤ 1) (h : MvPolynomial (Fin m) ℝ) :
    (MvPolynomial.bind₁ c h).totalDegree ≤ h.totalDegree := by
  conv_lhs => rw [h.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (MvPolynomial.le_totalDegree hd)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have := hc i
  nlinarith

/-- A polynomial in the affine coordinate functions of an affine map `A` is a polynomial of at most the
same degree: `h (A x) = h' (x)`. -/
theorem poly_comp_affine (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (h : MvPolynomial (Fin m) ℝ) :
    ∃ h' : MvPolynomial (Fin m) ℝ, h'.totalDegree ≤ h.totalDegree ∧
      ∀ x, MvPolynomial.eval (A x) h = MvPolynomial.eval x h' := by
  classical
  let c : Fin m → MvPolynomial (Fin m) ℝ := fun j =>
    MvPolynomial.C (A 0 j) +
      ∑ i, MvPolynomial.C (A.linear (fun k => if i = k then 1 else 0) j) * MvPolynomial.X i
  have hc : ∀ j, (c j).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have hev : ∀ x j, MvPolynomial.eval x (c j) = A x j := by
    intro x j
    have h1 : A.linear x = A x - A 0 := by
      have := A.linearMap_vsub x 0
      simpa using this
    have h2 := LinearMap.pi_apply_eq_sum_univ A.linear x
    have h3 : A x j = A 0 j + ∑ i, x i * A.linear (fun k => if i = k then 1 else 0) j := by
      have h4 := congrFun (h1.symm.trans h2) j
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
      linarith
    rw [h3]
    simp only [c, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨MvPolynomial.bind₁ c h, (totalDegree_bind₁_le c hc h), fun x => ?_⟩
  show MvPolynomial.eval₂Hom (RingHom.id ℝ) (A x) h =
    MvPolynomial.eval₂Hom (RingHom.id ℝ) x (MvPolynomial.bind₁ c h)
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hAx : A x = fun i => MvPolynomial.eval₂Hom (RingHom.id ℝ) x (c i) :=
    funext fun j => (hev x j).symm
  rw [hAx]

/-- Polynomials of total degree at most `1` define an affine map. -/
theorem affine_of_polys (c : Fin m → MvPolynomial (Fin m) ℝ) (hc : ∀ j, (c j).totalDegree ≤ 1) :
    ∃ A : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ), ∀ x j, A x j = MvPolynomial.eval x (c j) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun j =>
    ∑ i, MvPolynomial.coeff (Finsupp.single i 1) (c j) • (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ)
  refine ⟨L.toAffineMap + AffineMap.const ℝ (Fin m → ℝ) (fun j => MvPolynomial.coeff 0 (c j)),
    fun x j => ?_⟩
  rw [eval_of_totalDegree_le_one (c j) (hc j) x]
  simp [L, LinearMap.pi_apply, LinearMap.sum_apply, add_comm]

/-- Proposition 284, the rigidity: the equality of the polynomial readings forces an affine alignment. -/
theorem polynomial_readings_affine {O : Type u} (P Q : O → Fin m → ℝ) (hP : Function.Surjective P)
    (hQ : Function.Surjective Q) (p : ℕ) (hp : 1 ≤ p)
    (hEq : polynomialReadings p P = polynomialReadings p Q) :
    ∃ C : (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ), ∀ a, Q a = C (P a) := by
  -- the coordinates of the second map are polynomials of degree at most `1` in the first
  have key : ∀ (P Q : O → Fin m → ℝ), Function.Surjective P →
      polynomialReadings p P = polynomialReadings p Q →
      ∃ c : Fin m → MvPolynomial (Fin m) ℝ, (∀ j, (c j).totalDegree ≤ 1) ∧
        ∀ a j, Q a j = MvPolynomial.eval (P a) (c j) := by
    intro P Q hP hEq
    have hcoord : ∀ j, ∃ c : MvPolynomial (Fin m) ℝ, c.totalDegree ≤ 1 ∧
        ∀ a, Q a j = MvPolynomial.eval (P a) c := by
      intro j
      have hmem : (fun a => Q a j) ∈ polynomialReadings p Q :=
        ⟨MvPolynomial.X j, by simpa using hp, by funext a; simp⟩
      rw [← hEq] at hmem
      obtain ⟨c, hcp, hc⟩ := hmem
      have hpow : (fun a => Q a j ^ p) ∈ polynomialReadings p Q :=
        ⟨MvPolynomial.X j ^ p, by
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          simp, by funext a; simp⟩
      rw [← hEq] at hpow
      obtain ⟨g, hgp, hg⟩ := hpow
      have hcg : c ^ p = g := by
        apply MvPolynomial.funext
        intro x
        obtain ⟨a, rfl⟩ := hP x
        have h1 := congrFun hc a
        have h2 := congrFun hg a
        simp only at h1 h2
        rw [map_pow, ← h1, ← h2]
      have hdeg : p * c.totalDegree ≤ p * 1 := by
        rw [← totalDegree_pow_eq, hcg]
        simpa using hgp
      refine ⟨c, Nat.le_of_mul_le_mul_left hdeg hp, fun a => congrFun hc a⟩
    choose c hc1 hc2 using hcoord
    exact ⟨c, hc1, fun a j => hc2 j a⟩
  obtain ⟨c, hc1, hc2⟩ := key P Q hP hEq
  obtain ⟨d, hd1, hd2⟩ := key Q P hQ hEq.symm
  obtain ⟨A, hA⟩ := affine_of_polys c hc1
  obtain ⟨B, hB⟩ := affine_of_polys d hd1
  have hQA : ∀ a, Q a = A (P a) := fun a => funext fun j => by rw [hA, hc2]
  have hPB : ∀ a, P a = B (Q a) := fun a => funext fun j => by rw [hB, hd2]
  have hBA : ∀ x, B (A x) = x := by
    intro x
    obtain ⟨a, rfl⟩ := hP x
    rw [← hQA, ← hPB]
  have hAB : ∀ y, A (B y) = y := by
    intro y
    obtain ⟨a, rfl⟩ := hQ y
    rw [← hPB, ← hQA]
  have hbij : Function.Bijective A :=
    Function.bijective_iff_has_inverse.2 ⟨B, hBA, hAB⟩
  exact ⟨AffineEquiv.ofBijective hbij, hQA⟩

/-- Proposition 284, the converse: an invertible affine alignment gives the equality of the polynomial
readings. -/
theorem polynomial_readings_eq_of_affine {O : Type u} (P Q : O → Fin m → ℝ) (p : ℕ)
    (C : (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ)) (hC : ∀ a, Q a = C (P a)) :
    polynomialReadings p P = polynomialReadings p Q := by
  ext f
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨h', hh', hev⟩ := poly_comp_affine (C.symm : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) h
    refine ⟨h', hh'.trans hh, funext fun a => ?_⟩
    have := hev (Q a)
    have hsym : C.symm (Q a) = P a := by rw [hC a]; simp
    simp only [AffineEquiv.coe_toAffineMap, hsym] at this
    exact this
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨h', hh', hev⟩ := poly_comp_affine (C : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) h
    refine ⟨h', hh'.trans hh, funext fun a => ?_⟩
    have := hev (P a)
    simp only [AffineEquiv.coe_toAffineMap] at this
    rw [hC, this]

end Polynomials

end

end LTIntRelease.LTInt.Ch3
