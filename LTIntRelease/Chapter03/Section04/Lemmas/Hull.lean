/- Helper lemmas of Section 3.4 (Chapter 3), Corollary 270 (the affine hull is not universal). -/
import LTIntRelease.Chapter03.Section04.Definitions

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w

section Hull
variable {E : Type v} [AddCommGroup E] [Module ℝ E]

/-- The states of the prefix of length `3` of the three-point representation. -/
abbrev threePointState (E : Type v) := PrefixState (fun _ : Fin 3 => E) 3

/-- The position `j` of the paper as an index of the prefix of length `3`. -/
def s3 (j : Fin 3) : {j : Fin 3 // j.val < 3} := ⟨j, j.2⟩

/-- The coordinate `t_{j+1}` of a text as a function on the texts. -/
def tfun (j : Fin 3) : (Fin 3 → Fin 3) → ℝ := fun ω => ((ω j : ℕ) : ℝ)

/-- The function `f(t₂) - f(t₁)` on the texts. -/
def gfun (f : ℝ → ℝ) : (Fin 3 → Fin 3) → ℝ :=
  fun ω => f ((ω 1 : ℕ) : ℝ) - f ((ω 0 : ℕ) : ℝ)

/-- The five functions `1, t₁, t₂, t₃, f(t₂) - f(t₁)` on the texts. -/
def hullFamily (f : ℝ → ℝ) : Fin 5 → ((Fin 3 → Fin 3) → ℝ) :=
  ![1, tfun 0, tfun 1, tfun 2, gfun f]

theorem hullFamily_zero (f : ℝ → ℝ) : hullFamily f 0 = 1 := rfl
theorem hullFamily_one (f : ℝ → ℝ) : hullFamily f 1 = tfun 0 := rfl
theorem hullFamily_two (f : ℝ → ℝ) : hullFamily f 2 = tfun 1 := rfl
theorem hullFamily_three (f : ℝ → ℝ) : hullFamily f 3 = tfun 2 := rfl
theorem hullFamily_four (f : ℝ → ℝ) : hullFamily f 4 = gfun f := rfl

/-- The text `(a, b, c)`. -/
def pt (a b c : Fin 3) : Fin 3 → Fin 3 := ![a, b, c]

theorem pt_zero (a b c : Fin 3) : pt a b c 0 = a := rfl
theorem pt_one (a b c : Fin 3) : pt a b c 1 = b := rfl
theorem pt_two (a b c : Fin 3) : pt a b c 2 = c := rfl

/-- The embedding of the state of one position into the prefix of length `3`. -/
def sing (j : Fin 3) (a : E) : threePointState E :=
  Pi.single (f := fun _ : {j : Fin 3 // j.val < 3} => E) (s3 j) a

theorem sing_smul (j : Fin 3) (c : ℝ) (a : E) : sing j (c • a) = c • sing j a := by
  funext k
  by_cases h : k = s3 j
  · subst h; simp [sing]
  · simp [sing, Pi.single_eq_of_ne h]

/-- The reading of the position `j` by a functional `l` of the state space. -/
def phiAt (j : Fin 3) (l : E →ₗ[ℝ] ℝ) : Module.Dual ℝ (threePointState E) :=
  l.comp (LinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin 3 // j.val < 3} => E) (s3 j))

theorem prefix_decomp (x : threePointState E) : x = ∑ j : Fin 3, sing j (x (s3 j)) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k.1]
  · have : s3 k.1 = k := Subtype.ext rfl
    simp only [sing]
    rw [this]
    exact (Pi.single_eq_same (f := fun _ : {j : Fin 3 // j.val < 3} => E) k (x k)).symm
  · intro b _ hb
    have : s3 b ≠ k := fun h => hb (congrArg Subtype.val h)
    exact Pi.single_eq_of_ne this.symm _
  · simp

theorem phiAt_sing (j k : Fin 3) (l : E →ₗ[ℝ] ℝ) (a : E) :
    phiAt k l (sing j a) = if j = k then l a else 0 := by
  by_cases h : j = k
  · subst h
    simp [phiAt, sing, s3]
  · have : s3 j ≠ s3 k := fun h' => h (congrArg Subtype.val h')
    simp [phiAt, sing, h, Pi.single_eq_of_ne this.symm]

theorem coord_rep (e : E) (φ : Module.Dual ℝ (threePointState E)) (ω : Fin 3 → Fin 3) :
    (threePointRep e).coordinateFunction 3 φ ω = ∑ j : Fin 3, tfun j ω * φ (sing j e) := by
  unfold Representation.coordinateFunction
  have h : (threePointRep e).prefixMap 3 ω = ∑ j : Fin 3, sing j (tfun j ω • e) :=
    prefix_decomp ((threePointRep e).prefixMap 3 ω)
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sing_smul, map_smul, smul_eq_mul]

theorem coord_shifted (f : ℝ → ℝ) (e u : E) (φ : Module.Dual ℝ (threePointState E))
    (ω : Fin 3 → Fin 3) :
    (threePointShifted f e u).coordinateFunction 3 φ ω =
      (threePointRep e).coordinateFunction 3 φ ω + gfun f ω * φ (sing 2 u) := by
  unfold Representation.coordinateFunction
  have h : (threePointShifted f e u).prefixMap 3 ω =
      (threePointRep e).prefixMap 3 ω + sing 2 (gfun f ω • u) := by
    funext k
    obtain ⟨j, hj⟩ := k
    fin_cases j <;>
      simp [Representation.prefixMap, threePointShifted, threePointRep, sing, s3, gfun,
        Pi.single_apply]
  rw [h, map_add, sing_smul, map_smul, smul_eq_mul]

theorem coord_phi_rep (e : E) (j : Fin 3) (l : E →ₗ[ℝ] ℝ) :
    (threePointRep e).coordinateFunction 3 (phiAt j l) = l e • tfun j := by
  funext ω
  rw [coord_rep]
  simp [phiAt_sing, tfun, mul_comm]

theorem coord_phi_shifted (f : ℝ → ℝ) (e u : E) (j : Fin 3) (l : E →ₗ[ℝ] ℝ) :
    (threePointShifted f e u).coordinateFunction 3 (phiAt j l) =
      l e • tfun j + (if j = 2 then l u else 0) • gfun f := by
  funext ω
  rw [coord_shifted, coord_phi_rep, phiAt_sing]
  by_cases h : (2 : Fin 3) = j
  · subst h; simp [mul_comm]
  · have h' : j ≠ 2 := Ne.symm h
    simp [h, h', mul_comm]

theorem exists_functional (e u : E) (hind : LinearIndependent ℝ ![e, u]) (a b : ℝ) :
    ∃ l : E →ₗ[ℝ] ℝ, l e = a ∧ l u = b := by
  classical
  let B := Basis.span hind
  let g : Submodule.span ℝ (Set.range ![e, u]) →ₗ[ℝ] ℝ := B.constr ℝ ![a, b]
  obtain ⟨l, hl⟩ := LinearMap.exists_extend g
  refine ⟨l, ?_, ?_⟩
  · have h0 : ((B 0 : Submodule.span ℝ (Set.range ![e, u])) : E) = e := by
      simp [B, Basis.span_apply]
    have := LinearMap.congr_fun hl (B 0)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, h0] at this
    rw [this]
    simp [g, Basis.constr_basis]
  · have h0 : ((B 1 : Submodule.span ℝ (Set.range ![e, u])) : E) = u := by
      simp [B, Basis.span_apply]
    have := LinearMap.congr_fun hl (B 1)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, h0] at this
    rw [this]
    simp [g, Basis.constr_basis]

theorem hullFamily_li (f : ℝ → ℝ) (hf : f 2 - f 1 ≠ f 1 - f 0) :
    LinearIndependent ℝ (hullFamily f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_five] at hc
  have key : ∀ ω : Fin 3 → Fin 3,
      c 0 + c 1 * tfun 0 ω + c 2 * tfun 1 ω + c 3 * tfun 2 ω + c 4 * gfun f ω = 0 := by
    intro ω
    have := congrFun hc ω
    simpa [hullFamily_zero, hullFamily_one, hullFamily_two, hullFamily_three,
      hullFamily_four] using this
  have e0 := key (pt 0 0 0)
  have e1 := key (pt 0 0 1)
  have e2 := key (pt 1 0 0)
  have e3 := key (pt 2 0 0)
  have e4 := key (pt 0 1 0)
  simp [tfun, gfun, pt_zero, pt_one, pt_two] at e0 e1 e2 e3 e4
  have h0 : c 0 = 0 := by linarith
  have h4 : c 4 * (f 2 - f 1 - (f 1 - f 0)) = 0 := by linarith
  have hc4 : c 4 = 0 := (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hf)
  rw [hc4] at e2 e4
  have h1 : c 1 = 0 := by linarith
  have h2 : c 2 = 0 := by linarith
  have h3 : c 3 = 0 := by linarith
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact hc4

theorem rep_inj (e : E) (he : e ≠ 0) {i : ℕ} (hi : 3 ≤ i) {p q : Fin 3 → Fin 3}
    (h : (threePointRep e).prefixMap i p = (threePointRep e).prefixMap i q) : p = q := by
  funext a
  have h1 := congrFun h ⟨a, lt_of_lt_of_le a.2 hi⟩
  have h2 : ((p a : ℕ) : ℝ) • e = ((q a : ℕ) : ℝ) • e := h1
  have h3 := smul_left_injective ℝ he h2
  exact Fin.ext (Nat.cast_injective h3)

theorem shifted_state_lt (f : ℝ → ℝ) (e u : E) (j : Fin 3) (hj : j ≠ 2) (ω : Fin 3 → Fin 3) :
    (threePointShifted f e u).state j ω = tfun j ω • e := by
  simp [threePointShifted, hj, tfun]

theorem shifted_state_two (f : ℝ → ℝ) (e u : E) (ω : Fin 3 → Fin 3) :
    (threePointShifted f e u).state 2 ω = tfun 2 ω • e + gfun f ω • u := by
  simp [threePointShifted, tfun, gfun]

theorem shifted_inj (f : ℝ → ℝ) (e u : E) (he : e ≠ 0) {i : ℕ} (hi : 3 ≤ i)
    {p q : Fin 3 → Fin 3}
    (h : (threePointShifted f e u).prefixMap i p = (threePointShifted f e u).prefixMap i q) :
    p = q := by
  have hs : ∀ j : Fin 3, (threePointShifted f e u).state j p = (threePointShifted f e u).state j q :=
    fun j => congrFun h ⟨j, lt_of_lt_of_le j.2 hi⟩
  have inj : ∀ j : Fin 3, j ≠ 2 → p j = q j := by
    intro j hj
    have h1 := hs j
    rw [shifted_state_lt f e u j hj, shifted_state_lt f e u j hj] at h1
    have h3 := smul_left_injective ℝ he h1
    exact Fin.ext (Nat.cast_injective h3)
  have hg : gfun f p = gfun f q := by
    have h0 := inj 0 (by decide)
    have h1 := inj 1 (by decide)
    simp [gfun, h0, h1]
  have h2 := hs 2
  rw [shifted_state_two, shifted_state_two, hg] at h2
  have h2' : tfun 2 p • e = tfun 2 q • e := add_right_cancel h2
  have h3 := smul_left_injective ℝ he h2'
  have hp2 : p 2 = q 2 := Fin.ext (Nat.cast_injective h3)
  funext a
  by_cases ha : a = 2
  · subst ha; exact hp2
  · exact inj a ha

theorem prefix_eq_iff (f : ℝ → ℝ) (e u : E) (he : e ≠ 0) (i : ℕ) (p q : Fin 3 → Fin 3) :
    (threePointRep e).prefixMap i p = (threePointRep e).prefixMap i q ↔
      (threePointShifted f e u).prefixMap i p = (threePointShifted f e u).prefixMap i q := by
  by_cases hi : 3 ≤ i
  · constructor
    · intro h; rw [rep_inj e he hi h]
    · intro h; rw [shifted_inj f e u he hi h]
  · have hsame : (threePointShifted f e u).prefixMap i = (threePointRep e).prefixMap i := by
      funext ω ⟨j, hj⟩
      have hj2 : j ≠ 2 := by
        intro h
        rw [h] at hj
        simp at hj
        omega
      simp [Representation.prefixMap, shifted_state_lt f e u j hj2, threePointRep, tfun]
    rw [hsame]

/-- The affine readings of the original representation. -/
theorem affine_rep_eq (f : ℝ → ℝ) (e u : E) (hind : LinearIndependent ℝ ![e, u]) :
    (threePointRep e).affineReadings 3 =
      Submodule.span ℝ (Set.range (hullFamily f ∘ Fin.castSucc)) := by
  obtain ⟨l1, hl1e, hl1u⟩ := exists_functional e u hind 1 0
  apply le_antisymm
  · unfold Representation.affineReadings
    refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
    · rw [Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, rfl⟩
    · refine le_trans (Submodule.span_le.2 ?_) (le_refl _)
      rintro _ ⟨φ, rfl⟩
      have : (threePointRep e).coordinateFunction 3 φ =
          φ (sing 0 e) • tfun 0 + φ (sing 1 e) • tfun 1 + φ (sing 2 e) • tfun 2 := by
        funext ω
        rw [coord_rep]
        simp [Fin.sum_univ_three, mul_comm]
      show (threePointRep e).coordinateFunction 3 φ ∈ _
      rw [this]
      refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
        (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have hT : ∀ j : Fin 3, tfun j ∈ (threePointRep e).affineReadings 3 := by
      intro j
      have h := coord_phi_rep e j l1
      rw [hl1e, one_smul] at h
      rw [← h]
      exact Submodule.subset_span (Or.inr (Submodule.subset_span ⟨phiAt j l1, rfl⟩))
    fin_cases k
    · exact Submodule.subset_span (Or.inl rfl)
    · exact hT 0
    · exact hT 1
    · exact hT 2

/-- The affine readings after the shift. -/
theorem affine_shifted_eq (f : ℝ → ℝ) (e u : E) (hind : LinearIndependent ℝ ![e, u]) :
    (threePointShifted f e u).affineReadings 3 = Submodule.span ℝ (Set.range (hullFamily f)) := by
  obtain ⟨l1, hl1e, hl1u⟩ := exists_functional e u hind 1 0
  obtain ⟨l2, hl2e, hl2u⟩ := exists_functional e u hind 0 1
  have hbase := affine_rep_eq f e u hind
  have hmono : Submodule.span ℝ (Set.range (hullFamily f ∘ Fin.castSucc)) ≤
      Submodule.span ℝ (Set.range (hullFamily f)) :=
    Submodule.span_mono (Set.range_comp_subset_range _ _)
  apply le_antisymm
  · unfold Representation.affineReadings
    refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
    · rw [Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨φ, rfl⟩
      show (threePointShifted f e u).coordinateFunction 3 φ ∈ _
      have h1 : (threePointShifted f e u).coordinateFunction 3 φ =
          (threePointRep e).coordinateFunction 3 φ + φ (sing 2 u) • gfun f := by
        funext ω
        rw [coord_shifted]
        simp [mul_comm]
      rw [h1]
      refine add_mem (hmono ?_) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩))
      rw [← hbase]
      exact Submodule.subset_span (Or.inr (Submodule.subset_span ⟨φ, rfl⟩))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have hT : ∀ j : Fin 3, tfun j ∈ (threePointShifted f e u).affineReadings 3 := by
      intro j
      have h := coord_phi_shifted f e u j l1
      rw [hl1e, one_smul] at h
      have h' : (if j = 2 then l1 u else 0) = 0 := by simp [hl1u]
      rw [h', zero_smul, add_zero] at h
      rw [← h]
      exact Submodule.subset_span (Or.inr (Submodule.subset_span ⟨phiAt j l1, rfl⟩))
    fin_cases k
    · exact Submodule.subset_span (Or.inl rfl)
    · exact hT 0
    · exact hT 1
    · exact hT 2
    · have h := coord_phi_shifted f e u 2 l2
      rw [hl2e, zero_smul, zero_add, if_pos rfl, hl2u, one_smul] at h
      show gfun f ∈ _
      rw [← h]
      exact Submodule.subset_span (Or.inr (Submodule.subset_span ⟨phiAt 2 l2, rfl⟩))

end Hull

end

end LTIntRelease.LTInt.Ch3
