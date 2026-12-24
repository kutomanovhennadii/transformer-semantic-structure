/- Helper lemmas for Theorem 376 (overlap and independent accessibility of coordinate supports). -/
import LTIntRelease.Chapter04.Section04.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module

section Support

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (Hs : κ → Submodule ℝ H) (hdec : DirectSum.IsInternal Hs)

theorem mem_pureSupport {U : Submodule ℝ H} {B : Submodule ℝ (H ⧸ U)} {S : κ} {x : H ⧸ U} :
    x ∈ pureSupport U Hs B S ↔ x ∈ B ∧ ∃ y ∈ Hs S, U.mkQ y = x := Iff.rfl

theorem decompProj_mem (S : κ) (x : H) : decompProj Hs hdec S x ∈ Hs S :=
  ((LinearEquiv.ofBijective (DirectSum.coeLinearMap Hs) hdec).symm x S).2

theorem decompProj_of_mem {S : κ} {x : H} (hx : x ∈ Hs S) : decompProj Hs hdec S x = x := by
  have := hdec.ofBijective_coeLinearMap_of_mem hx
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap Hs) hdec).symm x S : Hs S) : H) = x
  rw [this]

theorem decompProj_of_mem_ne {S T : κ} {x : H} (hx : x ∈ Hs T) (hne : T ≠ S) :
    decompProj Hs hdec S x = 0 := by
  have := hdec.ofBijective_coeLinearMap_of_mem_ne hne hx
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap Hs) hdec).symm x S : Hs S) : H) = 0
  rw [this]
  rfl

theorem sum_decompProj (x : H) : ∑ S, decompProj Hs hdec S x = x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap Hs) hdec with he
  have h1 : DirectSum.coeLinearMap Hs (e.symm x) = x := e.apply_symm_apply x
  have h2 := DirectSum.sum_univ_of (e.symm x)
  calc ∑ S, decompProj Hs hdec S x
      = DirectSum.coeLinearMap Hs
          (∑ S, DirectSum.of (fun i => Hs i) S (e.symm x S)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [DirectSum.coeLinearMap_of]
        rfl
    _ = x := by rw [h2]; exact h1

include hdec

/-- The components of a vanishing sum over a chosen set of indices vanish. -/
theorem support_indep (h : κ → H) (𝒮 : Finset κ) (hh : ∀ S ∈ 𝒮, h S ∈ Hs S)
    (hs : ∑ S ∈ 𝒮, h S = 0) : ∀ S ∈ 𝒮, h S = 0 := by
  intro T hT
  have h1 := congrArg (decompProj Hs hdec T) hs
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_eq_single T] at h1
  · rw [decompProj_of_mem Hs hdec (hh T hT)] at h1
    exact h1
  · intro S hS hST
    exact decompProj_of_mem_ne Hs hdec (hh S hS) hST
  · intro hn
    exact absurd hT hn

/-- Item 1 of Theorem 376. -/
theorem support_direct_iff (U : Submodule ℝ H) (𝒮 : Finset κ) :
    (∀ c : κ → H ⧸ U, (∀ S ∈ 𝒮, c S ∈ supportImage U Hs S) → ∑ S ∈ 𝒮, c S = 0 →
        ∀ S ∈ 𝒮, c S = 0) ↔
      U ⊓ (⨆ S ∈ 𝒮, Hs S) = ⨆ S ∈ 𝒮, (U ⊓ Hs S) := by
  constructor
  · intro hd
    apply le_antisymm
    · intro x hx
      obtain ⟨hxU, hxS⟩ := hx
      obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum Hs x).1 hxS
      have hz : ∑ S ∈ 𝒮, U.mkQ (μ S : H) = 0 := by
        rw [← map_sum, hμ]
        exact (Submodule.Quotient.mk_eq_zero U).2 hxU
      have h0 := hd (fun S => U.mkQ (μ S : H))
        (fun S _ => Submodule.mem_map_of_mem (μ S).2) hz
      rw [← hμ]
      refine Submodule.sum_mem _ fun S hS => ?_
      have : (μ S : H) ∈ U := (Submodule.Quotient.mk_eq_zero U).1 (h0 S hS)
      exact Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS ⟨this, (μ S).2⟩)
    · exact iSup₂_le fun S hS =>
        inf_le_inf_left U (le_iSup₂ (f := fun S (_ : S ∈ 𝒮) => Hs S) S hS)
  · intro hc c hcK hsum
    have hex : ∀ S ∈ 𝒮, ∃ y ∈ Hs S, U.mkQ y = c S := fun S hS => hcK S hS
    choose! y hyH hyc using hex
    have hsumU : ∑ S ∈ 𝒮, y S ∈ U := by
      have : U.mkQ (∑ S ∈ 𝒮, y S) = 0 := by
        rw [map_sum, ← hsum]
        exact Finset.sum_congr rfl fun S hS => hyc S hS
      exact (Submodule.Quotient.mk_eq_zero U).1 this
    have hmem : ∑ S ∈ 𝒮, y S ∈ ⨆ S ∈ 𝒮, Hs S :=
      Submodule.sum_mem _ fun S hS =>
        Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS (hyH S hS))
    have hm : ∑ S ∈ 𝒮, y S ∈ ⨆ S ∈ 𝒮, (U ⊓ Hs S) := by
      rw [← hc]
      exact ⟨hsumU, hmem⟩
    obtain ⟨ν, hν⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (fun S => U ⊓ Hs S) _).1 hm
    have hz : ∑ S ∈ 𝒮, (y S - (ν S : H)) = 0 := by
      rw [Finset.sum_sub_distrib, hν, sub_self]
    have h0 := support_indep Hs hdec (fun S => y S - ν S) 𝒮
      (fun S hS => Submodule.sub_mem _ (hyH S hS) (ν S).2.2) hz
    intro S hS
    have h1 : y S = ν S := sub_eq_zero.1 (h0 S hS)
    rw [← hyc S hS, h1]
    exact (Submodule.Quotient.mk_eq_zero U).2 (ν S).2.1

/-- Item 2 of Theorem 376. -/
theorem support_invariant_iff (U : Submodule ℝ H) :
    (U ⊓ (⨆ S ∈ (Finset.univ : Finset κ), Hs S) =
        ⨆ S ∈ (Finset.univ : Finset κ), (U ⊓ Hs S)) ↔
      ∀ S, ∀ u ∈ U, decompProj Hs hdec S u ∈ U := by
  constructor
  · intro hc S u hu
    have hmem : ∑ T, decompProj Hs hdec T u ∈ ⨆ S ∈ (Finset.univ : Finset κ), Hs S :=
      Submodule.sum_mem _ fun T _ => Submodule.mem_iSup_of_mem T
        (Submodule.mem_iSup_of_mem (Finset.mem_univ T) (decompProj_mem Hs hdec T u))
    rw [sum_decompProj] at hmem
    have hm : u ∈ ⨆ S ∈ (Finset.univ : Finset κ), (U ⊓ Hs S) := by
      rw [← hc]
      exact ⟨hu, hmem⟩
    obtain ⟨ν, hν⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (fun S => U ⊓ Hs S) u).1 hm
    have : decompProj Hs hdec S u = ν S := by
      rw [← hν, map_sum]
      rw [Finset.sum_eq_single S]
      · exact decompProj_of_mem Hs hdec (ν S).2.2
      · intro T _ hTS
        exact decompProj_of_mem_ne Hs hdec (ν T).2.2 hTS
      · intro h
        exact absurd (Finset.mem_univ S) h
    rw [this]
    exact (ν S).2.1
  · intro hinv
    apply le_antisymm
    · intro x hx
      obtain ⟨hxU, -⟩ := hx
      have : ∑ S, decompProj Hs hdec S x ∈ ⨆ S ∈ (Finset.univ : Finset κ), (U ⊓ Hs S) :=
        Submodule.sum_mem _ fun S _ => Submodule.mem_iSup_of_mem S
          (Submodule.mem_iSup_of_mem (Finset.mem_univ S)
            ⟨hinv S x hxU, decompProj_mem Hs hdec S x⟩)
      rwa [sum_decompProj] at this
    · exact iSup₂_le fun S hS =>
        inf_le_inf_left U (le_iSup₂ (f := fun S (_ : S ∈ (Finset.univ : Finset κ)) => Hs S) S hS)

/-- Item 3 of Theorem 376. -/
theorem support_induced (U : Submodule ℝ H) (B : Submodule ℝ (H ⧸ U))
    (hc : U ⊓ (⨆ S ∈ (Finset.univ : Finset κ), Hs S) =
        ⨆ S ∈ (Finset.univ : Finset κ), (U ⊓ Hs S)) :
    ∃ P : κ → (H ⧸ U) →ₗ[ℝ] (H ⧸ U),
      (∀ S x, P S (U.mkQ x) = U.mkQ (decompProj Hs hdec S x)) ∧
      ∀ P' : κ → (H ⧸ U) →ₗ[ℝ] (H ⧸ U),
        (∀ S x, P' S (U.mkQ x) = U.mkQ (decompProj Hs hdec S x)) →
        (B = ⨆ S, pureSupport U Hs B S ↔ ∀ S, ∀ b ∈ B, P' S b ∈ B) := by
  have hinv := (support_invariant_iff Hs hdec U).1 hc
  refine ⟨fun S => U.mapQ U (decompProj Hs hdec S) (fun u hu => hinv S u hu),
    fun S x => rfl, ?_⟩
  intro P' hP'
  constructor
  · intro hB S b hb
    have hle : (⨆ T, pureSupport U Hs B T) ≤ B.comap (P' S) := by
      refine iSup_le fun T => ?_
      intro b' hb'
      obtain ⟨hbB, y, hy, rfl⟩ := (mem_pureSupport Hs).1 hb'
      show P' S (U.mkQ y) ∈ B
      rw [hP']
      by_cases hTS : T = S
      · subst hTS
        rw [decompProj_of_mem Hs hdec hy]
        exact hbB
      · rw [decompProj_of_mem_ne Hs hdec hy hTS, map_zero]
        exact B.zero_mem
    have hb' : b ∈ ⨆ T, pureSupport U Hs B T := by
      rw [← hB]
      exact hb
    exact hle hb'
  · intro hst
    apply le_antisymm
    · intro b hb
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U b
      have hsum : (Submodule.Quotient.mk x : H ⧸ U) =
          ∑ S, P' S (Submodule.Quotient.mk x) := by
        have h1 : ∑ S, P' S (U.mkQ x) = U.mkQ (∑ S, decompProj Hs hdec S x) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun S _ => hP' S x
        rw [sum_decompProj] at h1
        exact h1.symm
      rw [hsum]
      refine Submodule.sum_mem _ fun S _ => Submodule.mem_iSup_of_mem S ?_
      exact (mem_pureSupport Hs).2 ⟨hst S _ hb,
        decompProj Hs hdec S x, decompProj_mem Hs hdec S x, (hP' S x).symm⟩
    · exact iSup_le fun S => inf_le_left

omit hdec

end Support

section Rank

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {α : Type*} [Fintype α] {q : ℕ}

/-- Item 4 of Theorem 376. -/
theorem support_span_finrank (L : Matrix α (Fin q) ℝ) (f : Fin q → M) (g : α → M)
    (hf : LinearIndependent ℝ f) (hg : ∀ a, g a = ∑ j, L a j • f j) :
    finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = L.rank := by
  let T : (Fin q → ℝ) →ₗ[ℝ] M :=
    ∑ j, (LinearMap.proj j : (Fin q → ℝ) →ₗ[ℝ] ℝ).smulRight (f j)
  have hT : ∀ c, T c = ∑ j, c j • f j := by
    intro c
    simp [T]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext j
    exact Fintype.linearIndependent_iff.1 hf c (by rw [← hT]; exact hc) j
  have hgT : g = T ∘ L.row := by
    funext a
    rw [hg a, Function.comp_apply, hT]
    rfl
  have hspan : Submodule.span ℝ (Set.range g) =
      (Submodule.span ℝ (Set.range L.row)).map T := by
    rw [Submodule.map_span, hgT, Set.range_comp]
  rw [hspan, ← (Submodule.equivMapOfInjective T hinj (Submodule.span ℝ (Set.range L.row))).finrank_eq]
  exact (Matrix.rank_eq_finrank_span_row L).symm

/-- Item 5 of Theorem 376. -/
theorem support_independent_iff (L : Matrix α (Fin q) ℝ) (f : Fin q → M) (g : α → M)
    (hf : LinearIndependent ℝ f) (hg : ∀ a, g a = ∑ j, L a j • f j) :
    (∀ j, f j ∈ Submodule.span ℝ (Set.range g)) ↔ L.rank = q := by
  have hle : Submodule.span ℝ (Set.range g) ≤ Submodule.span ℝ (Set.range f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [hg a]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfin : finrank ℝ ↥(Submodule.span ℝ (Set.range f)) = q := by
    simpa using finrank_span_eq_card hf
  have hrank := support_span_finrank L f g hf hg
  haveI : FiniteDimensional ℝ ↥(Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  constructor
  · intro h
    have h2 : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range g) :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
    have heq := le_antisymm hle h2
    rw [← hrank, heq, hfin]
  · intro h j
    have h3 : Submodule.span ℝ (Set.range g) = Submodule.span ℝ (Set.range f) :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hfin, h])
    rw [h3]
    exact Submodule.subset_span ⟨j, rfl⟩

end Rank

end
end LTIntRelease.LTInt.Ch4
