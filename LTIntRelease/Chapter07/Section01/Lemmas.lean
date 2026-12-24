/- Chapter 7, Section 7.1: auxiliary lemmas (the continuation law of a live state; the pseudoinverse on a subspace). -/
import LTIntRelease.Chapter07.Section01.Definitions
import LTIntRelease.Chapter02.Section11.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset
noncomputable section
universe u v

namespace LiveModel
variable {A : Type u} {State : Type v} [Fintype A] (M : LiveModel A State)

theorem wordLaw_append (u w : List A) : ∀ z, M.wordLaw z (u ++ w) = M.wordLaw z u * M.wordLaw (M.run z u) w := by
  induction u with
  | nil => exact fun z => (one_mul _).symm
  | cons a u ih =>
    intro z
    show M.read z a * M.wordLaw (M.step z a) (u ++ w) =
      M.read z a * M.wordLaw (M.step z a) u * M.wordLaw (M.run (M.step z a) u) w
    rw [ih, mul_assoc]

/-- The law of the live state is the law of the text. -/
theorem wordLaw_state (w : List A) : ∀ p, M.wordLaw (M.state p) w = textLaw M.law p w := by
  induction w with
  | nil => exact fun _ => rfl
  | cons a w ih =>
    intro p
    show M.read (M.state p) a * M.wordLaw (M.step (M.state p) a) w = M.law p a * textLaw M.law (p ++ [a]) w
    rw [← ih, M.law_eq, M.state_append]

/-- The admissible completions have the total mass one. -/
theorem total_mass [DecidableEq A] (eos : A) (h : ℕ) : ∀ z, ∑ v ∈ completions eos h, M.wordLaw z v = 1 := by
  induction h with
  | zero =>
    intro z
    show ∑ v ∈ ({[]} : Finset (List A)), M.wordLaw z v = 1
    rw [sum_singleton]
    rfl
  | succ h ih =>
    intro z
    have hno : [eos] ∉ ((univ.erase eos) ×ˢ completions eos h).image fun p : A × List A => p.1 :: p.2 := by
      intro hm
      obtain ⟨p, hp, e⟩ := mem_image.1 hm
      exact (mem_erase.1 (mem_product.1 hp).1).1 (List.cons.inj e).1
    show ∑ v ∈ insert [eos] (((univ.erase eos) ×ˢ completions eos h).image fun p : A × List A => p.1 :: p.2),
      M.wordLaw z v = 1
    rw [sum_insert hno, sum_image fun x _ y _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2, sum_product]
    have h1 : ∀ a, ∑ v ∈ completions eos h, M.wordLaw z (a :: v) = M.read z a := fun a => by
      show ∑ v ∈ completions eos h, M.read z a * M.wordLaw (M.step z a) v = M.read z a
      rw [← mul_sum, ih, mul_one]
    have h2 : M.wordLaw z [eos] = M.read z eos := mul_one _
    rw [h2]
    show M.read z eos + ∑ a ∈ univ.erase eos, ∑ v ∈ completions eos h, M.wordLaw z (a :: v) = 1
    rw [sum_congr rfl fun a _ => h1 a]
    exact (add_sum_erase univ (M.read z) (mem_univ eos)).trans (M.read_sum z)

theorem firstMass_eq [DecidableEq A] (eos : A) (h : ℕ) (z : State) (a : A) :
    M.firstMass eos h z a = M.read z a := by
  show ∑ v ∈ completions eos h, M.read z a * M.wordLaw (M.step z a) v = M.read z a
  rw [← mul_sum, M.total_mass, mul_one]

end LiveModel

section Reconstruction
open Ch2
variable {𝒮 : Type u} {ι : Type v} [Fintype 𝒮] [Fintype ι] {m : ℕ}

/-- For a lower singular bound `σ > 0` on `V` the pseudoinverse exists, is unique, is bounded by `σ⁻¹` and inverts the
observation on `V`; for `V = 0` it is zero. -/
theorem pseudoinverse_facts (ν : ι → ℝ) (hν : ∀ c, 0 < ν c) (K : ι → Matrix (Fin m) 𝒮 ℝ)
    (V : Submodule ℝ (𝒮 → ℝ)) {σ : ℝ} (hσ : 0 < σ) (hV : ∀ v ∈ V, σ * eucl v ≤ wnorm ν (kmap K v)) :
    (∃! P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ), IsMoorePenrose ν K V P) ∧
    ∀ P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ), IsMoorePenrose ν K V P →
      (∀ z, eucl (P z) ≤ σ⁻¹ * wnorm ν z) ∧ ∀ v ∈ V, P (kmap K v) = v := by
  by_cases hb : V = ⊥
  · have h0 : ∀ v ∈ V, v = 0 := fun v hv => by
      rw [hb] at hv
      exact (Submodule.mem_bot ℝ).1 hv
    have hk : kmap K (0 : 𝒮 → ℝ) = 0 := by
      have := kmap_sub K (0 : 𝒮 → ℝ) 0
      rwa [sub_self, sub_self] at this
    refine ⟨⟨0, ⟨fun z => V.zero_mem, fun v hv => ?_, fun z => rfl, fun z w => ?_, fun v _ v' _ => ?_⟩,
      fun P hP => LinearMap.ext fun z => h0 _ (hP.1 z)⟩, fun P hP => ⟨fun z => ?_, fun v hv => ?_⟩⟩
    · rw [h0 v hv]
      rfl
    · show winner ν (kmap K 0) w = winner ν z (kmap K 0)
      rw [hk]
      simp [winner]
    · show einner 0 v' = einner v 0
      simp [einner]
    · rw [h0 _ (hP.1 z)]
      have h1 : eucl (0 : 𝒮 → ℝ) = 0 := by simp [eucl]
      rw [h1]
      exact mul_nonneg (inv_pos.2 hσ).le (wnorm_nonneg _ _)
    · rw [h0 _ (hP.1 _), h0 v hv]
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hpos : 0 < eucl v := lt_of_le_of_ne (eucl_nonneg v) fun h => hv0 (eucl_eq_zero h.symm)
    have hle : σ ≤ smin ν K V := by
      refine le_csInf ⟨_, (eucl v)⁻¹ • v, V.smul_mem _ hv, ?_, rfl⟩ ?_
      · rw [eucl_smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
      · rintro t ⟨w, hw, h1, rfl⟩
        have h2 := hV w hw
        rwa [h1, mul_one] at h2
    have hs : 0 < smin ν K V := hσ.trans_le hle
    refine ⟨exists_unique_moorePenrose ν hν K V hs, fun P hP => ⟨fun z => ?_, fun v hv => P_left_inv ν K V hs P hP hv⟩⟩
    refine (eucl_P_le ν hν K V hs P hP z).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ hle) (wnorm_nonneg _ _)

end Reconstruction
end
end LTIntRelease.LTInt.Ch7
