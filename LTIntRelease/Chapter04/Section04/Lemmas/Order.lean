/- Helper lemmas for Theorem 373 (items 1-4 and 8) and Theorem 379 (item 2). -/
import LTIntRelease.Chapter04.Section04.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module

section Order

variable {ι : Type*} {X : ι → Type*} (D : Set (∀ i, X i))

theorem coordSpace_le_orderSpace {S : Finset ι} {k : ℤ} (h : (S.card : ℤ) ≤ k) :
    coordSpace D S ≤ orderSpace D k := by
  unfold orderSpace
  exact le_iSup₂ (f := fun (S : Finset ι) (_ : (S.card : ℤ) ≤ k) => coordSpace D S) S h

theorem orderSpace_mono : Monotone (orderSpace D) := by
  intro k l hkl
  unfold orderSpace
  exact iSup₂_le fun S hS =>
    le_iSup₂ (f := fun (S : Finset ι) (_ : (S.card : ℤ) ≤ l) => coordSpace D S) S (hS.trans hkl)

theorem coordSpace_mono {S T : Finset ι} (h : S ⊆ T) : coordSpace D S ≤ coordSpace D T := by
  intro f hf x y hxy
  exact hf x y (fun i hi => hxy i (h hi))

open Classical in
theorem coordSpace_mul {S T : Finset ι} {f g : D → ℝ} (hf : f ∈ coordSpace D S)
    (hg : g ∈ coordSpace D T) : f * g ∈ coordSpace D (S ∪ T) := by
  intro x y hxy
  have h1 := hf x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
  have h2 := hg x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
  simp only [Pi.mul_apply, h1, h2]

open Classical in
theorem orderSpace_mul_core (r k l : ℕ)
    (hr : ∀ S T : Finset ι, S.card ≤ k → T.card ≤ l → (S ∪ T).card ≤ r) {f g : D → ℝ}
    (hf : f ∈ orderSpace D k) (hg : g ∈ orderSpace D l) :
    f * g ∈ orderSpace D (r : ℤ) := by
  set target := orderSpace D (r : ℤ) with htarget
  have hA : ∀ {S T : Finset ι}, (S.card : ℤ) ≤ k → (T.card : ℤ) ≤ l →
      ∀ {f g : D → ℝ}, f ∈ coordSpace D S → g ∈ coordSpace D T → f * g ∈ target := by
    intro S T hS hT f g hf hg
    refine coordSpace_le_orderSpace D ?_ (coordSpace_mul D hf hg)
    exact_mod_cast hr S T (by exact_mod_cast hS) (by exact_mod_cast hT)
  have hB : ∀ {S : Finset ι} {f : D → ℝ}, (S.card : ℤ) ≤ k → f ∈ coordSpace D S →
      ∀ {g : D → ℝ}, g ∈ orderSpace D l → f * g ∈ target := by
    intro S f hS hf g hg
    have hle : orderSpace D l ≤ target.comap (LinearMap.mulLeft ℝ f) := by
      unfold orderSpace
      refine iSup₂_le fun T hT => ?_
      intro g' hg'
      exact hA hS hT hf hg'
    exact hle hg
  have hle : orderSpace D k ≤ target.comap (LinearMap.mulRight ℝ g) := by
    unfold orderSpace
    refine iSup₂_le fun S hS => ?_
    intro f' hf'
    exact hB hS hf' hg
  exact hle hf

/-- Item 1 of Theorem 373: the filtration is multiplicative. -/
theorem orderSpace_mul (n : ℕ) (hn : ∀ S : Finset ι, S.card ≤ n) (k l : ℕ) {f g : D → ℝ}
    (hf : f ∈ orderSpace D k) (hg : g ∈ orderSpace D l) :
    f * g ∈ orderSpace D ((min n (k + l) : ℕ) : ℤ) := by
  classical
  refine orderSpace_mul_core D _ k l (fun S T hS hT => ?_) hf hg
  exact le_min (hn _) ((Finset.card_union_le S T).trans (by omega))

/-- Without a bound on the number of coordinates: the order is at most `k + l`. -/
theorem orderSpace_mul_add (k l : ℕ) {f g : D → ℝ}
    (hf : f ∈ orderSpace D k) (hg : g ∈ orderSpace D l) :
    f * g ∈ orderSpace D ((k + l : ℕ) : ℤ) := by
  classical
  refine orderSpace_mul_core D _ k l (fun S T hS hT => ?_) hf hg
  exact (Finset.card_union_le S T).trans (by omega)

theorem orderSpace_card [Fintype ι] : orderSpace D (Fintype.card ι : ℤ) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine coordSpace_le_orderSpace D (S := Finset.univ) (by simp) ?_
  intro x y hxy
  have : x = y := Subtype.ext (funext fun i => hxy i (Finset.mem_univ i))
  rw [this]

variable (U W : Submodule ℝ (D → ℝ))

theorem relativeOrder_mono : Monotone (relativeOrder D U W) := by
  intro k l hkl
  unfold relativeOrder
  exact Submodule.map_mono (inf_le_inf_left W (sup_le_sup_left (orderSpace_mono D hkl) U))

theorem relativeOrder_card [Fintype ι] :
    relativeOrder D U W (Fintype.card ι) = W.map U.mkQ := by
  unfold relativeOrder
  rw [orderSpace_card, sup_top_eq, inf_top_eq]

/-- A class lies in `B_{≤k}` iff it has a representative of order at most `k` in `W`. -/
theorem mem_relativeOrder (hUW : U ≤ W) (k : ℤ) (b : (D → ℝ) ⧸ U) :
    b ∈ relativeOrder D U W k ↔ ∃ f ∈ orderSpace D k, f ∈ W ∧ U.mkQ f = b := by
  constructor
  · rintro ⟨w, ⟨hwW, hw⟩, rfl⟩
    obtain ⟨u, hu, f, hf, rfl⟩ := Submodule.mem_sup.1 hw
    refine ⟨f, hf, ?_, ?_⟩
    · have h1 : f = (u + f) - u := by abel
      rw [h1]
      exact W.sub_mem hwW (hUW hu)
    · have h0 : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).2 hu
      rw [map_add, h0, zero_add]
  · rintro ⟨f, hf, hfW, rfl⟩
    exact ⟨f, ⟨hfW, Submodule.mem_sup_right hf⟩, rfl⟩

/-- Item 3 of Theorem 373. -/
theorem relativeOrder_graded_nonzero (hUW : U ≤ W) (k : ℤ) (x : gradedOrder D U W k)
    (hx : x ≠ 0) :
    ∃ b : relativeOrder D U W k, Submodule.mkQ _ b = x ∧
      ∀ b' : relativeOrder D U W k, Submodule.mkQ _ b' = x →
        (∃ f ∈ orderSpace D k, U.mkQ f = (b' : (D → ℝ) ⧸ U)) ∧
        ¬ ∃ f ∈ orderSpace D (k - 1), U.mkQ f = (b' : (D → ℝ) ⧸ U) := by
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ x
  refine ⟨b, hb, fun b' hb' => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, -, hfb⟩ := (mem_relativeOrder D U W hUW k _).1 b'.2
    exact ⟨f, hf, hfb⟩
  · rintro ⟨f, hf, hfb⟩
    obtain ⟨f0, hf0, hf0W, hf0b⟩ := (mem_relativeOrder D U W hUW k _).1 b'.2
    have hfW : f ∈ W := by
      have h1 : U.mkQ (f - f0) = 0 := by rw [map_sub, hfb, hf0b, sub_self]
      have hU : f - f0 ∈ U := (Submodule.Quotient.mk_eq_zero U).1 h1
      have h2 : f = (f - f0) + f0 := by abel
      rw [h2]
      exact W.add_mem (hUW hU) hf0W
    have hmem : (b' : (D → ℝ) ⧸ U) ∈ relativeOrder D U W (k - 1) :=
      (mem_relativeOrder D U W hUW (k - 1) _).2 ⟨f, hf, hfW, hfb⟩
    apply hx
    rw [← hb']
    exact (Submodule.Quotient.mk_eq_zero _).2 hmem

/-- Item 4 of Theorem 373. -/
theorem relativeOrder_graded_finrank (hfd : FiniteDimensional ℝ (D → ℝ)) (k : ℤ) :
    (finrank ℝ (gradedOrder D U W k) : ℤ) =
      finrank ℝ (relativeOrder D U W k) - finrank ℝ (relativeOrder D U W (k - 1)) := by
  have hle : relativeOrder D U W (k - 1) ≤ relativeOrder D U W k :=
    relativeOrder_mono D U W (by omega)
  have h1 := Submodule.finrank_quotient_add_finrank
    ((relativeOrder D U W (k - 1)).comap (relativeOrder D U W k).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  change (finrank ℝ (↥(relativeOrder D U W k) ⧸
    (relativeOrder D U W (k - 1)).comap (relativeOrder D U W k).subtype) : ℤ) = _
  omega

/-- Item 8 of Theorem 373. -/
theorem relativeOrder_transition (U₁ W₁ U₂ W₂ : Submodule ℝ (D → ℝ)) (h1 : U₁ ≤ W₁)
    (h2 : U₂ ≤ W₂) (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂) (k : ℤ) (b : ↥(W₁.map U₁.mkQ))
    (hb : (b : (D → ℝ) ⧸ U₁) ∈ relativeOrder D U₁ W₁ k) :
    ((P03.relativeFlag_transition U₁ W₁ U₂ W₂ hU hW b : ↥(W₂.map U₂.mkQ)) :
      (D → ℝ) ⧸ U₂) ∈ relativeOrder D U₂ W₂ k := by
  obtain ⟨f, hf, hfW, hfb⟩ := (mem_relativeOrder D U₁ W₁ h1 k _).1 hb
  have hbeq : b = ⟨U₁.mkQ f, ⟨f, hfW, rfl⟩⟩ := Subtype.ext hfb.symm
  rw [hbeq, P03.relativeFlag_transition_apply U₁ W₁ U₂ W₂ hU hW f hfW]
  exact (mem_relativeOrder D U₂ W₂ h2 k _).2 ⟨f, hf, hW hfW, rfl⟩

end Order

end
end LTIntRelease.LTInt.Ch4
