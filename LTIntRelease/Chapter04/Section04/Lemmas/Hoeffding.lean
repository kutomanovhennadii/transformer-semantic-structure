/- Helper lemmas for item 7 of Theorem 373 and item 1 of Theorem 379: the averaging operators
over the coordinates of a complete finite product. -/
import LTIntRelease.Chapter04.Section04.Lemmas.Order

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module

namespace Hoeffding

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

set_option quotPrecheck false
local notation "𝕏" => (↥(Set.univ : Set (∀ i, X i)))

/-- Replace the coordinate `i` of a point of the complete product. -/
def upd (x : 𝕏) (i : ι) (a : X i) : 𝕏 :=
  ⟨Function.update (x : ∀ i, X i) i a, Set.mem_univ _⟩

theorem upd_upd_same (x : 𝕏) (i : ι) (a b : X i) : upd (upd x i a) i b = upd x i b :=
  Subtype.ext (by simp [upd])

theorem upd_upd_comm {i j : ι} (h : i ≠ j) (x : 𝕏) (a : X i) (b : X j) :
    upd (upd x i a) j b = upd (upd x j b) i a :=
  Subtype.ext (Function.update_comm h a b (x : ∀ i, X i))

/-- The function `f` does not depend on the coordinate `i`. -/
def Indep (i : ι) (f : 𝕏 → ℝ) : Prop := ∀ (x : 𝕏) (a : X i), f (upd x i a) = f x

variable (w : ∀ i, X i → ℝ)

theorem weightedMean_apply (i : ι) (f : 𝕏 → ℝ) (x : 𝕏) :
    weightedMean w i f x = ∑ a, w i a * f (upd x i a) := by
  simp [weightedMean, upd]

/-- The normalized weighted mean in the coordinate `i`. -/
def avg (i : ι) : (𝕏 → ℝ) →ₗ[ℝ] (𝕏 → ℝ) := (∑ a, w i a)⁻¹ • weightedMean w i

theorem avg_apply (i : ι) (f : 𝕏 → ℝ) (x : 𝕏) :
    avg w i f x = (∑ a, w i a)⁻¹ * ∑ a, w i a * f (upd x i a) := by
  simp [avg, weightedMean_apply]

theorem mean_pos (hw : ∀ i a, 0 < w i a) (i : ι) (x : 𝕏) : 0 < ∑ a, w i a :=
  Finset.sum_pos (fun a _ => hw i a) ⟨(x : ∀ i, X i) i, Finset.mem_univ _⟩

theorem avg_indep (i : ι) (f : 𝕏 → ℝ) : Indep i (avg w i f) := by
  intro x a
  simp only [avg_apply, upd_upd_same]

theorem avg_idem (hw : ∀ i a, 0 < w i a) (i : ι) (f : 𝕏 → ℝ) :
    avg w i (avg w i f) = avg w i f := by
  funext x
  have hm := (mean_pos w hw i x).ne'
  rw [avg_apply w i (avg w i f) x]
  simp only [avg_indep w i f x]
  rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

theorem avg_of_indep (hw : ∀ i a, 0 < w i a) (i : ι) (f : 𝕏 → ℝ) (hf : Indep i f) :
    avg w i f = f := by
  funext x
  have hm := (mean_pos w hw i x).ne'
  rw [avg_apply]
  simp only [hf x]
  rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

theorem avg_comm {i j : ι} (h : i ≠ j) (f : 𝕏 → ℝ) :
    avg w i (avg w j f) = avg w j (avg w i f) := by
  funext x
  have key : ∀ (a : X i) (b : X j),
      f (upd (upd x i a) j b) = f (upd (upd x j b) i a) := fun a b => by
    rw [upd_upd_comm h]
  simp only [avg_apply, Finset.mul_sum, key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem avg_pres_indep {i j : ι} (hij : j ≠ i) (f : 𝕏 → ℝ) (hf : Indep j f) :
    Indep j (avg w i f) := by
  intro x a
  rw [avg_apply, avg_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [upd_upd_comm hij x a b, hf (upd x i b) a]

theorem avg_eq_zero_iff (hw : ∀ i a, 0 < w i a) (i : ι) (f : 𝕏 → ℝ) :
    avg w i f = 0 ↔ f ∈ LinearMap.ker (weightedMean w i) := by
  constructor
  · intro h
    show weightedMean w i f = 0
    funext x
    have hm := (mean_pos w hw i x).ne'
    have h1 := congrFun h x
    rw [avg_apply, ← weightedMean_apply w i f x, Pi.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hm)
  · intro h
    funext x
    have h' : weightedMean w i f x = 0 := congrFun (show weightedMean w i f = 0 from h) x
    rw [avg_apply, ← weightedMean_apply w i f x, h']
    simp

theorem indep_of_mem {S : Finset ι} {f : 𝕏 → ℝ}
    (hf : f ∈ coordSpace (Set.univ : Set (∀ i, X i)) S) {i : ι} (hi : i ∉ S) : Indep i f := by
  intro x a
  refine hf (upd x i a) x ?_
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [upd, Function.update_of_ne hji]

theorem mem_of_indep [Fintype ι] {S : Finset ι} {f : 𝕏 → ℝ} (hf : ∀ i, i ∉ S → Indep i f) :
    f ∈ coordSpace (Set.univ : Set (∀ i, X i)) S := by
  intro x y hxy
  have key : ∀ s : Finset ι, (∀ i ∈ s, i ∉ S) →
      f x = f ⟨fun j => if j ∈ s then (y : ∀ i, X i) j else (x : ∀ i, X i) j,
        Set.mem_univ _⟩ := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      have h0 : (⟨fun j => if j ∈ (∅ : Finset ι) then (y : ∀ i, X i) j
          else (x : ∀ i, X i) j, Set.mem_univ _⟩ : 𝕏) = x :=
        Subtype.ext (funext fun j => by simp)
      rw [h0]
    · intro a s ha ih hs
      have h1 := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have h2 : (⟨fun j => if j ∈ insert a s then (y : ∀ i, X i) j else (x : ∀ i, X i) j,
          Set.mem_univ _⟩ : 𝕏) =
          upd ⟨fun j => if j ∈ s then (y : ∀ i, X i) j else (x : ∀ i, X i) j,
            Set.mem_univ _⟩ a ((y : ∀ i, X i) a) := by
        apply Subtype.ext
        funext j
        by_cases hja : j = a
        · subst hja
          simp [upd]
        · simp [upd, Function.update_of_ne hja, hja]
      rw [h2, hf a (hs a (Finset.mem_insert_self a s)) _ _]
      exact h1
  have h3 := key (Finset.univ.filter (· ∉ S)) (by intro i hi; simpa using hi)
  rw [h3]
  congr 1
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ S
  · simp [hj, hxy j hj]
  · simp [hj]

/-- Every function in `F_S` with zero mean in the coordinates of `Z ⊆ S` is a sum of centered
components `H_J` with `Z ⊆ J ⊆ S`. -/
theorem hoeffding_dec [Fintype ι] (hw : ∀ i a, 0 < w i a) :
    ∀ (n : ℕ) (S Z : Finset ι), Z ⊆ S → (S \ Z).card = n →
      ∀ f ∈ coordSpace (Set.univ : Set (∀ i, X i)) S, (∀ z ∈ Z, avg w z f = 0) →
        f ∈ ⨆ (J : Finset ι) (_ : Z ≤ J ∧ J ≤ S), centeredComponent w J := by
  intro n
  induction n with
  | zero =>
    intro S Z hZS hcard f hf hz
    have hSZ : S = Z := by
      have h0 : S \ Z = ∅ := Finset.card_eq_zero.1 hcard
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h0) hZS
    refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem ⟨hZS, le_rfl⟩ ?_)
    refine Submodule.mem_inf.2 ⟨hf, ?_⟩
    simp only [Submodule.mem_iInf]
    intro i hi
    have hiZ : i ∈ Z := by rw [← hSZ]; exact hi
    exact (avg_eq_zero_iff w hw i f).1 (hz i hiZ)
  | succ n ih =>
    intro S Z hZS hcard f hf hz
    have hne : (S \ Z).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_sdiff] at hi
    obtain ⟨hiS, hiZ⟩ := hi
    have hS1 : ∀ j, j ∉ S.erase i → Indep j (avg w i f) := by
      intro j hj
      by_cases hji : j = i
      · rw [hji]
        exact avg_indep w i f
      · have hjS : j ∉ S := fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
        exact avg_pres_indep w hji f (indep_of_mem hf hjS)
    have hg1F : avg w i f ∈ coordSpace (Set.univ : Set (∀ i, X i)) (S.erase i) :=
      mem_of_indep hS1
    have hg1z : ∀ z ∈ Z, avg w z (avg w i f) = 0 := by
      intro z hzZ
      have hzi : z ≠ i := fun h => hiZ (h ▸ hzZ)
      rw [avg_comm w hzi f, hz z hzZ, map_zero]
    have hZe : Z ⊆ S.erase i := fun z hzZ =>
      Finset.mem_erase.2 ⟨fun h => hiZ (h ▸ hzZ), hZS hzZ⟩
    have hcard1 : ((S.erase i) \ Z).card = n := by
      have h1 : (S.erase i) \ Z = (S \ Z).erase i := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hiS, hiZ⟩)]
      omega
    have hA := ih (S.erase i) Z hZe hcard1 _ hg1F hg1z
    have hg2F : f - avg w i f ∈ coordSpace (Set.univ : Set (∀ i, X i)) S :=
      Submodule.sub_mem _ hf (coordSpace_mono _ (Finset.erase_subset i S) hg1F)
    have hg2z : ∀ z ∈ insert i Z, avg w z (f - avg w i f) = 0 := by
      intro z hz'
      rw [map_sub]
      rcases Finset.mem_insert.1 hz' with hzi | hzZ
      · rw [hzi, avg_idem w hw i f]
        exact sub_self _
      · rw [hz z hzZ, hg1z z hzZ, sub_zero]
    have hZ' : insert i Z ⊆ S := Finset.insert_subset hiS hZS
    have hcard2 : (S \ insert i Z).card = n := by
      have h1 : S \ insert i Z = (S \ Z).erase i := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hiS, hiZ⟩)]
      omega
    have hB := ih S (insert i Z) hZ' hcard2 _ hg2F hg2z
    have hmono : ∀ (Z₁ S₁ : Finset ι), Z ≤ Z₁ → S₁ ≤ S →
        (⨆ (J : Finset ι) (_ : Z₁ ≤ J ∧ J ≤ S₁), centeredComponent w J) ≤
          ⨆ (J : Finset ι) (_ : Z ≤ J ∧ J ≤ S), centeredComponent w J := by
      intro Z₁ S₁ h1 h2
      refine iSup₂_le fun J hJ => ?_
      exact le_iSup₂ (f := fun (J : Finset ι) (_ : Z ≤ J ∧ J ≤ S) => centeredComponent w J) J
        ⟨h1.trans hJ.1, hJ.2.trans h2⟩
    have h3 := Submodule.add_mem _
      (hmono Z (S.erase i) le_rfl (Finset.erase_subset i S) hA)
      (hmono (insert i Z) S (Finset.subset_insert i Z) le_rfl hB)
    have e : avg w i f + (f - avg w i f) = f := by abel
    rw [e] at h3
    exact h3

/-- Averaging over the coordinates of a list. -/
def avgList : List ι → ((𝕏 → ℝ) →ₗ[ℝ] (𝕏 → ℝ))
  | [] => LinearMap.id
  | i :: L => avg w i ∘ₗ avgList L

theorem avgList_indep_mem : ∀ (L : List ι) (j : ι), j ∈ L → ∀ f : 𝕏 → ℝ,
    Indep j (avgList w L f)
  | [], j, h, f => by simp at h
  | i :: L, j, h, f => by
    by_cases hji : j = i
    · show Indep j (avg w i (avgList w L f))
      rw [hji]
      exact avg_indep w i _
    · have hj : j ∈ L := by simpa [hji] using h
      exact avg_pres_indep w hji _ (avgList_indep_mem L j hj f)

theorem avgList_indep_notMem : ∀ (L : List ι) (j : ι), j ∉ L → ∀ f : 𝕏 → ℝ, Indep j f →
    Indep j (avgList w L f)
  | [], j, h, f, hf => hf
  | i :: L, j, h, f, hf => by
    have hj : j ≠ i ∧ j ∉ L := by simpa using h
    exact avg_pres_indep w hj.1 _ (avgList_indep_notMem L j hj.2 f hf)

theorem avgList_of_indep (hw : ∀ i a, 0 < w i a) : ∀ (L : List ι) (f : 𝕏 → ℝ),
    (∀ i ∈ L, Indep i f) → avgList w L f = f
  | [], f, _ => rfl
  | i :: L, f, hf => by
    show avg w i (avgList w L f) = f
    rw [avgList_of_indep hw L f (fun j hj => hf j (List.mem_cons_of_mem _ hj)),
      avg_of_indep w hw i f (hf i (by simp))]

theorem avgList_mem_inter [Fintype ι] {S S' : Finset ι} {g : 𝕏 → ℝ}
    (hg : g ∈ coordSpace (Set.univ : Set (∀ i, X i)) S') :
    avgList w (Finset.univ \ S).toList g ∈ coordSpace (Set.univ : Set (∀ i, X i)) (S ∩ S') := by
  refine mem_of_indep fun j hj => ?_
  by_cases hjS : j ∈ S
  · have hjS' : j ∉ S' := fun h => hj (Finset.mem_inter.2 ⟨hjS, h⟩)
    refine avgList_indep_notMem w _ j ?_ g (indep_of_mem hg hjS')
    simp [hjS]
  · refine avgList_indep_mem w _ j ?_ g
    simp [hjS]

theorem avgList_self [Fintype ι] (hw : ∀ i a, 0 < w i a) {S : Finset ι} {f : 𝕏 → ℝ}
    (hf : f ∈ coordSpace (Set.univ : Set (∀ i, X i)) S) :
    avgList w (Finset.univ \ S).toList f = f := by
  refine avgList_of_indep w hw _ f fun i hi => indep_of_mem hf ?_
  simpa using hi

theorem avg_mul_indep {z : ι} {g : 𝕏 → ℝ} (hg : Indep z g) (f : 𝕏 → ℝ) :
    avg w z (f * g) = avg w z f * g := by
  funext x
  simp only [avg_apply, Pi.mul_apply, hg x]
  have h1 : ∑ a, w z a * (f (upd x z a) * g x) = (∑ a, w z a * f (upd x z a)) * g x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  ring

/-- Item 1 of Theorem 379: the product of two centered components. -/
theorem centered_mul [Fintype ι] (hw : ∀ i a, 0 < w i a) (S T : Finset ι)
    {f g : 𝕏 → ℝ} (hf : f ∈ centeredComponent w S) (hg : g ∈ centeredComponent w T) :
    f * g ∈ ⨆ (J : Finset ι) (_ : symmDiff S T ≤ J ∧ J ≤ S ∪ T), centeredComponent w J := by
  obtain ⟨hfS, hfk⟩ := Submodule.mem_inf.1 hf
  obtain ⟨hgT, hgk⟩ := Submodule.mem_inf.1 hg
  simp only [Submodule.mem_iInf] at hfk hgk
  have hmul : f * g ∈ coordSpace (Set.univ : Set (∀ i, X i)) (S ∪ T) := by
    intro x y hxy
    have h1 := hfS x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
    have h2 := hgT x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
    simp only [Pi.mul_apply, h1, h2]
  refine hoeffding_dec w hw _ (S ∪ T) (symmDiff S T) ?_ rfl _ hmul ?_
  · intro z hz
    rcases Finset.mem_symmDiff.1 hz with h | h
    · exact Finset.mem_union_left _ h.1
    · exact Finset.mem_union_right _ h.1
  · intro z hz
    rcases Finset.mem_symmDiff.1 hz with h | h
    · rw [avg_mul_indep w (indep_of_mem hgT h.2) f]
      have : avg w z f = 0 := (avg_eq_zero_iff w hw z f).2 (hfk z h.1)
      rw [this, zero_mul]
    · rw [mul_comm, avg_mul_indep w (indep_of_mem hfS h.2) g]
      have : avg w z g = 0 := (avg_eq_zero_iff w hw z g).2 (hgk z h.1)
      rw [this, zero_mul]

/-- Two surjections with the same kernel give an isomorphism that commutes with them. -/
theorem exists_equiv_comp {R M N P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] (π : M →ₗ[R] N) (Φ : M →ₗ[R] P)
    (hπ : Function.Surjective π) (hΦ : Function.Surjective Φ)
    (h : LinearMap.ker π = LinearMap.ker Φ) : ∃ e : N ≃ₗ[R] P, ∀ m, e (π m) = Φ m := by
  refine ⟨(LinearMap.quotKerEquivOfSurjective π hπ).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (LinearMap.quotKerEquivOfSurjective Φ hΦ)),
    fun m => ?_⟩
  have h1 : (LinearMap.quotKerEquivOfSurjective π hπ).symm (π m) =
      Submodule.Quotient.mk m := by
    rw [LinearEquiv.symm_apply_eq]
    simp [LinearMap.quotKerEquivOfSurjective]
  show LinearMap.quotKerEquivOfSurjective Φ hΦ (Submodule.quotEquivOfEq _ _ h
    ((LinearMap.quotKerEquivOfSurjective π hπ).symm (π m))) = Φ m
  rw [h1]
  rfl

section Graded

variable [Fintype ι]

local notation "𝔽" => coordSpace (Set.univ : Set (∀ i, X i))
local notation "𝔒" => orderSpace (Set.univ : Set (∀ i, X i))

theorem sub_le_lower (S : Finset ι) (k : ℕ) (hS : S.card = k) :
    (⨆ (T : Finset ι) (_ : T ⊂ S), 𝔽 T) ≤ 𝔒 ((k : ℤ) - 1) := by
  refine iSup₂_le fun T hT => coordSpace_le_orderSpace _ ?_
  have := Finset.card_lt_card hT
  omega

theorem sum_mem_lower (hw : ∀ i a, 0 < w i a) (k : ℕ) (S0 : {S : Finset ι // S.card = k})
    (f : {S : Finset ι // S.card = k} → (𝕏 → ℝ)) (hf : ∀ S, f S ∈ 𝔽 S.1)
    (hg : ∑ S, f S ∈ 𝔒 ((k : ℤ) - 1)) :
    f S0 ∈ ⨆ (T : Finset ι) (_ : T ⊂ S0.1), 𝔽 T := by
  set R := avgList w (Finset.univ \ S0.1).toList with hR
  set N := ⨆ (T : Finset ι) (_ : T ⊂ S0.1), 𝔽 T with hN
  have hRf : ∀ S : {S : Finset ι // S.card = k}, S ≠ S0 → R (f S) ∈ N := by
    intro S hne
    have hmem : R (f S) ∈ 𝔽 (S0.1 ∩ S.1) := avgList_mem_inter w (hf S)
    have hss : S0.1 ∩ S.1 ⊂ S0.1 := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => hne ?_⟩
      have hsub : S0.1 ⊆ S.1 := h ▸ Finset.inter_subset_right
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, S0.2])).symm
    exact (le_iSup₂ (f := fun (T : Finset ι) (_ : T ⊂ S0.1) => 𝔽 T) _ hss) hmem
  have hRg : R (∑ S, f S) ∈ N := by
    have hle : 𝔒 ((k : ℤ) - 1) ≤ N.comap R := by
      unfold orderSpace
      refine iSup₂_le fun T hT g hgT => ?_
      have hmem : R g ∈ 𝔽 (S0.1 ∩ T) := avgList_mem_inter w hgT
      have hss : S0.1 ∩ T ⊂ S0.1 := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => ?_⟩
        have h1 : S0.1.card ≤ T.card := Finset.card_le_card (h ▸ Finset.inter_subset_right)
        have h2 := S0.2
        omega
      exact (le_iSup₂ (f := fun (T : Finset ι) (_ : T ⊂ S0.1) => 𝔽 T) _ hss) hmem
    exact hle hg
  have hself : R (f S0) = f S0 := avgList_self w hw (hf S0)
  have hsplit : R (f S0) + ∑ S ∈ Finset.univ.erase S0, R (f S) = ∑ S, R (f S) :=
    Finset.add_sum_erase Finset.univ (fun S => R (f S)) (Finset.mem_univ S0)
  have : f S0 = R (∑ S, f S) - ∑ S ∈ Finset.univ.erase S0, R (f S) := by
    rw [map_sum, ← hsplit, hself, add_sub_cancel_right]
  rw [this]
  refine N.sub_mem hRg (N.sum_mem fun S hS => hRf S (Finset.ne_of_mem_erase hS))

theorem graded_iso (k : ℕ) :
    ∃ e : (∀ S : {S : Finset ι // S.card = k},
            ↥(𝔽 S.1) ⧸ (⨆ (T : Finset ι) (_ : T ⊂ S.1), 𝔽 T).comap (𝔽 S.1).subtype) ≃ₗ[ℝ]
          (↥(𝔒 k) ⧸ (𝔒 ((k : ℤ) - 1)).comap (𝔒 k).subtype),
      ∀ f : ∀ S : {S : Finset ι // S.card = k}, ↥(𝔽 S.1),
        ∃ hf : ∑ S, (f S : 𝕏 → ℝ) ∈ 𝔒 k,
          e (fun S => Submodule.mkQ _ (f S)) = Submodule.mkQ _ ⟨_, hf⟩ := by
  let w : ∀ i, X i → ℝ := fun _ _ => 1
  let sumMap : (∀ S : {S : Finset ι // S.card = k}, ↥(𝔽 S.1)) →ₗ[ℝ] (𝕏 → ℝ) :=
    ∑ S : {S : Finset ι // S.card = k}, (𝔽 S.1).subtype ∘ₗ LinearMap.proj S
  have hsum : ∀ f, sumMap f = ∑ S, (f S : 𝕏 → ℝ) := fun f => by
    simp [sumMap, LinearMap.sum_apply]
  have hmem : ∀ f, sumMap f ∈ 𝔒 (k : ℤ) := fun f => by
    rw [hsum]
    refine Submodule.sum_mem _ fun S _ => ?_
    exact coordSpace_le_orderSpace _ (le_of_eq (by exact_mod_cast S.2)) (f S).2
  let Sg := LinearMap.codRestrict (𝔒 (k : ℤ)) sumMap hmem
  let Φ := (Submodule.mkQ ((𝔒 ((k : ℤ) - 1)).comap (𝔒 (k : ℤ)).subtype)) ∘ₗ Sg
  let π := LinearMap.pi (fun S : {S : Finset ι // S.card = k} =>
    (Submodule.mkQ ((⨆ (T : Finset ι) (_ : T ⊂ S.1), 𝔽 T).comap (𝔽 S.1).subtype)) ∘ₗ
      LinearMap.proj (R := ℝ) (φ := fun S : {S : Finset ι // S.card = k} => ↥(𝔽 S.1)) S)
  have hπ : Function.Surjective π := by
    intro q
    choose g hg using fun S => Submodule.mkQ_surjective _ (q S)
    exact ⟨g, funext fun S => by simp [π, hg S]⟩
  have hΦ : Function.Surjective Φ := by
    intro t
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ t
    let Z : Submodule ℝ (𝕏 → ℝ) :=
      { carrier := {z | ∃ f : ∀ S : {S : Finset ι // S.card = k}, ↥(𝔽 S.1),
          z - ∑ S, (f S : 𝕏 → ℝ) ∈ 𝔒 ((k : ℤ) - 1)}
        add_mem' := by
          rintro a b ⟨fa, ha⟩ ⟨fb, hb⟩
          refine ⟨fa + fb, ?_⟩
          have : a + b - ∑ S, ((fa + fb) S : 𝕏 → ℝ) =
              (a - ∑ S, (fa S : 𝕏 → ℝ)) + (b - ∑ S, (fb S : 𝕏 → ℝ)) := by
            simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
            abel
          rw [this]
          exact Submodule.add_mem _ ha hb
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨fa, ha⟩
          refine ⟨c • fa, ?_⟩
          have : c • a - ∑ S, ((c • fa) S : 𝕏 → ℝ) = c • (a - ∑ S, (fa S : 𝕏 → ℝ)) := by
            simp [Finset.smul_sum, smul_sub]
          rw [this]
          exact Submodule.smul_mem _ c ha }
    have hZ : 𝔒 (k : ℤ) ≤ Z := by
      unfold orderSpace
      refine iSup₂_le fun T hT g hg => ?_
      by_cases hTk : T.card = k
      · refine ⟨Pi.single ⟨T, hTk⟩ ⟨g, hg⟩, ?_⟩
        have : ∑ S : {S : Finset ι // S.card = k},
            ((Pi.single ⟨T, hTk⟩ (⟨g, hg⟩ : ↥(𝔽 T)) : ∀ S : {S : Finset ι // S.card = k},
              ↥(𝔽 S.1)) S : 𝕏 → ℝ) = g := by
          rw [Finset.sum_eq_single (⟨T, hTk⟩ : {S : Finset ι // S.card = k})]
          · simp
          · intro S _ hS
            rw [Pi.single_eq_of_ne hS]
            rfl
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [this, sub_self]
        exact Submodule.zero_mem _
      · refine ⟨0, ?_⟩
        have hlt : T.card ≤ k - 1 := by
          have : (T.card : ℤ) ≤ k := hT
          omega
        simp only [Pi.zero_apply, Submodule.coe_zero, Finset.sum_const_zero, sub_zero]
        exact coordSpace_le_orderSpace _ (by omega) hg
    obtain ⟨f, hf⟩ := hZ z.2
    refine ⟨f, ?_⟩
    show Submodule.mkQ _ (Sg f) = Submodule.mkQ _ z
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    show (Sg f - z : ↥(𝔒 (k : ℤ))) ∈ _
    have : ((Sg f - z : ↥(𝔒 (k : ℤ))) : 𝕏 → ℝ) = -(z - ∑ S, (f S : 𝕏 → ℝ)) := by
      simp [Sg, hsum]
    show ((Sg f - z : ↥(𝔒 (k : ℤ))) : 𝕏 → ℝ) ∈ 𝔒 ((k : ℤ) - 1)
    rw [this]
    exact Submodule.neg_mem _ hf
  have hker : LinearMap.ker π = LinearMap.ker Φ := by
    ext f
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      have hS : ∀ S : {S : Finset ι // S.card = k},
          (f S : 𝕏 → ℝ) ∈ ⨆ (T : Finset ι) (_ : T ⊂ S.1), 𝔽 T := by
        intro S
        have := congrFun h S
        simpa [π, Submodule.Quotient.mk_eq_zero] using this
      have hs : sumMap f ∈ 𝔒 ((k : ℤ) - 1) := by
        rw [hsum]
        exact Submodule.sum_mem _ fun S _ => sub_le_lower S.1 k S.2 (hS S)
      show Submodule.mkQ _ (Sg f) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hs
    · intro h
      have hs : sumMap f ∈ 𝔒 ((k : ℤ) - 1) := by
        have h' : Submodule.mkQ _ (Sg f) = 0 := h
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
        exact h'
      funext S
      have := sum_mem_lower w (fun i a => one_pos) k S (fun S => (f S : 𝕏 → ℝ))
        (fun S => (f S).2) (by rw [← hsum]; exact hs)
      show Submodule.mkQ _ (f S) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact this
  obtain ⟨e, he⟩ := exists_equiv_comp π Φ hπ hΦ hker
  refine ⟨e, fun f => ?_⟩
  refine ⟨by rw [← hsum]; exact hmem f, ?_⟩
  have h1 : (⟨∑ S, (f S : 𝕏 → ℝ), by rw [← hsum]; exact hmem f⟩ : ↥(𝔒 (k : ℤ))) = Sg f :=
    Subtype.ext (hsum f).symm
  rw [h1]
  exact he f

end Graded

end Hoeffding

end
end LTIntRelease.LTInt.Ch4
