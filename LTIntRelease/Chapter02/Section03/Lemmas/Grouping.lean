/- Helper lemmas of Section 2.3 of the paper: groupings of relational blocks (Theorem 115,
item 3). -/
import LTIntRelease.Chapter02.Section03.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v w

variable {Var : Type u} (A : Var → Type v)

/-- One grouping preserves the relation of the system on the required outputs, if the set `J` of
variables onto which the internal join of the group is projected contains the required outputs and
the variables shared with the rest of the system. -/
theorem systemOut_groupSystem {ι : Type w} (B : ι → RelBlock A) (O : Set Var) (G : Set ι)
    (J : Set Var) (hJ : J ⊆ groupScope A B G) (hret : retainedScope A B O G ⊆ J) :
    systemOut A B O = systemOut A (groupSystem A B G J hJ) O := by
  classical
  ext y
  constructor
  · rintro ⟨x, hR, hC, hY⟩
    have hex : ∀ v : groupScope A B G, ∃ i, i ∈ G ∧ v.1 ∈ (B i).scope := fun v => v.2
    let i0 : groupScope A B G → ι := fun v => Classical.choose (hex v)
    have hi0 : ∀ v, i0 v ∈ G ∧ v.1 ∈ (B (i0 v)).scope := fun v => Classical.choose_spec (hex v)
    let w : P01.Assignment A (groupScope A B G) := fun v => x (i0 v) ⟨v.1, (hi0 v).2⟩
    have hw : ∀ i (hi : i ∈ G),
        P01.restrict A (show (B i).scope ⊆ groupScope A B G from fun _ hv => ⟨i, hi, hv⟩) w =
          x i := by
      intro i hi
      funext v
      exact hC (i0 ⟨v.1, ⟨i, hi, v.2⟩⟩) i v.1 (hi0 _).2 v.2
    have hz : P01.restrict A hJ w ∈ (groupedBlock A B G J hJ).rel :=
      ⟨w, fun i hi => by rw [hw i hi]; exact hR i, rfl⟩
    let x' : (j : Option {i // i ∉ G}) → P01.Assignment A ((groupSystem A B G J hJ j).scope) :=
      fun j => match j with
        | none => P01.restrict A hJ w
        | some i => x i.1
    refine ⟨x', ?_, ?_, ?_⟩
    · intro j
      cases j with
      | none => exact hz
      | some i => exact hR i.1
    · intro j j' v hj hj'
      cases j with
      | none =>
        cases j' with
        | none => rfl
        | some i' => exact hC _ i'.1 v (hi0 ⟨v, hJ hj⟩).2 hj'
      | some i =>
        cases j' with
        | none => exact (hC _ i.1 v (hi0 ⟨v, hJ hj'⟩).2 hj).symm
        | some i' => exact hC i.1 i'.1 v hj hj'
    · intro j v hj ho
      cases j with
      | none => exact hY _ v (hi0 ⟨v, hJ hj⟩).2 ho
      | some i => exact hY i.1 v hj ho
  · rintro ⟨x', hR', hC', hY'⟩
    obtain ⟨w, hwJ, hwz⟩ := hR' none
    let x : ∀ i, P01.Assignment A ((fun j => (B j).scope) i) := fun i =>
      if hi : i ∈ G then
        P01.restrict A (show (B i).scope ⊆ groupScope A B G from fun _ hv => ⟨i, hi, hv⟩) w
      else x' (some ⟨i, hi⟩)
    have hxG : ∀ i (hi : i ∈ G), x i =
        P01.restrict A (show (B i).scope ⊆ groupScope A B G from fun _ hv => ⟨i, hi, hv⟩) w :=
      fun i hi => dif_pos hi
    have hxN : ∀ i (hi : i ∉ G), x i = x' (some ⟨i, hi⟩) := fun i hi => dif_neg hi
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ G
      · rw [hxG i hi]
        exact hwJ i hi
      · rw [hxN i hi]
        exact hR' (some ⟨i, hi⟩)
    · intro i j v hi hj
      by_cases hiG : i ∈ G
      · by_cases hjG : j ∈ G
        · rw [hxG i hiG, hxG j hjG]
          rfl
        · have hret' : v ∈ J := hret ⟨⟨i, hiG, hi⟩, Or.inr ⟨j, hjG, hj⟩⟩
          rw [hxG i hiG, hxN j hjG]
          exact (congrFun hwz ⟨v, hret'⟩).trans (hC' none (some ⟨j, hjG⟩) v hret' hj)
      · by_cases hjG : j ∈ G
        · have hret' : v ∈ J := hret ⟨⟨j, hjG, hj⟩, Or.inr ⟨i, hiG, hi⟩⟩
          rw [hxN i hiG, hxG j hjG]
          exact (hC' (some ⟨i, hiG⟩) none v hi hret').trans (congrFun hwz ⟨v, hret'⟩).symm
        · rw [hxN i hiG, hxN j hjG]
          exact hC' (some ⟨i, hiG⟩) (some ⟨j, hjG⟩) v hi hj
    · intro i v hi ho
      by_cases hiG : i ∈ G
      · have hret' : v ∈ J := hret ⟨⟨i, hiG, hi⟩, Or.inl ho⟩
        rw [hxG i hiG]
        exact (congrFun hwz ⟨v, hret'⟩).trans (hY' none v hret' ho)
      · rw [hxN i hiG]
        exact hY' (some ⟨i, hiG⟩) v hi ho

/-- A finite sequence of groupings preserves the relation of the system on the required
outputs. -/
theorem systemOut_chain (O : Set Var) {ι ι' : Type w} {B : ι → RelBlock A}
    {B' : ι' → RelBlock A} (h : GroupingChain A O B B') :
    systemOut A B O = systemOut A B' O := by
  induction h with
  | refl B => rfl
  | step G J hJ hret _ ih => exact ih.trans (systemOut_groupSystem A _ O G J hJ hret)

end LTIntRelease.LTInt.Ch2
