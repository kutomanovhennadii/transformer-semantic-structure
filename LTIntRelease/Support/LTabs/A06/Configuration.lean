/- Shared formal support for the paper results.
In the paper: Section 1.5.
Related paper statements: Definition 67, Theorem 69. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib

namespace LTIntRelease.LTabs.A06
open scoped BigOperators
noncomputable section
variable {E Y : Type*} [DecidableEq E] [AddCommGroup Y] [Module ℝ Y]

-- Finite configurations, no assumption about model linearity.
/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
def interaction (f : Finset E → Y) (T : Finset E) : Y :=
  ∑ U ∈ T.powerset, ((-1:ℝ)^(T.card-U.card)) • f U

def deltaSlot (f : Finset E → Y) (a : E) (U : Finset E) : Y :=
  f (insert a U)-f U

/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
theorem interaction_empty (f : Finset E → Y) :
    interaction f ∅ = f ∅ := by simp [interaction]

-- Use the actual pinned sum_powerset_insert, not invented coefficients.
theorem interaction_insert (f : Finset E → Y) (T : Finset E)
    (a : E) (ha : a ∉ T) :
    interaction f (insert a T) = interaction (deltaSlot f a) T := by
  classical
  unfold interaction
  rw [Finset.sum_powerset_insert ha]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub : U ⊆ T := Finset.mem_powerset.mp hU
  have hau : a ∉ U := fun h => ha (hsub h)
  have hcard : U.card ≤ T.card := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hau]
  have h1 : T.card+1-U.card = T.card-U.card+1 := by omega
  have h2 : T.card+1-(U.card+1)=T.card-U.card := by omega
  rw [h1,h2,pow_succ]
  simp only [deltaSlot, mul_neg, mul_one, neg_smul, smul_sub]
  abel

/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
theorem interaction_reconstruct (f : Finset E → Y) (S : Finset E) :
    (∑ T ∈ S.powerset, interaction f T) = f S := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [interaction]
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hi : (∑ T ∈ S.powerset, interaction f (insert a T)) =
        ∑ T ∈ S.powerset, interaction (deltaSlot f a) T := by
      apply Finset.sum_congr rfl
      intro T hT
      exact interaction_insert f T a (fun ht => ha ((Finset.mem_powerset.mp hT) ht))
    rw [hi,ih f,ih (deltaSlot f a)]
    simp only [deltaSlot]
    abel

/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
theorem interaction_singleton (f : Finset E → Y) (a : E) :
    interaction f {a} = f {a}-f ∅ := by
  have h := interaction_insert f ∅ a (by simp)
  simpa [interaction_empty,deltaSlot] using h

/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
theorem interaction_pair (f : Finset E → Y) (a b : E) (hab : a ≠ b) :
    interaction f {a,b} = f {a,b}-f {a}-f {b}+f ∅ := by
  rw [interaction_insert f {b} a (by simpa using hab)]
  rw [interaction_singleton]
  unfold deltaSlot
  simp only [Finset.insert_empty]
  abel

-- Restrict to a complete admissible subcube before applying the same theorem.
def subcube (f : Finset E → Y) (base : Finset E) (T : Finset E) : Y :=
  f (base ∪ T)

theorem subcube_reconstruct (f : Finset E → Y) (base J : Finset E) :
    (∑ T ∈ J.powerset, interaction (subcube f base) T) = f (base ∪ J) :=
  interaction_reconstruct (subcube f base) J


-- Uniqueness from reconstruction, by well-founded induction on cardinality.
theorem powerset_coeff_unique (f g : Finset E → Y)
    (h : ∀ S : Finset E, (∑ T ∈ S.powerset, f T) = ∑ T ∈ S.powerset, g T) :
    f=g := by
  funext S
  refine Finset.strongInductionOn S ?_
  intro S ih
  have hs : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have hrest : (∑ T ∈ S.powerset.erase S, f T)=∑ T ∈ S.powerset.erase S, g T := by
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hT
    apply ih T
    exact (Finset.ssubset_iff_subset_ne).2 ⟨Finset.mem_powerset.mp hmem,hne⟩
  have hf := Finset.sum_erase_add (s:=S.powerset) f hs
  have hg := Finset.sum_erase_add (s:=S.powerset) g hs
  rw [hrest,h S,← hg] at hf
  exact add_left_cancel hf

/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
theorem interaction_unique (f c : Finset E → Y)
    (h : ∀ S, (∑ T ∈ S.powerset, c T)=f S) :
    c=interaction f := by
  apply powerset_coeff_unique
  intro S
  rw [h,interaction_reconstruct]

-- True partial function; every evaluation in the cube has a proof of admissibility.
/- Paper: Definition 67 "Admissible configuration function" (Section 1.5). -/
def partialCube {D : Set (Finset E)} (f : D → Y) (base J : Finset E)
    (h : ∀ T ⊆ J, base ∪ T ∈ D) (T : Finset E) (ht : T ⊆ J) : Y :=
  f ⟨base ∪ T,h T ht⟩

def partialInteraction {D : Set (Finset E)} (f : D → Y) (base J : Finset E)
    (h : ∀ T ⊆ J, base ∪ T ∈ D) (T : Finset E) (ht : T ⊆ J) : Y :=
  ∑ U ∈ T.powerset.attach, ((-1:ℝ)^(T.card-U.val.card)) •
    partialCube f base J h U.val ((Finset.mem_powerset.mp U.property).trans ht)

-- Under-determination when singleton observations are unavailable.
theorem incomplete_cube_witness :
    let f : Finset Bool → ℝ := fun S => if S.card=2 then 1 else 0
    let g : Finset Bool → ℝ := fun S => if S=∅ then 0 else 1
    f ∅=g ∅ ∧ f {false,true}=g {false,true} ∧
      interaction f {false,true} ≠ interaction g {false,true} := by
  dsimp
  rw [interaction_pair _ false true (by decide),interaction_pair _ false true (by decide)]
  norm_num

theorem continuous_gate_witness :
    (∀ t : ℝ,t=0 ∨ t=1 → t=t^2) ∧ (1/2:ℝ)≠(1/2)^2 := by
  constructor
  · intro t ht
    rcases ht with rfl|rfl <;> norm_num
  · norm_num


theorem interaction_congr (f g : Finset E → Y) (T : Finset E)
    (h : ∀ U ⊆ T,f U=g U) : interaction f T=interaction g T := by
  unfold interaction
  apply Finset.sum_congr rfl
  intro U hU
  rw [h U (Finset.mem_powerset.mp hU)]

theorem interaction_zero (T : Finset E) :
    interaction (fun _ => (0:Y)) T=0 := by simp [interaction]

theorem interaction_const (v : Y) (T : Finset E) (h : T.Nonempty) :
    interaction (fun _ => v) T=0 := by
  classical
  obtain ⟨a,ha⟩ := h
  rw [← Finset.insert_erase ha,interaction_insert _ _ _ (Finset.not_mem_erase _ _)]
  have he : deltaSlot (fun _ : Finset E => v) a=(fun _=>0) := by
    funext U
    simp [deltaSlot]
  rw [he,interaction_zero]

/- Paper: Theorem 69 "Finite inversion and additivity" (Section 1.5). -/
theorem interaction_additive_iff (f : Finset E → Y) :
    (∀ T : Finset E, 2≤T.card → interaction f T=0) ↔
    (∀ S : Finset E,f S=f ∅+∑ a ∈ S,(f {a}-f ∅)) := by
  classical
  constructor
  · intro h S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hsum : (∑ T ∈ S.powerset,interaction f (insert a T))=interaction f {a} := by
        rw [Finset.sum_eq_single (∅ : Finset E)]
        · simp
        · intro T hT hn
          have haT : a ∉ T := fun ht=>ha ((Finset.mem_powerset.mp hT) ht)
          apply h
          rw [Finset.card_insert_of_not_mem haT]
          have hc : 0<T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
          omega
        · simp
      calc
        f (insert a S) = ∑ T ∈ (insert a S).powerset,interaction f T :=
          (interaction_reconstruct f _).symm
        _ = f S + interaction f {a} := by
          rw [Finset.sum_powerset_insert ha,interaction_reconstruct,hsum]
        _ = f ∅+∑ j ∈ insert a S,(f {j}-f ∅) := by
          rw [ih,interaction_singleton,Finset.sum_insert ha]
          abel
  · intro h T hT
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<T.card by omega)
    let S := T.erase a
    have hS : a ∉ S := Finset.not_mem_erase _ _
    have hTS : insert a S=T := Finset.insert_erase ha
    have hc : S.Nonempty := by
      apply Finset.card_pos.mp
      have hi := Finset.card_insert_of_not_mem hS
      rw [hTS] at hi
      omega
    rw [← hTS,interaction_insert f S a hS]
    calc
      interaction (deltaSlot f a) S =
          interaction (fun _ => f {a}-f ∅) S := by
        apply interaction_congr
        intro U hU
        have haU : a ∉ U := fun hh=>hS (hU hh)
        unfold deltaSlot
        rw [h (insert a U),h U,Finset.sum_insert haU]
        abel
      _ = 0 := interaction_const _ _ hc

def deltaSet (f : Finset E → Y) (A W : Finset E) : Y :=
  ∑ V ∈ A.powerset, ((-1:ℝ)^(A.card-V.card)) • f (W∪V)

theorem deltaSet_empty (f : Finset E → Y) :
    deltaSet f ∅=f := by funext W; simp [deltaSet]

theorem deltaSet_insert (f : Finset E → Y) (A : Finset E) (a : E)
    (ha : a ∉ A) :
    deltaSet f (insert a A)=deltaSet (deltaSlot f a) A := by
  funext W
  have h := interaction_insert (fun V=>f (W∪V)) A a ha
  unfold deltaSet
  unfold interaction at h
  rw [h]
  apply Finset.sum_congr rfl
  intro V hV
  unfold deltaSlot
  simp only [Finset.union_insert]

theorem interaction_disjoint_delta (f : Finset E → Y) (A T : Finset E)
    (hd : Disjoint A T) : interaction f (A∪T)=interaction (deltaSet f A) T := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => simp [deltaSet_empty]
  | @insert a A ha ih =>
    have hAT : Disjoint A T := hd.mono_left (Finset.subset_insert _ _)
    have haT : a ∉ T := fun hm => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) hm
    have hU : a ∉ A∪T := by simp [ha,haT]
    rw [Finset.insert_union,interaction_insert _ _ _ hU,ih _ hAT,deltaSet_insert _ _ _ ha]

-- Actual subtype of free labels, no completion on forbidden configurations.
abbrev cubeLabels (J : Finset E) := {a // a ∈ J}

def cubeLift (J : Finset E) (T : Finset (cubeLabels J)) : Finset E :=
  T.map ⟨Subtype.val,Subtype.val_injective⟩

theorem cubeLift_subset (J : Finset E) (T : Finset (cubeLabels J)) :
    cubeLift J T ⊆ J := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
  exact b.property

/- Paper: Definition 67 "Admissible configuration function" (Section 1.5). -/
def admissibleObservation {D : Set (Finset E)} (f : D → Y)
    (base J : Finset E) (h : ∀ T ⊆ J,base∪T ∈ D)
    (T : Finset (cubeLabels J)) : Y :=
  f ⟨base∪cubeLift J T,h _ (cubeLift_subset J T)⟩

theorem admissible_reconstruct {D : Set (Finset E)} (f : D → Y)
    (base J : Finset E) (h : ∀ T ⊆ J,base∪T ∈ D)
    (T : Finset (cubeLabels J)) :
    (∑ U ∈ T.powerset,interaction (admissibleObservation f base J h) U)=
      f ⟨base∪cubeLift J T,h _ (cubeLift_subset J T)⟩ :=
  interaction_reconstruct (admissibleObservation f base J h) T

theorem admissible_unique {D : Set (Finset E)} (f : D → Y)
    (base J : Finset E) (h : ∀ T ⊆ J,base∪T ∈ D)
    (c : Finset (cubeLabels J) → Y)
    (hc : ∀ T,(∑ U ∈ T.powerset,c U)=admissibleObservation f base J h T) :
    c=interaction (admissibleObservation f base J h) :=
  interaction_unique _ _ hc

theorem commuting_gates_not_additive :
    (0:ℝ)-4 ≠ (1-4)+(1-4) := by norm_num


def cubeRestrict (J T : Finset E) : Finset (cubeLabels J) :=
  J.attach.filter (fun a=>a.val∈T)

theorem cubeLift_restrict (J T : Finset E) (hT : T⊆J) :
    cubeLift J (cubeRestrict J T)=T := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp hb).2
  · intro ha
    refine Finset.mem_map.mpr ⟨⟨a,hT ha⟩,?_,rfl⟩
    simp [cubeRestrict,ha]

theorem cubeLift_card (J : Finset E) (T : Finset (cubeLabels J)) :
    (cubeLift J T).card=T.card := by simp [cubeLift]

theorem cubeLift_injective (J : Finset E) : Function.Injective (cubeLift J) := by
  intro T U h
  apply Finset.map_injective (f:=⟨Subtype.val,Subtype.val_injective⟩)
  exact h

theorem downward_admissible_reconstruct {D : Set (Finset E)} (f : D→Y)
    (hD : ∀ S ∈ D,∀ T ⊆ S,T∈D) (S : Finset E) (hS : S∈D)
    (T : Finset (cubeLabels S)) :
    (∑ U ∈ T.powerset,interaction (admissibleObservation f ∅ S
      (fun V hV=>by simpa using hD S hS V hV)) U)=
      f ⟨∅∪cubeLift S T,by simpa using hD S hS _ (cubeLift_subset S T)⟩ :=
  admissible_reconstruct f ∅ S (fun V hV=>by simpa using hD S hS V hV) T

end
end LTIntRelease.LTabs.A06
