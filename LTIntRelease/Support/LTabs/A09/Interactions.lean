/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A09.Configurations
import LTIntRelease.Support.LTabs.A06.Configuration
import Mathlib

namespace LTIntRelease.LTabs.A09
open scoped BigOperators
open LTIntRelease.LTabs.A06
noncomputable section

variable {E E' : Type*} [DecidableEq E] [DecidableEq E']

theorem interaction_transport (π : E ≃ E') (v : Finset E → ℝ)
    (v' : Finset E' → ℝ) (h : ∀ S, v' (configEquiv π S)=v S)
    (T : Finset E) :
    interaction v' (configEquiv π T)=interaction v T := by
  unfold interaction
  symm
  apply Finset.sum_equiv (configEquiv π)
  · intro U
    simp only [Finset.mem_powerset,config_subset]
  · intro U _
    rw [config_card,config_card,h]

theorem cube_transport (π : E ≃ E') (A T : Finset E) :
    configEquiv π (A ∪ T)=configEquiv π A ∪ configEquiv π T := by
  classical
  exact Finset.map_union A T

def inclusionMass (J : Finset E) (w : Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ S ∈ J.powerset, if T ⊆ S then w S else 0

theorem expectation_interactions (J : Finset E) (w v : Finset E → ℝ) :
    (∑ S ∈ J.powerset, w S * v S) =
      ∑ T ∈ J.powerset, interaction v T * inclusionMass J w T := by
  classical
  calc
    _ = ∑ S ∈ J.powerset, ∑ T ∈ S.powerset, w S * interaction v T := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← interaction_reconstruct v S,Finset.mul_sum]
    _ = ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
          if T ⊆ S then w S * interaction v T else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_powerset,Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS),h⟩,fun h => h.2⟩
    _ = ∑ T ∈ J.powerset, ∑ S ∈ J.powerset,
          if T ⊆ S then w S * interaction v T else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro T _
      unfold inclusionMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> ring

theorem inclusion_mass_transport (π : E ≃ E') (J T : Finset E)
    (w : Finset E → ℝ) (w' : Finset E' → ℝ)
    (hw : ∀ S, w' (configEquiv π S)=w S) :
    inclusionMass (configEquiv π J) w' (configEquiv π T)=inclusionMass J w T := by
  unfold inclusionMass
  symm
  apply Finset.sum_equiv (configEquiv π)
  · intro S
    simp only [Finset.mem_powerset,config_subset]
  · intro S _
    simp only [config_subset,hw]

theorem expectation_transport (π : E ≃ E') (J : Finset E)
    (w v : Finset E → ℝ) (w' v' : Finset E' → ℝ)
    (hw : ∀ S, w' (configEquiv π S)=w S)
    (hv : ∀ S, v' (configEquiv π S)=v S) :
    (∑ S ∈ (configEquiv π J).powerset,w' S*v' S)=
      ∑ S ∈ J.powerset,w S*v S := by
  symm
  apply Finset.sum_equiv (configEquiv π)
  · intro S
    simp only [Finset.mem_powerset,config_subset]
  · intro S _
    rw [hw,hv]

def bernoulliWeight (J : Finset E) (p : E → ℝ) (S : Finset E) : ℝ :=
  ∏ i ∈ J, if i ∈ S then p i else 1-p i

/-- Independence is a separate factorization hypothesis on the inclusion probabilities. -/
theorem expectation_independent (J : Finset E) (w v : Finset E → ℝ)
    (p : E → ℝ)
    (hi : ∀ T ⊆ J, inclusionMass J w T = ∏ i ∈ T,p i) :
    (∑ S ∈ J.powerset,w S*v S)=
      ∑ T ∈ J.powerset,interaction v T * ∏ i ∈ T,p i := by
  rw [expectation_interactions]
  apply Finset.sum_congr rfl
  intro T hT
  rw [hi T (Finset.mem_powerset.mp hT)]

/-- Local cube: only the actually admissible evaluations are compared. -/
theorem partial_interaction_transport (π : E ≃ E')
    (D : Set (Finset E)) (D' : Set (Finset E'))
    (v : D → ℝ) (v' : D' → ℝ)
    (hd : ∀ S, configEquiv π S ∈ D' ↔ S ∈ D)
    (hv : ∀ S (h : S ∈ D), v' ⟨configEquiv π S,(hd S).2 h⟩=v ⟨S,h⟩)
    (A J : Finset E) (h : ∀ T ⊆ J, A ∪ T ∈ D)
    (h' : ∀ T ⊆ configEquiv π J, configEquiv π A ∪ T ∈ D')
    (T : Finset E) (hT : T ⊆ J) :
    partialInteraction v' (configEquiv π A) (configEquiv π J) h'
      (configEquiv π T) ((config_subset π T J).2 hT) =
      partialInteraction v A J h T hT := by
  classical
  unfold partialInteraction
  -- Sum on the attached powerset; the equivalence transports its membership proof.
  let e : {U // U ∈ T.powerset} ≃ {U // U ∈ (configEquiv π T).powerset} :=
    { toFun := fun U => ⟨configEquiv π U.1,
        Finset.mem_powerset.mpr ((config_subset π U.1 T).2 (Finset.mem_powerset.mp U.2))⟩
      invFun := fun U => ⟨(configEquiv π).symm U.1,
        Finset.mem_powerset.mpr ((config_subset π _ T).1 (by simpa using Finset.mem_powerset.mp U.2))⟩
      left_inv := by intro U; ext; simp
      right_inv := by intro U; ext; simp }
  symm
  apply Finset.sum_equiv e
  · simp
  · intro U _
    dsimp [e,partialCube]
    rw [config_card,config_card]
    congr 1
    have he := hv (A∪U.1) (h U.1 ((Finset.mem_powerset.mp U.2).trans hT))
    simpa only [cube_transport] using he.symm

theorem bernoulli_insert_absent (J : Finset E) (p : E → ℝ) (a : E)
    (ha : a ∉ J) (S : Finset E) (hS : S ⊆ J) :
    bernoulliWeight (insert a J) p S=(1-p a)*bernoulliWeight J p S := by
  have hn : a ∉ S := fun h => ha (hS h)
  simp [bernoulliWeight,Finset.prod_insert ha,hn]

theorem bernoulli_insert_present (J : Finset E) (p : E → ℝ) (a : E)
    (ha : a ∉ J) (S : Finset E) :
    bernoulliWeight (insert a J) p (insert a S)=p a*bernoulliWeight J p S := by
  unfold bernoulliWeight
  rw [Finset.prod_insert ha]
  simp only [Finset.mem_insert_self,if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i ≠ a := by intro he; subst i; exact ha hi
  simp [Finset.mem_insert,hn]

/-- Product probability law, with arbitrary nonidentical gate probabilities. -/
theorem bernoulli_inclusion (J : Finset E) (p : E → ℝ) (T : Finset E) (hT : T ⊆ J) :
    inclusionMass J (bernoulliWeight J p) T = ∏ i ∈ T,p i := by
  classical
  induction J using Finset.induction_on generalizing T with
  | empty =>
    have he : T=∅ := Finset.subset_empty.mp hT
    subst T
    simp [inclusionMass,bernoulliWeight]
  | @insert a J ha ih =>
    unfold inclusionMass
    rw [Finset.sum_powerset_insert ha]
    by_cases ht : a ∈ T
    · let U := T.erase a
      have hu : U ⊆ J := by
        intro i hi
        have hm := Finset.mem_erase.mp hi
        simpa [Finset.mem_insert,hm.1] using hT hm.2
      have hUT : insert a U=T := Finset.insert_erase ht
      have hzero : (∑ S ∈ J.powerset, if T ⊆ S then
          bernoulliWeight (insert a J) p S else 0)=0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hn : ¬T⊆S := fun hs => ha ((Finset.mem_powerset.mp hS) (hs ht))
        simp [hn]
      have hsum : (∑ S ∈ J.powerset, if T ⊆ insert a S then
          bernoulliWeight (insert a J) p (insert a S) else 0)=
          p a*inclusionMass J (bernoulliWeight J p) U := by
        unfold inclusionMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        have he : T ⊆ insert a S ↔ U ⊆ S := by
          constructor
          · intro h i hi
            have hm := Finset.mem_erase.mp hi
            simpa [Finset.mem_insert,hm.1] using h hm.2
          · intro h
            rw [← hUT]
            exact Finset.insert_subset_insert a h
        simp only [he]
        rw [bernoulli_insert_present J p a ha S]
        split_ifs <;> simp
      rw [hzero,hsum,zero_add,ih U hu,← hUT,Finset.prod_insert]
      exact Finset.not_mem_erase _ _
    · have hu : T ⊆ J := by
        intro i hi
        have hn : i≠a := fun he => ht (he ▸ hi)
        simpa [Finset.mem_insert,hn] using hT hi
      have hsum0 : (∑ S ∈ J.powerset, if T ⊆ S then
          bernoulliWeight (insert a J) p S else 0)=
          (1-p a)*inclusionMass J (bernoulliWeight J p) T := by
        unfold inclusionMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [bernoulli_insert_absent J p a ha S (Finset.mem_powerset.mp hS)]
        split_ifs <;> simp
      have hsum1 : (∑ S ∈ J.powerset, if T ⊆ insert a S then
          bernoulliWeight (insert a J) p (insert a S) else 0)=
          p a*inclusionMass J (bernoulliWeight J p) T := by
        unfold inclusionMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        have he : T ⊆ insert a S ↔ T ⊆ S := by
          constructor
          · intro h i hi
            have hn : i≠a := fun he => ht (he ▸ hi)
            simpa [Finset.mem_insert,hn] using h hi
          · intro h
            exact h.trans (Finset.subset_insert _ _)
        simp only [he]
        rw [bernoulli_insert_present J p a ha S]
        split_ifs <;> simp
      rw [hsum0,hsum1,ih T hu]
      ring

theorem bernoulli_normalized (J : Finset E) (p : E → ℝ) :
    (∑ S ∈ J.powerset,bernoulliWeight J p S)=1 := by
  simpa [inclusionMass] using bernoulli_inclusion J p ∅ (Finset.empty_subset J)

theorem bernoulli_nonneg (J : Finset E) (p : E → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (S : Finset E) :
    0 ≤ bernoulliWeight J p S := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

theorem expectation_bernoulli (J : Finset E) (p : E → ℝ) (v : Finset E → ℝ) :
    (∑ S ∈ J.powerset,bernoulliWeight J p S*v S)=
      ∑ T ∈ J.powerset,interaction v T * ∏ i ∈ T,p i :=
  expectation_independent J _ v p (fun T hT => bernoulli_inclusion J p T hT)

theorem interaction_term_transport (π : E ≃ E') (J T : Finset E)
    (w v : Finset E → ℝ) (w' v' : Finset E' → ℝ)
    (hw : ∀ S,w' (configEquiv π S)=w S)
    (hv : ∀ S,v' (configEquiv π S)=v S) :
    interaction v' (configEquiv π T)*inclusionMass (configEquiv π J) w' (configEquiv π T)
      = interaction v T*inclusionMass J w T := by
  rw [interaction_transport π v v' hv T,inclusion_mass_transport π J T w w' hw]

end
end LTIntRelease.LTabs.A09
