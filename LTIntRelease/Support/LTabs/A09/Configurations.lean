/- Shared formal support for the paper results.
In the paper: Section 1.5.
Related paper statements: Definition 72, Definition 73, Theorem 75. -/
import Mathlib
import LTIntRelease.Support.LTabs.A09.Operations

namespace LTIntRelease.LTabs.A09

section Configurations
variable {E E' V V' : Type*}

/-- Transport preserves the order and cardinality of named configurations. -/
def configEquiv (π : E ≃ E') : Finset E ≃ Finset E' where
  toFun := Finset.map π.toEmbedding
  invFun := Finset.map π.symm.toEmbedding
  left_inv S := by
    classical
    ext e
    simp [Finset.mem_map_equiv]
  right_inv S := by
    classical
    ext e
    simp [Finset.mem_map_equiv]

@[simp] theorem config_card (π : E ≃ E') (S : Finset E) :
    (configEquiv π S).card = S.card := by
  simp [configEquiv]

theorem config_subset (π : E ≃ E') (S T : Finset E) :
    configEquiv π S ⊆ configEquiv π T ↔ S ⊆ T :=
  Finset.map_subset_map

/- Paper: Definition 72 "Configuration and observation" (Section 1.5);
   Definition 73 "Minimal cardinality of a satisfying configuration" (Section 1.5). -/
/-- Observations only have values on admissible configurations. -/
def goodConfigs (D : Set (Finset E)) (v : D → V) (Q : V → Prop) :
    Set (Finset E) := {S | ∃ h : S ∈ D, Q (v ⟨S,h⟩)}

def goodCards (D : Set (Finset E)) (v : D → V) (Q : V → Prop) : Set ℕ :=
  Finset.card '' goodConfigs D v Q

/- Paper: Definition 73 "Minimal cardinality of a satisfying configuration" (Section 1.5). -/
/-- Empty set of attainable cardinalities has infimum top, not zero. -/
noncomputable def minCard (D : Set (Finset E)) (v : D → V) (Q : V → Prop) :
    WithTop ℕ := sInf ((fun n : ℕ => (n : WithTop ℕ)) '' goodCards D v Q)

/- Paper: Definition 73 "Minimal cardinality of a satisfying configuration" (Section 1.5). -/
def cardMinimal (A : Set (Finset E)) (S : Finset E) : Prop :=
  S ∈ A ∧ ∀ T ∈ A, S.card ≤ T.card

/- Paper: Definition 73 "Minimal cardinality of a satisfying configuration" (Section 1.5). -/
def inclusionMinimal (A : Set (Finset E)) (S : Finset E) : Prop :=
  S ∈ A ∧ ∀ T ∈ A, T ⊆ S → T = S

theorem good_transport (π : E ≃ E') (D : Set (Finset E))
    (D' : Set (Finset E')) (v : D → V) (v' : D' → V')
    (Q : V → Prop) (Q' : V' → Prop)
    (hd : ∀ S, configEquiv π S ∈ D' ↔ S ∈ D)
    (hv : ∀ S (h : S ∈ D),
      Q' (v' ⟨configEquiv π S,(hd S).2 h⟩) ↔ Q (v ⟨S,h⟩))
    (S : Finset E) :
    configEquiv π S ∈ goodConfigs D' v' Q' ↔ S ∈ goodConfigs D v Q := by
  constructor
  · rintro ⟨h,hq⟩
    let hs := (hd S).1 h
    exact ⟨hs,(hv S hs).1 hq⟩
  · rintro ⟨h,hq⟩
    exact ⟨(hd S).2 h,(hv S h).2 hq⟩

/- Paper: Theorem 75 "Invariance of the configuration characteristic" (Section 1.5). -/
theorem card_sets_transport (π : E ≃ E') (A : Set (Finset E))
    (A' : Set (Finset E')) (h : ∀ S, configEquiv π S ∈ A' ↔ S ∈ A) :
    Finset.card '' A' = Finset.card '' A := by
  ext n
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨S,rfl⟩ := (configEquiv π).surjective T
    exact ⟨S,(h S).1 hT,(config_card π S).symm⟩
  · rintro ⟨S,hS,rfl⟩
    exact ⟨configEquiv π S,(h S).2 hS,config_card π S⟩

/- Paper: Theorem 75 "Invariance of the configuration characteristic" (Section 1.5). -/
theorem minCard_transport (π : E ≃ E') (D : Set (Finset E))
    (D' : Set (Finset E')) (v : D → V) (v' : D' → V')
    (Q : V → Prop) (Q' : V' → Prop)
    (h : ∀ S, configEquiv π S ∈ goodConfigs D' v' Q' ↔ S ∈ goodConfigs D v Q) :
    minCard D' v' Q' = minCard D v Q := by
  unfold minCard goodCards
  rw [card_sets_transport π _ _ h]

/- Paper: Theorem 75 "Invariance of the configuration characteristic" (Section 1.5). -/
theorem cardMinimal_transport (π : E ≃ E') (A : Set (Finset E))
    (A' : Set (Finset E')) (h : ∀ S, configEquiv π S ∈ A' ↔ S ∈ A)
    (S : Finset E) :
    cardMinimal A' (configEquiv π S) ↔ cardMinimal A S := by
  constructor
  · rintro ⟨hs,hmin⟩
    refine ⟨(h S).1 hs,?_⟩
    intro T ht
    simpa using hmin (configEquiv π T) ((h T).2 ht)
  · rintro ⟨hs,hmin⟩
    refine ⟨(h S).2 hs,?_⟩
    intro T ht
    obtain ⟨U,rfl⟩ := (configEquiv π).surjective T
    simpa using hmin U ((h U).1 ht)

/- Paper: Theorem 75 "Invariance of the configuration characteristic" (Section 1.5). -/
theorem inclusionMinimal_transport (π : E ≃ E') (A : Set (Finset E))
    (A' : Set (Finset E')) (h : ∀ S, configEquiv π S ∈ A' ↔ S ∈ A)
    (S : Finset E) :
    inclusionMinimal A' (configEquiv π S) ↔ inclusionMinimal A S := by
  constructor
  · rintro ⟨hs,hmin⟩
    refine ⟨(h S).1 hs,?_⟩
    intro T ht hts
    apply (configEquiv π).injective
    exact hmin _ ((h T).2 ht) ((config_subset π T S).2 hts)
  · rintro ⟨hs,hmin⟩
    refine ⟨(h S).2 hs,?_⟩
    intro T ht hts
    obtain ⟨U,rfl⟩ := (configEquiv π).surjective T
    exact congrArg (configEquiv π) (hmin U ((h U).1 ht) ((config_subset π U S).1 hts))

/- Paper: Theorem 75 "Invariance of the configuration characteristic" (Section 1.5). -/
def cardFiberEquiv (π : E ≃ E') (A : Set (Finset E))
    (A' : Set (Finset E')) (h : ∀ S, configEquiv π S ∈ A' ↔ S ∈ A) (k : ℕ) :
    {S : Finset E // S ∈ A ∧ S.card = k} ≃
      {S : Finset E' // S ∈ A' ∧ S.card = k} where
  toFun S := ⟨configEquiv π S.1,(h S.1).2 S.2.1,by simpa using S.2.2⟩
  invFun T := ⟨(configEquiv π).symm T.1,
    (h _).1 (by simpa using T.2.1),by
      have hh := config_card π ((configEquiv π).symm T.1)
      rw [(configEquiv π).apply_symm_apply] at hh
      exact hh.symm.trans T.2.2⟩
  left_inv S := by apply Subtype.ext; exact (configEquiv π).symm_apply_apply S.1
  right_inv T := by apply Subtype.ext; exact (configEquiv π).apply_symm_apply T.1

/- Paper: Theorem 75 "Invariance of the configuration characteristic" (Section 1.5). -/
theorem config_observation (π : E ≃ E') (D : Set (Finset E)) (D' : Set (Finset E'))
    (v : D → V) (v' : D' → V') (c : V → V')
    (hd : ∀ S, configEquiv π S ∈ D' ↔ S ∈ D)
    (h : ∀ S (hs : S ∈ D), v' ⟨configEquiv π S,(hd S).2 hs⟩ = c (v ⟨S,hs⟩))
    (Q : V → Prop) (Q' : V' → Prop)
    (hq : ∀ s : D, Q' (c (v s)) ↔ Q (v s)) (S : Finset E) :
    configEquiv π S ∈ goodConfigs D' v' Q' ↔ S ∈ goodConfigs D v Q := by
  apply good_transport π D D' v v' Q Q' hd
  intro T ht
  rw [h T ht]
  exact hq ⟨T,ht⟩

theorem minCard_empty (D : Set (Finset E)) (v : D → V) (Q : V → Prop)
    (h : goodConfigs D v Q = ∅) : minCard D v Q = ⊤ := by
  simp [minCard,goodCards,h]

theorem minCard_of_minimal (D : Set (Finset E)) (v : D → V) (Q : V → Prop)
    (S : Finset E) (h : cardMinimal (goodConfigs D v Q) S) :
    minCard D v Q = (S.card : WithTop ℕ) := by
  unfold minCard goodCards
  apply le_antisymm
  · apply sInf_le
    exact ⟨S.card,⟨S,h.1,rfl⟩,rfl⟩
  · apply le_sInf
    rintro _ ⟨n,⟨T,hT,rfl⟩,rfl⟩
    exact WithTop.coe_le_coe.2 (h.2 T hT)

theorem minCard_zero (D : Set (Finset E)) (v : D → V) (Q : V → Prop)
    (h : ∅ ∈ goodConfigs D v Q) : minCard D v Q = 0 := by
  have hm : cardMinimal (goodConfigs D v Q) ∅ := ⟨h,by simp⟩
  simpa using minCard_of_minimal D v Q ∅ hm

theorem card_fiber_count (π : E ≃ E') (A : Set (Finset E)) (A' : Set (Finset E'))
    (h : ∀ S, configEquiv π S ∈ A' ↔ S ∈ A) (k : ℕ)
    [Fintype {S : Finset E // S ∈ A ∧ S.card = k}]
    [Fintype {S : Finset E' // S ∈ A' ∧ S.card = k}] :
    Fintype.card {S : Finset E // S ∈ A ∧ S.card = k} =
      Fintype.card {S : Finset E' // S ∈ A' ∧ S.card = k} :=
  Fintype.card_congr (cardFiberEquiv π A A' h k)

theorem minimum_attained (D : Set (Finset E)) (v : D → V) (Q : V → Prop)
    (h : (goodConfigs D v Q).Nonempty) :
    ∃ S,cardMinimal (goodConfigs D v Q) S := by
  classical
  have hex : ∃ n : ℕ, ∃ S ∈ goodConfigs D v Q,S.card=n := by
    obtain ⟨S,hS⟩ := h
    exact ⟨S.card,S,hS,rfl⟩
  obtain ⟨S,hS,hn⟩ := Nat.find_spec hex
  refine ⟨S,hS,?_⟩
  intro T hT
  rw [hn]
  exact Nat.find_min' hex ⟨T,hT,rfl⟩

end Configurations
end LTIntRelease.LTabs.A09
