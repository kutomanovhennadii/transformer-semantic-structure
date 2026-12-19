/- Semantic invariants and carriers.
Related numbered paper statements: 396, 421. -/
import LTIntRelease.Chapter07.Core.Counting

namespace LTIntRelease.LTInt.P06

variable {P P' X L : Type*} {I : P → Type*} {I' : P' → Type*}

variable [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]

variable [∀ p, Fintype (I' p)] [∀ p, DecidableEq (I' p)]

/- Paper statement 421 (partial). -/
theorem profile_price_transfer
    (A : Catalogue P X L I) (A' : Catalogue P' X L I')
    (h : ∀ E l n,costAt A E l n → costAt A' E l n)
    (E : Set X) (l : L) (n : ℕ) (hn : price A E l = some n) :
    ∃ m,price A' E l = some m ∧ m ≤ n := by
  classical
  have hc := h E l n (price_some_spec A E l n hn).1
  have he : ∃ m,costAt A' E l m := ⟨n,hc⟩
  exact ⟨Nat.find he,by simp [price,he],Nat.find_min' he hc⟩

-- For original price none, the new price can be finite or none.
-- For a finite original price the above theorem gives the whole order.

/- Paper statement 421 (partial). -/
theorem profile_no_price_reverse
    (A : Catalogue P X L I) (A' : Catalogue P' X L I')
    (h : ∀ E l n,costAt A E l n → costAt A' E l n)
    (E : Set X) (l : L) (hn : price A' E l = none) :
    price A E l = none := by
  apply (price_none_iff A E l).mpr
  intro he
  obtain ⟨n,hc⟩ := he
  exact (price_none_iff A' E l).mp hn ⟨n,h E l n hc⟩

section Roles

variable {J U : Type*} [DecidableEq J]

def Covered (all : Set U) (d : J → Set U) (g : Finset J) : Prop :=
  ∀ u ∈ all, ∃ j ∈ g,u ∈ d j

def MinimalCover (all : Set U) (d : J → Set U) (g : Finset J) : Prop :=
  Covered all d g ∧ ∀ h ⊂ g, ¬ Covered all d h

def SingleSufficient (all : Set U) (d : J → Set U) (j : J) : Prop :=
  Covered all d {j}

def MixedMember (all : Set U) (d : J → Set U) (j : J) : Prop :=
  ∃ g, j ∈ g ∧ 2 ≤ g.card ∧ MinimalCover all d g

def RedundantMember (all : Set U) (d : J → Set U) (j : J) : Prop :=
  (d j ∩ all).Nonempty ∧ ¬ SingleSufficient all d j ∧ ¬ MixedMember all d j

def EmptyMember (all : Set U) (d : J → Set U) (j : J) : Prop :=
  ¬ (d j ∩ all).Nonempty

/- Paper statement 396 (partial). -/
theorem single_not_mixed (all : Set U) (d : J → Set U) (j : J)
    (hs : SingleSufficient all d j) : ¬ MixedMember all d j := by
  rintro ⟨g,hj,hc,hm⟩
  have hsub : ({j} : Finset J) ⊆ g := by simpa using hj
  have hne : ({j} : Finset J) ≠ g := by
    intro he
    rw [← he] at hc
    simp at hc
  exact hm.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩) hs

theorem single_nonempty (all : Set U) (d : J → Set U) (j : J)
    (ha : all.Nonempty) (hs : SingleSufficient all d j) :
    (d j ∩ all).Nonempty := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨i,hi,hui⟩ := hs u hu
  have he : i = j := by simpa using hi
  subst i
  exact ⟨u,hui,hu⟩

/- Paper statement 396 (partial). -/
theorem mixed_nonempty (all : Set U) (d : J → Set U) (j : J)
    (h : MixedMember all d j) : (d j ∩ all).Nonempty := by
  classical
  by_contra hn
  obtain ⟨g,hj,_,hm⟩ := h
  have hs : g.erase j ⊂ g := Finset.erase_ssubset hj
  apply hm.2 _ hs
  intro u hu
  obtain ⟨i,hi,hui⟩ := hm.1 u hu
  have hne : i ≠ j := by
    intro e
    subst i
    exact hn ⟨u,hui,hu⟩
  exact ⟨i,Finset.mem_erase.mpr ⟨hne,hi⟩,hui⟩

-- Exactly one of four roles for a nonconstant signature, represented
-- by a nonempty set of distinct-signature pairs.

/- Paper statement 396 (partial). -/
theorem four_roles (all : Set U) (d : J → Set U) (j : J)
    (ha : all.Nonempty) :
    (SingleSufficient all d j ∧ ¬ MixedMember all d j ∧
      ¬ RedundantMember all d j ∧ ¬ EmptyMember all d j) ∨
    (¬ SingleSufficient all d j ∧ MixedMember all d j ∧
      ¬ RedundantMember all d j ∧ ¬ EmptyMember all d j) ∨
    (¬ SingleSufficient all d j ∧ ¬ MixedMember all d j ∧
      RedundantMember all d j ∧ ¬ EmptyMember all d j) ∨
    (¬ SingleSufficient all d j ∧ ¬ MixedMember all d j ∧
      ¬ RedundantMember all d j ∧ EmptyMember all d j) := by
  classical
  by_cases hs : SingleSufficient all d j
  · left
    exact ⟨hs,single_not_mixed all d j hs,fun h => h.2.1 hs,
      fun h => h (single_nonempty all d j ha hs)⟩
  · right
    by_cases hm : MixedMember all d j
    · left
      exact ⟨hs,hm,fun h => h.2.2 hm,fun h => h (mixed_nonempty all d j hm)⟩
    · right
      by_cases hn : (d j ∩ all).Nonempty
      · left
        exact ⟨hs,hm,⟨hn,hs,hm⟩,fun h => h hn⟩
      · right
        exact ⟨hs,hm,fun h => hn h.1,hn⟩

end Roles

end LTIntRelease.LTInt.P06

