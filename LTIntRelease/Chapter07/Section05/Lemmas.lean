/- Chapter 7, Section 7.5: auxiliary lemmas (the working groups, the atoms and the costs of the sign profile). -/
import LTIntRelease.Chapter07.Section05.Definitions

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {K : Set (Finset J)}

theorem signReader_natural (hK : IsCopyFamily K) (t : J → Bool) :
    signReader K () (duplicate t) = some (signProduct t) := congrArg some (duplicate_natural K hK.empty_mem t)

/-- The working groups: all first copies are kept, the indices of the omitted second copies form a set of `𝒦`. -/
theorem sign_works_iff (hK : IsCopyFamily K) (g : Finset (J × Bool)) :
    Works (signReader K) (signProfile J).rows (signPairs J) g ↔ (∀ j, (j, false) ∈ g) ∧ omitted g ∈ K := by
  rw [← duplicate_work_exact K hK.hereditary hK.singleton_mem g, profile_work_iff]
  constructor
  · rintro ⟨_, h⟩ a v
    exact Option.some.inj (h a (duplicate v) ⟨v, rfl⟩)
  · intro h
    refine ⟨duplicate_information g ((duplicate_work_exact K hK.hereditary hK.singleton_mem g).1 h).1, ?_⟩
    rintro a _ ⟨v, rfl⟩
    exact congrArg some (h a v)

theorem omitted_univ : omitted (univ : Finset (J × Bool)) = ∅ := by
  ext j
  simp [omitted]

theorem sign_setup [Nonempty J] (hK : IsCopyFamily K) :
    WorkingSetup (signProfile J) (signReader K) (signPairs J) where
  full := (sign_works_iff hK univ).2 ⟨fun _ => mem_univ _, omitted_univ (J := J) ▸ hK.empty_mem⟩
  recipients_nonempty _ := ⟨_, ⟨fun _ => false, rfl⟩⟩
  excluded := by
    obtain ⟨j⟩ := ‹Nonempty J›
    refine Or.inl ⟨_, fun _ => false, fun i => decide (i = j), ?_, rfl⟩
    rw [signProduct_false, signProduct_single]
    norm_num

theorem sign_layers (k : J → Bool) : layers (signProfile J) k = Set.range duplicate :=
  Set.insert_eq_of_mem ⟨k, rfl⟩

theorem sign_closed_iff (g : Finset (J × Bool)) :
    ClosedMask (layers (signProfile J)) g ↔ ClosedMask diagonalDomain g := by
  constructor
  · intro h _ u v hu hv
    have h1 := h (fun _ => false) u v
    rw [sign_layers] at h1
    exact h1 hu hv
  · intro h k u v hu hv
    rw [sign_layers] at hu hv ⊢
    exact h () u v hu hv

theorem sign_atom (x : J × Bool) : atom (layers (signProfile J)) x = pairMask x.1 := by
  rw [← diagonal_atom]
  ext y
  rw [mem_atom, mem_atom]
  exact forall_congr' fun g => by rw [sign_closed_iff]

/-- The atoms are exactly the pairs of copies. -/
theorem sign_atoms : atoms (layers (signProfile J)) = univ.image pairMask := by
  ext A
  rw [mem_atoms, mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, mem_univ _, (sign_atom x).symm⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨(j, false), sign_atom _⟩

theorem pairMask_card (j : J) : (pairMask j).card = 2 :=
  card_pair fun h => Bool.false_ne_true (congrArg Prod.snd h)

theorem pairMask_injective : Function.Injective (pairMask : J → Finset (J × Bool)) := fun i j h => by
  have h1 : (i, false) ∈ pairMask j := h ▸ mem_insert_self _ _
  rcases mem_insert.1 h1 with e | e
  · exact congrArg Prod.fst e
  · exact congrArg Prod.fst (mem_singleton.1 e)

/-- The first copy alone is a local solution, and the empty set is not. -/
theorem sign_localCost [Nonempty J] (hK : IsCopyFamily K) (j : J) :
    localCost (signProfile J) (signReader K) (signPairs J) (pairMask j) = 1 := by
  have hs := sign_setup hK
  have hA : pairMask j ∈ atoms (layers (signProfile J)) := by
    rw [sign_atoms]
    exact mem_image_of_mem _ (mem_univ j)
  refine le_antisymm ?_ ?_
  · have h1 : Works (signReader K) (signProfile J).rows (signPairs J) (keepFor {j}) :=
      (sign_works_iff hK _).2 ⟨keepFor_left _, by rw [keepFor_omitted]; exact hK.singleton_mem j⟩
    have h2 : keepFor {j} ∩ pairMask j ⊆ {(j, false)} := fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      rcases mem_insert.1 hx2 with e | e
      · exact mem_singleton.2 e
      · have h3 := (mem_sdiff.1 hx1).2
        exact (h3 (mem_image.2 ⟨j, mem_singleton_self j, (mem_singleton.1 e).symm⟩)).elim
    exact (localCost_le (work_project_local _ _ _ _ (pairMask j) h1)).trans
      ((card_le_card h2).trans (card_singleton _).le)
  · obtain ⟨S, hS, e⟩ := hs.localCost_mem (pairMask j)
    rw [← e]
    have h1 := ((sign_works_iff hK _).1 (hs.extend hA hS)).1 j
    refine card_pos.2 ⟨(j, false), (mem_union.1 h1).resolve_left fun h2 => (mem_sdiff.1 h2).2 ?_⟩
    exact mem_insert_self _ _

/-- The exact minimum is given by a largest set of the family. -/
theorem sign_leastWork (hK : IsCopyFamily K) {D : Finset J} (hD : D ∈ K) (hmax : ∀ E ∈ K, E.card ≤ D.card) :
    leastWork (signProfile J) (signReader K) (signPairs J) = 2 * Fintype.card J - D.card := by
  have h1 : Works (signReader K) (signProfile J).rows (signPairs J) (keepFor D) :=
    (sign_works_iff hK _).2 ⟨keepFor_left _, by rw [keepFor_omitted]; exact hD⟩
  have h2 := duplicate_card (keepFor D) (keepFor_left D)
  rw [keepFor_omitted] at h2
  refine le_antisymm (h2 ▸ leastWork_le h1) ?_
  obtain ⟨g, hg, e⟩ : ∃ g, Works (signReader K) (signProfile J).rows (signPairs J) g ∧
      g.card = leastWork (signProfile J) (signReader K) (signPairs J) :=
    Nat.sInf_mem (s := {n | ∃ g, Works (signReader K) (signProfile J).rows (signPairs J) g ∧ g.card = n})
      ⟨_, _, h1, rfl⟩
  obtain ⟨h3, h4⟩ := (sign_works_iff hK g).1 hg
  rw [← e, duplicate_card g h3]
  exact Nat.sub_le_sub_left (hmax _ h4) _

theorem all_isCopyFamily : IsCopyFamily (Set.univ : Set (Finset J)) :=
  ⟨fun _ _ _ _ => trivial, trivial, fun _ => trivial⟩

theorem small_isCopyFamily {r : ℕ} (hr : 1 ≤ r) : IsCopyFamily {D : Finset J | D.card ≤ r} :=
  ⟨fun _ hD _ h => (card_le_card h).trans hD, (card_empty.le).trans (Nat.zero_le _),
    fun j => (card_singleton j).le.trans hr⟩

/-- The sum of the local costs and the largest local saving of the sign profile. -/
theorem sign_bounds [Nonempty J] (hK : IsCopyFamily K) :
    ∑ A ∈ atoms (layers (signProfile J)), localCost (signProfile J) (signReader K) (signPairs J) A =
      Fintype.card J ∧
    ((atoms (layers (signProfile J))).sup fun A =>
      A.card - localCost (signProfile J) (signReader K) (signPairs J) A) = 1 := by
  rw [sign_atoms]
  constructor
  · rw [sum_image fun i _ j _ h => pairMask_injective h, sum_congr rfl fun j _ => sign_localCost hK j,
      sum_const, card_univ, smul_eq_mul, mul_one]
  · rw [sup_image]
    have h1 : ∀ j ∈ (univ : Finset J), ((fun A => A.card -
        localCost (signProfile J) (signReader K) (signPairs J) A) ∘ pairMask) j = 1 := fun j _ => by
      show (pairMask j).card - localCost (signProfile J) (signReader K) (signPairs J) (pairMask j) = 1
      rw [pairMask_card, sign_localCost hK]
    rw [sup_congr rfl h1, sup_const univ_nonempty]

end
end LTIntRelease.LTInt.Ch7
