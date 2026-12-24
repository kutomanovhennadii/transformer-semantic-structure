/- Chapter 7, Section 7.6: auxiliary lemmas (attained costs, confirmed pairs, transport of trials). -/
import LTIntRelease.Chapter07.Section06.Definitions
import LTIntRelease.Chapter07.Core.Counting

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section
universe u

section Costs
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {B T : Type*} {rows : Set (Row I V B T)}
  {F : B → (∀ i, V i) → Option T} {Δ C : Set (Finset I)}

theorem properCost_le {g : Finset I} (hg : Witness F rows Δ C g) : properCost rows F Δ C ≤ g.card :=
  sInf_le ⟨g, hg, rfl⟩

/-- A finite cost is attained. -/
theorem properCost_mem (h : properCost rows F Δ C ≠ ⊤) :
    ∃ g, Witness F rows Δ C g ∧ properCost rows F Δ C = g.card := by
  have hn : {n : ℕ∞ | ∃ g, Witness F rows Δ C g ∧ n = (g.card : ℕ∞)}.Nonempty := by
    by_contra hno
    refine h ?_
    unfold properCost
    rw [Set.not_nonempty_iff_eq_empty.1 hno, sInf_empty]
  exact csInf_mem hn

theorem witness_iff_properCost (k : ℕ) :
    (∃ g, Witness F rows Δ C g ∧ g.card ≤ k) ↔ properCost rows F Δ C ≤ k := by
  constructor
  · rintro ⟨g, hg, hk⟩
    exact (properCost_le hg).trans (Nat.cast_le.2 hk)
  · intro h
    obtain ⟨g, hg, e⟩ := properCost_mem (ne_top_of_le_ne_top (ENat.coe_ne_top k) h)
    rw [e] at h
    exact ⟨g, hg, Nat.cast_le.1 h⟩

end Costs

namespace TrialFamily
variable {Site X L : Type u} {S : Census Site X L} (P : TrialFamily S)

theorem confirmed_subset (k : ℕ∞) (E : Set X) : P.confirmed k E ⊆ S.variableList E := by
  rintro l ⟨p, ⟨y, hy, hd, hl⟩, _⟩
  exact ⟨P.site p, P.two_classes p, y, hy, P.donors_subset p hd, hl⟩

theorem pairCost_mem {E : Set X} {l : L} (h : P.pairCost E l ≠ ⊤) :
    ∃ p, P.Presents E l p ∧ P.pairCost E l = P.profileCost p := by
  have hn : {n | ∃ p, P.Presents E l p ∧ n = P.profileCost p}.Nonempty := by
    by_contra hno
    refine h ?_
    unfold pairCost
    rw [Set.not_nonempty_iff_eq_empty.1 hno, sInf_empty]
  exact csInf_mem hn

theorem pairCost_le_of_passes {E : Set X} {l : L} {p : P.Prof} (hp : P.Presents E l p)
    {g : Finset (P.Block p)} (hg : P.Passes p g) : P.pairCost E l ≤ g.card :=
  (sInf_le ⟨p, hp, rfl⟩ : P.pairCost E l ≤ P.profileCost p).trans (properCost_le hg)

/-- A finite cost of a pair is attained by a group. -/
theorem exists_passes {E : Set X} {l : L} (h : P.pairCost E l ≠ ⊤) :
    ∃ p, P.Presents E l p ∧ ∃ g, P.Passes p g ∧ P.pairCost E l = g.card := by
  obtain ⟨p, hp, e⟩ := P.pairCost_mem h
  obtain ⟨g, hg, e'⟩ := properCost_mem (rows := P.rows p) (F := P.F p) (Δ := P.delta p) (C := P.allowed p)
    (e ▸ h : P.profileCost p ≠ ⊤)
  exact ⟨p, hp, g, hg, e.trans e'⟩

theorem mem_confirmed_iff (k : ℕ) (E : Set X) (l : L) : l ∈ P.confirmed k E ↔ P.pairCost E l ≤ k := by
  constructor
  · rintro ⟨p, hp, g, hg, hk⟩
    exact (P.pairCost_le_of_passes hp hg).trans hk
  · intro h
    obtain ⟨p, hp, g, hg, e⟩ := P.exists_passes (ne_top_of_le_ne_top (ENat.coe_ne_top k) h)
    exact ⟨p, hp, g, hg, e ▸ h⟩

theorem mem_confirmed_top_iff (E : Set X) (l : L) : l ∈ P.confirmed ⊤ E ↔ P.pairCost E l < ⊤ := by
  constructor
  · rintro ⟨p, hp, g, hg, _⟩
    exact (P.pairCost_le_of_passes hp hg).trans_lt (ENat.coe_lt_top _)
  · intro h
    obtain ⟨p, hp, g, hg, _⟩ := P.exists_passes h.ne
    exact ⟨p, hp, g, hg, le_top⟩

open Classical in
/-- The number of the elements of a subset as a sum of indicators. -/
theorem ncard_eq_sum [Fintype L] {A A' : Set L} (h : A ⊆ A') {q : L → Prop} (hq : ∀ l, l ∈ A ↔ q l) :
    A.ncard = ∑ l ∈ A'.toFinset, if q l then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', ← sum_filter, ← card_eq_sum_ones]
  congr 1
  ext l
  rw [Set.mem_toFinset, mem_filter, Set.mem_toFinset, hq]
  exact ⟨fun hl => ⟨h ((hq l).2 hl), hl⟩, fun hl => hl.2⟩

/-- The count is complete on all samples if and only if every pair of every trace is confirmed. -/
theorem count_complete_iff [Finite L] (k : ℕ∞) :
    (∀ E, P.count k E = (S.variableList E).ncard) ↔
      ∀ y, ∀ l ∈ S.variableList {y}, ∃ p, y ∈ P.donors p ∧ S.label (P.site p) y = l ∧
        ∃ g, P.Passes p g ∧ (g.card : ℕ∞) ≤ k := by
  constructor
  · intro h y l hl
    have e : P.confirmed k {y} = S.variableList {y} :=
      Set.eq_of_subset_of_ncard_le (P.confirmed_subset k {y}) (h {y}).ge (Set.toFinite _)
    rw [← e] at hl
    obtain ⟨p, ⟨y', hy', hd, hl'⟩, hg⟩ := hl
    rw [Set.mem_singleton_iff.1 hy'] at hd hl'
    exact ⟨p, hd, hl', hg⟩
  · intro h E
    refine congrArg Set.ncard (Set.Subset.antisymm (P.confirmed_subset k E) ?_)
    rintro l ⟨i, hi, y, hy, hd, hl⟩
    obtain ⟨p, h1, h2, h3⟩ := h y l ⟨i, hi, y, rfl, hd, hl⟩
    exact ⟨p, ⟨y, hy, h1, h2⟩, h3⟩

end TrialFamily

section Transport
variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] {V : I → Type*}
  {V' : I' → Type*} {K B T T' : Type*} (e : I ≃ I') (β : ∀ i, V i ≃ V' (e i)) (τ : T ≃ T')

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem portMap_apply (z : ∀ i, V i) (i : I) : portMap e β z (e i) = β i (z i) :=
  Equiv.piCongr_apply_apply e β z i

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem mem_groupMap (g : Finset I) (i : I) : e i ∈ groupMap e g ↔ i ∈ g := by
  unfold groupMap
  rw [mem_map_equiv, e.symm_apply_apply]

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem groupMap_surjective (g' : Finset I') : ∃ g, groupMap e g = g' := e.finsetCongr.surjective g'

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem groupMap_injective : Function.Injective (groupMap e) := map_injective e.toEmbedding

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem groupMap_card (g : Finset I) : (groupMap e g).card = g.card := card_map _

omit [Fintype I] [Fintype I'] in
/-- The blockwise bijections commute with the mixing. -/
theorem portMap_mix (g : Finset I) (a v : ∀ i, V i) :
    portMap e β (mix g a v) = mix (groupMap e g) (portMap e β a) (portMap e β v) := by
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [portMap_apply]
  by_cases h : i ∈ g
  · rw [show mix g a v i = a i from if_pos h, show mix (groupMap e g) (portMap e β a) (portMap e β v) (e i) =
      portMap e β a (e i) from if_pos ((mem_groupMap e g i).2 h), portMap_apply]
  · rw [show mix g a v i = v i from if_neg h, show mix (groupMap e g) (portMap e β a) (portMap e β v) (e i) =
      portMap e β v (e i) from if_neg fun h' => h ((mem_groupMap e g i).1 h'), portMap_apply]

omit [Fintype I] [Fintype I'] in
theorem readerMap_iff (F : B → (∀ i, V i) → Option T) (b : B) (g : Finset I) (a v : ∀ i, V i) (t : T) :
    readerMap e β τ F b (mix (groupMap e g) (portMap e β a) (portMap e β v)) = some (τ t) ↔
      F b (mix g a v) = some t := by
  unfold readerMap
  rw [← portMap_mix, Equiv.symm_apply_apply]
  cases F b (mix g a v) <;> simp

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem covers_transport (Δ : Set (Finset I)) (g : Finset I) :
    Covers (groupMap e '' Δ) (groupMap e g) ↔ Covers Δ g := by
  constructor
  · intro h d hd
    obtain ⟨j, hj, hg⟩ := h _ ⟨d, hd, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, (mem_groupMap e d i).1 hj, (mem_groupMap e g i).1 hg⟩
  · rintro h _ ⟨d, hd, rfl⟩
    obtain ⟨i, hi, hg⟩ := h d hd
    exact ⟨e i, (mem_groupMap e d i).2 hi, (mem_groupMap e g i).2 hg⟩

omit [Fintype I] [Fintype I'] in
theorem works_transport (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T)) (Δ : Set (Finset I))
    (g : Finset I) :
    Works (readerMap e β τ F) (rowMap e β τ '' rows) (groupMap e '' Δ) (groupMap e g) ↔ Works F rows Δ g := by
  refine and_congr (covers_transport e Δ g) ⟨fun h r hr => ?_, ?_⟩
  · exact (readerMap_iff e β τ F r.context g r.donor r.recipient r.target).1 (h _ ⟨r, hr, rfl⟩)
  · rintro h _ ⟨r, hr, rfl⟩
    exact (readerMap_iff e β τ F r.context g r.donor r.recipient r.target).2 (h r hr)

theorem witness_transport (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T)) (Δ C : Set (Finset I))
    (g : Finset I) :
    Witness (readerMap e β τ F) (rowMap e β τ '' rows) (groupMap e '' Δ) (groupMap e '' C) (groupMap e g) ↔
      Witness F rows Δ C g := by
  refine and_congr ?_ (and_congr (groupMap_injective e).mem_set_image (works_transport e β τ F rows Δ g))
  rw [proper_iff_card, proper_iff_card, groupMap_card, Fintype.card_congr e]

theorem properCost_transport (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T)) (Δ C : Set (Finset I)) :
    properCost (rowMap e β τ '' rows) (readerMap e β τ F) (groupMap e '' Δ) (groupMap e '' C) =
      properCost rows F Δ C := by
  unfold properCost
  congr 1
  ext n
  constructor
  · rintro ⟨g', hg', hn⟩
    obtain ⟨g, rfl⟩ := groupMap_surjective e g'
    exact ⟨g, (witness_transport e β τ F rows Δ C g).1 hg', by rw [hn, groupMap_card]⟩
  · rintro ⟨g, hg, hn⟩
    exact ⟨groupMap e g, (witness_transport e β τ F rows Δ C g).2 hg, by rw [hn, groupMap_card]⟩

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem rows_transport (p : Profile I V K B T) : (profileMap e β τ p).rows = rowMap e β τ '' p.rows := by
  ext r
  constructor
  · rintro ⟨k, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨k, v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, v, hv, rfl⟩, rfl⟩
    exact ⟨k, _, ⟨v, hv, rfl⟩, rfl⟩

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
theorem layers_transport (p : Profile I V K B T) (k : K) :
    layers (profileMap e β τ p) k = portMap e β '' layers p k :=
  (Set.image_insert_eq (f := portMap e β) (a := p.donor k) (s := p.recipients k)).symm

omit [Fintype I] [Fintype I'] in
theorem closed_transport (p : Profile I V K B T) (g : Finset I) :
    ClosedMask (layers (profileMap e β τ p)) (groupMap e g) ↔ ClosedMask (layers p) g := by
  constructor
  · intro h k u v hu hv
    have h1 := h k (portMap e β u) (portMap e β v)
    rw [layers_transport, ← portMap_mix] at h1
    exact (portMap e β).injective.mem_set_image.1 (h1 ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩)
  · intro h k u' v' hu hv
    rw [layers_transport] at hu hv ⊢
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    rw [← portMap_mix]
    exact ⟨_, h k u v hu hv, rfl⟩

theorem atom_transport (p : Profile I V K B T) (i : I) :
    atom (layers (profileMap e β τ p)) (e i) = groupMap e (atom (layers p) i) := by
  ext j'
  obtain ⟨j, rfl⟩ := e.surjective j'
  rw [mem_groupMap, mem_atom, mem_atom]
  constructor
  · intro h g hg
    have h1 := h (groupMap e g) ((closed_transport e β τ p g).2 hg)
    rwa [mem_groupMap, mem_groupMap] at h1
  · intro h g' hg'
    obtain ⟨g, rfl⟩ := groupMap_surjective e g'
    rw [mem_groupMap, mem_groupMap]
    exact h g ((closed_transport e β τ p g).1 hg')

theorem atoms_transport (p : Profile I V K B T) (A : Finset I) :
    groupMap e A ∈ atoms (layers (profileMap e β τ p)) ↔ A ∈ atoms (layers p) := by
  rw [mem_atoms, mem_atoms]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [atom_transport] at hj
    exact ⟨i, groupMap_injective e hj⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e i, atom_transport e β τ p i⟩

theorem localWorks_transport (p : Profile I V K B T) (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A S : Finset I) :
    LocalWorks (profileMap e β τ p) (readerMap e β τ F) (groupMap e '' Δ) (groupMap e A) (groupMap e S) ↔
      LocalWorks p F Δ A S := by
  have h1 : (univ \ groupMap e A) ∪ groupMap e S = groupMap e ((univ \ A) ∪ S) := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_groupMap]
  unfold LocalWorks
  rw [h1, covers_transport]
  refine and_congr map_subset_map (and_congr Iff.rfl ⟨fun h k v hv hs => ?_, ?_⟩)
  · refine (readerMap_iff e β τ F (p.ctx k) S (p.donor k) v (p.target k)).1 (h k _ ⟨v, hv, rfl⟩ fun j hj => ?_)
    obtain ⟨i, rfl⟩ := e.surjective j
    show portMap e β v (e i) = portMap e β (p.donor k) (e i)
    rw [portMap_apply, portMap_apply, hs i fun hi => hj ((mem_groupMap e A i).2 hi)]
  · rintro h k _ ⟨v, hv, rfl⟩ hs
    refine (readerMap_iff e β τ F (p.ctx k) S (p.donor k) v (p.target k)).2 (h k v hv fun i hi => ?_)
    have h2 : portMap e β v (e i) = portMap e β (p.donor k) (e i) :=
      hs (e i) fun h' => hi ((mem_groupMap e A i).1 h')
    rw [portMap_apply, portMap_apply] at h2
    exact (β i).injective h2

theorem localCost_transport (p : Profile I V K B T) (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A : Finset I) :
    localCost (profileMap e β τ p) (readerMap e β τ F) (groupMap e '' Δ) (groupMap e A) = localCost p F Δ A := by
  unfold localCost
  congr 1
  ext n
  constructor
  · rintro ⟨S', hS', hn⟩
    obtain ⟨S, rfl⟩ := groupMap_surjective e S'
    exact ⟨S, (localWorks_transport e β τ p F Δ A S).1 hS', by rw [← hn, groupMap_card]⟩
  · rintro ⟨S, hS, hn⟩
    exact ⟨groupMap e S, (localWorks_transport e β τ p F Δ A S).2 hS, by rw [groupMap_card, hn]⟩

omit [Fintype I] [Fintype I'] in
theorem leastWork_transport (p : Profile I V K B T) (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) :
    leastWork (profileMap e β τ p) (readerMap e β τ F) (groupMap e '' Δ) = leastWork p F Δ := by
  unfold leastWork
  rw [rows_transport]
  congr 1
  ext n
  constructor
  · rintro ⟨g', hg', hn⟩
    obtain ⟨g, rfl⟩ := groupMap_surjective e g'
    exact ⟨g, (works_transport e β τ F p.rows Δ g).1 hg', by rw [← hn, groupMap_card]⟩
  · rintro ⟨g, hg, hn⟩
    exact ⟨groupMap e g, (works_transport e β τ F p.rows Δ g).2 hg, by rw [groupMap_card, hn]⟩

end Transport

end
end LTIntRelease.LTInt.Ch7
