/- Chapter 7, Section 7.4: auxiliary lemmas (the control rows, the minima, the restored groups, the rectangular
case, relations preserved by the continuation). -/
import LTIntRelease.Chapter07.Section04.Definitions

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section

section Working
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {K B T : Type*}

theorem proper_iff_card {g : Finset I} : Proper g ↔ 0 < g.card ∧ g.card < Fintype.card I := by
  refine and_congr card_pos.symm ⟨fun h => ?_, fun h e => ?_⟩
  · exact lt_of_le_of_ne (card_le_univ g) fun e => h ((card_eq_iff_eq_univ g).1 e)
  · rw [e, card_univ] at h
    exact lt_irrefl _ h

variable {p : Profile I V K B T} {F : B → (∀ i, V i) → Option T} {Δ : Set (Finset I)}

namespace WorkingSetup
variable (h : WorkingSetup p F Δ)
include h

/-- The full control gives the target on the donor itself. -/
theorem control (k : K) : F (p.ctx k) (p.donor k) = some (p.target k) := by
  obtain ⟨v, hv⟩ := h.recipients_nonempty k
  have h1 := ((profile_work_iff p F Δ univ).1 h.full).2 k v hv
  rwa [mix_univ] at h1

theorem works_augmented (g : Finset I) : Works F p.augmented.rows Δ g ↔ Works F p.rows Δ g :=
  augment_control_iff p F Δ g h.control

theorem local_augmented (A S : Finset I) : LocalWorks p.augmented F Δ A S ↔ LocalWorks p F Δ A S := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun k v hv => h3 k v (Set.mem_insert_of_mem _ hv)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun k v hv hs => ?_⟩
    rcases (show v = p.donor k ∨ v ∈ p.recipients k from hv) with e | e
    · show F (p.ctx k) (mix S (p.donor k) v) = some (p.target k)
      rw [e, mix_self]
      exact h.control k
    · exact h3 k v e hs

theorem empty_not_works : ¬ Works F p.rows Δ ∅ := by
  intro h0
  have h1 := (profile_work_iff p F Δ ∅).1 h0
  rcases h.excluded with ⟨d, hd⟩ | ⟨k, l, v, hk, hl, hc, ht⟩
  · obtain ⟨i, _, hi⟩ := h1.1 d hd
    exact not_mem_empty i hi
  · have h2 := h1.2 k v hk
    have h3 := h1.2 l v hl
    rw [mix_empty] at h2 h3
    rw [hc, h3] at h2
    exact ht (Option.some.inj h2).symm

theorem donor_mem (k : K) : p.augmented.donor k ∈ p.augmented.recipients k := Set.mem_insert _ _

theorem local_self (A : Finset I) : LocalWorks p F Δ A A := by
  have h1 := work_project_local p F Δ univ A h.full
  rwa [univ_inter] at h1

theorem localCost_mem (A : Finset I) : ∃ S, LocalWorks p F Δ A S ∧ S.card = localCost p F Δ A :=
  Nat.sInf_mem (s := {n | ∃ S, LocalWorks p F Δ A S ∧ S.card = n}) ⟨_, A, h.local_self A, rfl⟩

theorem leastWork_mem : ∃ g, Works F p.rows Δ g ∧ g.card = leastWork p F Δ :=
  Nat.sInf_mem (s := {n | ∃ g, Works F p.rows Δ g ∧ g.card = n}) ⟨_, univ, h.full, rfl⟩

theorem leastWork_le_card : leastWork p F Δ ≤ Fintype.card I :=
  Nat.sInf_le ⟨univ, h.full, card_univ⟩

/-- A local solution in an atom extends to a working group. -/
theorem extend {A S : Finset I} (hA : A ∈ atoms (layers p)) (hS : LocalWorks p F Δ A S) :
    Works F p.rows Δ ((univ \ A) ∪ S) :=
  (h.works_augmented _).1 (local_extends_work p.augmented F Δ A S h.donor_mem (atom_family_closed hA)
    ((h.local_augmented A S).2 hS))

end WorkingSetup

theorem localCost_le {A S : Finset I} (hS : LocalWorks p F Δ A S) : localCost p F Δ A ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem leastWork_le {g : Finset I} (hg : Works F p.rows Δ g) : leastWork p F Δ ≤ g.card :=
  Nat.sInf_le ⟨g, hg, rfl⟩

theorem mem_localVariants {A S : Finset I} :
    (A, S) ∈ localVariants p ↔ A ∈ atoms (layers p) ∧ S ⊆ A ∧ S ≠ A := by
  unfold localVariants
  rw [mem_biUnion]
  constructor
  · rintro ⟨A', hA', hm⟩
    obtain ⟨S', hS', e⟩ := mem_image.1 hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    subst e1
    subst e2
    exact ⟨hA', mem_powerset.1 (mem_of_mem_erase hS'), ne_of_mem_erase hS'⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨A, h1, mem_image.2 ⟨S, mem_erase.2 ⟨h3, mem_powerset.2 h2⟩, rfl⟩⟩

theorem localVariants_card : (localVariants p).card ≤ ∑ A ∈ atoms (layers p), (2 ^ A.card - 1) := by
  unfold localVariants
  refine card_biUnion_le.trans (sum_le_sum fun A _ => card_image_le.trans ?_)
  rw [card_erase_of_mem (mem_powerset.2 (Subset.refl A)), card_powerset]

/-- A proper group misses an index; the restored group `(I ∖ A) ∪ S` is proper for a proper part `S` of `A`. -/
theorem restored_proper (h : WorkingSetup p F Δ) {A S : Finset I} (hA : A ∈ atoms (layers p))
    (hS : LocalWorks p F Δ A S) (hne : S ≠ A) : Proper ((univ \ A) ∪ S) := by
  refine ⟨nonempty_iff_ne_empty.2 fun e => h.empty_not_works (e ▸ h.extend hA hS), fun e => hne ?_⟩
  refine Subset.antisymm hS.1 fun i hi => ?_
  have h1 : i ∈ (univ \ A) ∪ S := by
    rw [e]
    exact mem_univ i
  exact (mem_union.1 h1).resolve_left fun h2 => (mem_sdiff.1 h2).2 hi

theorem exists_missing {g : Finset I} (hg : g ≠ univ) : ∃ i, i ∉ g := by
  by_contra hn
  push_neg at hn
  exact hg (eq_univ_iff_forall.2 hn)

/-- Restoring all atoms except `A` in `g` gives `(I ∖ A) ∪ (g ∩ A)`. -/
theorem restore_others (D : K → Set (∀ i, V i)) {A : Finset I} (hA : A ∈ atoms D) (g : Finset I) :
    g ∪ ((atoms D).erase A).biUnion id = (univ \ A) ∪ (g ∩ A) := by
  ext i
  simp only [mem_union, mem_biUnion, mem_erase, id_eq, mem_sdiff, mem_univ, true_and, mem_inter]
  constructor
  · rintro (hg | ⟨A', ⟨hne, hA'⟩, hi⟩)
    · by_cases hiA : i ∈ A
      · exact Or.inr ⟨hg, hiA⟩
      · exact Or.inl hiA
    · exact Or.inl fun hiA => disjoint_left.1 (atom_family_disjoint D A' hA' A hA hne) hi hiA
  · rintro (hi | ⟨hg, _⟩)
    · exact Or.inr ⟨atom D i, ⟨fun e => hi (e ▸ self_mem_atom D i), (mem_atoms D _).2 ⟨i, rfl⟩⟩,
        self_mem_atom D i⟩
    · exact Or.inl hg

end Working

section Rectangular
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {B T : Type*}
  {R : Set (∀ i, V i)} {sig : B → (∀ i, V i) → T}

/-- If all atoms are singletons, every mask is closed on the natural domain. -/
theorem product_mix_mem (hat : ∀ A ∈ atoms (layers (productProfile R sig)), A.card = 1) (b : B) (g : Finset I)
    {x y : ∀ i, V i} (hx : x ∈ R) (hy : y ∈ R) : mix g x y ∈ R := by
  have h1 : ∀ i, atom (layers (productProfile R sig)) i = {i} := fun i => by
    obtain ⟨j, hj⟩ := card_eq_one.1 (hat _ ((mem_atoms _ _).2 ⟨i, rfl⟩))
    have h2 := self_mem_atom (layers (productProfile R sig)) i
    rw [hj] at h2 ⊢
    rw [mem_singleton.1 h2]
  have h2 : ClosedMask (layers (productProfile R sig)) g := (closed_iff_union_atoms _ g).2 fun i hi => by
    rw [h1 i]
    exact singleton_subset_iff.2 hi
  rcases h2 (b, ⟨x, hx⟩) x y (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy) with e | e
  · have e' : mix g x y = x := e
    rw [e']
    exact hx
  · exact e

/-- Inessential coordinates can be changed one after another without changing the signature. -/
theorem sig_eq_of_essential (hat : ∀ A ∈ atoms (layers (productProfile R sig)), A.card = 1) {g : Finset I}
    (hg : ∀ i, Essential R sig i → i ∈ g) (b : B) {x y : ∀ i, V i} (hx : x ∈ R) (hy : y ∈ R)
    (hxy : ∀ i ∈ g, x i = y i) : sig b x = sig b y := by
  have h1 : ∀ s : Finset I, sig b (mix s x y) = sig b y := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [mix_empty]
    | @insert i s hi ih =>
        rw [← ih]
        by_contra hne
        have hdiff : ∀ j, j ≠ i → mix (insert i s) x y j = mix s x y j := fun j hj => by
          by_cases hjs : j ∈ s
          · simp [mix, hjs]
          · simp [mix, hjs, hj]
        have hi' : i ∈ g := hg i ⟨b, _, product_mix_mem hat b _ hx hy, _, product_mix_mem hat b _ hx hy, hdiff, hne⟩
        refine hne (congrArg (sig b) (funext fun j => ?_))
        by_cases hj : j = i
        · subst hj
          simp [mix, hi, hxy j hi']
        · exact hdiff j hj
  have h2 := h1 univ
  rwa [mix_univ] at h2

end Rectangular

/-- A relation preserved by every operator together with definedness is preserved by their composition. -/
theorem runSteps_rel {W : Type*} {E : W → W → Prop} : ∀ (l : List (W → Option W)),
    (∀ f ∈ l, ∀ u v, E u v → Option.Rel E (f u) (f v)) → ∀ u v, E u v → Option.Rel E (runSteps l u) (runSteps l v)
  | [], _, _, _, h => Option.Rel.some h
  | f :: l, hl, u, v, h => by
      have h1 := hl f (List.mem_cons_self) u v h
      show Option.Rel E ((f u).bind (runSteps l)) ((f v).bind (runSteps l))
      generalize f u = a at h1 ⊢
      generalize f v = b at h1 ⊢
      cases h1 with
      | some h2 => exact runSteps_rel l (fun f' hf' => hl f' (List.mem_cons_of_mem _ hf')) _ _ h2
      | none => exact Option.Rel.none

end
end LTIntRelease.LTInt.Ch7
