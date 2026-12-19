/- Semantic invariants and carriers.
Related numbered paper statements: 412, 415, 425, 426, 430. -/
import LTIntRelease.Chapter07.Core.Counting

import LTIntRelease.Chapter07.Core.SemanticInterface

namespace LTIntRelease.LTInt.P06

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}

variable {K B T : Type*}

-- All singleton masks are closed: the independently verified rectangular
-- relation, not a hypothesis of statistical independence.

/- Paper statements 412 (partial), 415 (partial). -/
theorem rectangular_closed (D : K → Set (∀ i, V i))
    (h : ∀ i, ClosedMask D {i}) (g : Finset I) :
    ClosedMask D g := by
  classical
  induction g using Finset.induction_on with
  | empty => exact closed_empty D
  | @insert i g hi ih =>
    have he : insert i g = {i} ∪ g := by
      ext j
      simp
    rw [he]
    exact closed_union (h i) ih

-- Essential means an actual natural pair in the same fixed context
-- with only this coordinate possibly changed and distinct signatures.

def Essential (D : K → Set (∀ i, V i))
    (sig : K → (∀ i, V i) → T) (i : I) : Prop :=
  ∃ k u v, u ∈ D k ∧ v ∈ D k ∧
    (∀ j, j ≠ i → u j = v j) ∧ sig k u ≠ sig k v

/- Paper statement 412 (partial). -/
theorem rectangular_essential_iff
    (D : K → Set (∀ i, V i))
    (sig : K → (∀ i, V i) → T)
    (hrect : ∀ i, ClosedMask D {i}) (g : Finset I) :
    (∀ k a v, a ∈ D k → v ∈ D k →
      sig k (mix g a v) = sig k a) ↔
    ∀ i, Essential D sig i → i ∈ g := by
  classical
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨k,u,v,hu,hv,he,hne⟩ := hi
    have hm : mix g u v = v := by
      funext j
      by_cases hj : j ∈ g
      · have hjn : j ≠ i := fun e => hn (e ▸ hj)
        simp [mix,hj,he j hjn]
      · simp [mix,hj]
    exact hne (by simpa [hm] using (h k u v hu hv).symm)
  · intro hg k a v ha hv
    have aux : ∀ S : Finset I, (∀ i ∈ S,i ∉ g) →
        sig k (mix S v a) = sig k a := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert i S hi ih =>
        intro hs
        have hi' : i ∉ g := hs i (by simp)
        have hS : ∀ j ∈ S,j ∉ g := fun j hj => hs j (Finset.mem_insert_of_mem hj)
        have hne : ¬ Essential D sig i := fun he => hi' (hg i he)
        have he : insert i S = {i} ∪ S := by
          ext j
          simp
        have hw := rectangular_closed D hrect S k v a hv ha
        have hw' := hrect i k v (mix S v a) hv hw
        have eq : sig k (mix {i} v (mix S v a)) = sig k (mix S v a) := by
          by_contra hn
          apply hne
          refine ⟨k,_,_,hw',hw,?_,hn⟩
          intro j hj
          simp [mix,hj]
        rw [he,mix_union,eq,ih hS]
    have hm : mix (Finset.univ \ g) v a = mix g a v :=
      mix_compl g v a
    rw [← hm]
    apply aux
    intro i hi
    exact (Finset.mem_sdiff.mp hi).2

-- C does not need to be hereditary under arbitrary enlargements.
-- Exactly the one-atom extensions relevant to N5 are required.

/- Paper statement 412 (partial). -/
theorem proper_catalogue_iff_atom (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (C : Finset I → Prop)
    (ha : ∀ k,p.donor k ∈ p.recipients k)
    (hne : ¬ Works F p.rows Δ ∅)
    (hc : ∀ g i, C g → Proper g → i ∉ g →
      C ((Finset.univ \ atom p.recipients i) ∪ (g ∩ atom p.recipients i))) :
    (∃ g,Proper g ∧ C g ∧ Works F p.rows Δ g) ↔
    ∃ i S, LocalWorks p F Δ (atom p.recipients i) S ∧
      S ≠ atom p.recipients i ∧ C ((Finset.univ \ atom p.recipients i) ∪ S) := by
  classical
  constructor
  · rintro ⟨g,hp,hC,hw⟩
    have hm : ∃ i : I,i ∉ g := by
      by_contra hn
      push_neg at hn
      apply hp.2
      ext i
      simp [hn i]
    obtain ⟨i,hi⟩ := hm
    refine ⟨i,g ∩ atom p.recipients i,work_project_local p F Δ g _ hw,?_,hc g i hC hp hi⟩
    intro he
    exact hi (Finset.mem_inter.mp (he.symm ▸ self_mem_atom p.recipients i)).1
  · rintro ⟨i,S,hl,hs,hC⟩
    let A := atom p.recipients i
    let g := (Finset.univ \ A) ∪ S
    have hw := local_extends_work p F Δ A S ha (atom_closed _ _) hl
    refine ⟨g,⟨?_,?_⟩,hC,hw⟩
    · by_cases h : g.Nonempty
      · exact h
      · have he : g = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        exact False.elim (hne (he ▸ hw))
    · intro he
      apply hs
      apply Finset.Subset.antisymm hl.1
      intro j hj
      have hm : j ∈ g := he.symm ▸ Finset.mem_univ j
      have hj' : j ∈ A := hj
      simpa [g,hj'] using hm

-- Fixed full input, not just an arbitrary decoding probe.

/- Paper statement 426 (full). -/
theorem attained_tuple_card_le {X Z Q : Type*} [Fintype X]
    [DecidableEq Z] [DecidableEq Q]
    (z : X → Z) (p : X → Q) (h : ∀ x y,z x = z y → p x = p y) :
    (Finset.univ.image p).card ≤ (Finset.univ.image z).card := by
  classical
  let D := Finset.univ.image z
  have hs : ∀ u : {u // u ∈ D}, ∃ x,z x = u.val := by
    intro u
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp u.property
    exact ⟨x,he⟩
  choose x hx using hs
  let f : {u // u ∈ D} → Q := fun u => p (x u)
  have he : D.attach.image f = Finset.univ.image p := by
    ext q
    constructor
    · intro hq
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨x u,Finset.mem_univ _,rfl⟩
    · intro hq
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      let u : {u // u ∈ D} := ⟨z a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
      exact Finset.mem_image.mpr ⟨u,Finset.mem_attach _ _,h _ _ (hx u)⟩
  rw [← he]
  exact (Finset.card_image_le).trans (by simp [D])

-- Nearest-signature uniqueness under the strict half-gap.

/- Paper statements 425 (partial), 430 (partial). -/
theorem nearest_signature_strict {S E : Type*} [MetricSpace E]
    (P : S → E) (δ : ℝ) (hsep : ∀ s t,s ≠ t → δ ≤ dist (P s) (P t))
    (s : S) (z : E) (h : dist z (P s) < δ / 2) :
    ∀ t,s ≠ t → dist z (P s) < dist z (P t) := by
  intro t hst
  have hgap := hsep s t hst
  have ht := dist_triangle (P s) z (P t)
  rw [dist_comm (P s) z] at ht
  linarith

-- Local and donor errors are combined in the SAME metric.

/- Paper statements 425 (partial), 430 (partial). -/
theorem two_error_bound {E : Type*} [MetricSpace E]
    (z a t : E) (e1 e2 : ℝ) (h1 : dist z a ≤ e1) (h2 : dist a t ≤ e2) :
    dist z t ≤ e1 + e2 :=
  (dist_triangle z a t).trans (add_le_add h1 h2)

-- Per-block bijections commute with substitution; preserving physical
-- grouping and actual reader is a separate requirement.

/- Paper statement 425 (partial). -/
theorem blockwise_mix_transport {V' : I → Type*}
    (e : ∀ i,V i ≃ V' i) (g : Finset I) (a v : ∀ i,V i) :
    (fun i => e i (mix g a v i)) =
      mix g (fun i => e i (a i)) (fun i => e i (v i)) := by
  funext i
  by_cases hi : i ∈ g <;> simp [mix,hi]

end LTIntRelease.LTInt.P06

