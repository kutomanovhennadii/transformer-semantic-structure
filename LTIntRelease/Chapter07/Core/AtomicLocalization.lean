/- Semantic invariants and carriers.
In the paper: Sections 7.3, 7.4.
Related paper statements: Definition 704, Definition 712, Lemma 714, Definition 716, Theorem 718. -/
import LTIntRelease.Chapter07.Core.Localization

namespace LTIntRelease.LTInt.P06

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}

variable {K : Type*}

/- Paper: Definition 712 "Working group" (Section 7.4). -/
def ClosedMask (D : K → Set (∀ i, V i)) (g : Finset I) : Prop :=
  ∀ k u v, u ∈ D k → v ∈ D k → mix g u v ∈ D k

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_empty (D : K → Set (∀ i, V i)) : ClosedMask D ∅ := by
  intro k u v hu hv
  simpa using hv

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_univ (D : K → Set (∀ i, V i)) : ClosedMask D Finset.univ := by
  intro k u v hu hv
  simpa [mix_univ] using hu

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_compl {D : K → Set (∀ i, V i)} {g : Finset I}
    (h : ClosedMask D g) : ClosedMask D (Finset.univ \ g) := by
  intro k u v hu hv
  rw [mix_compl]
  exact h k v u hv hu

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_inter {D : K → Set (∀ i, V i)} {g h : Finset I}
    (hg : ClosedMask D g) (hh : ClosedMask D h) : ClosedMask D (g ∩ h) := by
  intro k u v hu hv
  rw [mix_inter]
  exact hh k _ _ (hg k u v hu hv) hv

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_union {D : K → Set (∀ i, V i)} {g h : Finset I}
    (hg : ClosedMask D g) (hh : ClosedMask D h) : ClosedMask D (g ∪ h) := by
  intro k u v hu hv
  rw [mix_union]
  exact hg k _ _ hu (hh k u v hu hv)

noncomputable def maskInter (gs : Finset (Finset I)) : Finset I := by
  classical
  exact Finset.univ.filter fun j => ∀ g ∈ gs, j ∈ g

theorem mem_maskInter (gs : Finset (Finset I)) (j : I) :
    j ∈ maskInter gs ↔ ∀ g ∈ gs, j ∈ g := by
  classical
  simp [maskInter]

theorem closed_maskInter {D : K → Set (∀ i, V i)}
    (gs : Finset (Finset I)) (h : ∀ g ∈ gs, ClosedMask D g) :
    ClosedMask D (maskInter gs) := by
  classical
  induction gs using Finset.induction_on with
  | empty =>
      have he : maskInter (∅ : Finset (Finset I)) = Finset.univ := by
        ext j
        simp [mem_maskInter]
      rw [he]
      exact closed_univ D
  | @insert g gs hg ih =>
      have he : maskInter (insert g gs) = g ∩ maskInter gs := by
        ext j
        simp [mem_maskInter]
      rw [he]
      exact closed_inter (h g (by simp))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

def inseparable (D : K → Set (∀ i, V i)) (i j : I) : Prop :=
  ∀ g : Finset I, ClosedMask D g → (i ∈ g ↔ j ∈ g)

theorem inseparable_refl (D : K → Set (∀ i, V i)) (i : I) :
    inseparable D i i := fun _ _ => Iff.rfl

theorem inseparable_symm {D : K → Set (∀ i, V i)} {i j : I}
    (h : inseparable D i j) : inseparable D j i := fun g hg => (h g hg).symm

theorem inseparable_trans {D : K → Set (∀ i, V i)} {i j l : I}
    (h : inseparable D i j) (h' : inseparable D j l) :
    inseparable D i l := fun g hg => (h g hg).trans (h' g hg)

noncomputable def atom (D : K → Set (∀ i, V i)) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j => inseparable D i j

theorem mem_atom (D : K → Set (∀ i, V i)) (i j : I) :
    j ∈ atom D i ↔ inseparable D i j := by
  classical
  simp [atom]

theorem self_mem_atom (D : K → Set (∀ i, V i)) (i : I) : i ∈ atom D i :=
  (mem_atom D i i).mpr (inseparable_refl D i)

theorem atom_equal_of_mem {D : K → Set (∀ i, V i)} {i j : I}
    (h : j ∈ atom D i) : atom D i = atom D j := by
  ext l
  rw [mem_atom, mem_atom]
  have e := (mem_atom D i j).mp h
  exact ⟨fun q => inseparable_trans (inseparable_symm e) q,
    fun q => inseparable_trans e q⟩

/- Paper: Definition 712 "Working group" (Section 7.4). -/
theorem atom_disjoint_or_equal (D : K → Set (∀ i, V i)) (i j : I) :
    Disjoint (atom D i) (atom D j) ∨ atom D i = atom D j := by
  classical
  by_cases h : Disjoint (atom D i) (atom D j)
  · exact Or.inl h
  · right
    have hn : (atom D i ∩ atom D j).Nonempty := by
      rw [← Finset.not_disjoint_iff_nonempty_inter]
      exact h
    obtain ⟨l,hl⟩ := hn
    exact (atom_equal_of_mem (Finset.mem_inter.mp hl).1).trans
      (atom_equal_of_mem (Finset.mem_inter.mp hl).2).symm

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem atom_closed (D : K → Set (∀ i, V i)) (i : I) :
    ClosedMask D (atom D i) := by
  classical
  let gs : Finset (Finset I) := Finset.univ.filter fun g => ClosedMask D g ∧ i ∈ g
  have he : atom D i = maskInter gs := by
    ext j
    rw [mem_atom, mem_maskInter]
    constructor
    · intro h g hg
      have h' : ClosedMask D g ∧ i ∈ g := by simpa [gs] using hg
      exact (h g h'.1).mp h'.2
    · intro h g hg
      constructor
      · intro hi
        exact h g (by simp [gs,hg,hi])
      · intro hj
        by_contra hi
        have hc : ClosedMask D (Finset.univ \ g) := closed_compl hg
        have hm : i ∈ Finset.univ \ g := by simp [hi]
        have hj' := h (Finset.univ \ g) (by simp [gs,hc,hm])
        simpa [hj] using hj'
  rw [he]
  apply closed_maskInter
  intro g hg
  exact (show ClosedMask D g ∧ i ∈ g from by simpa [gs] using hg).1

theorem closed_contains_atom {D : K → Set (∀ i, V i)} {g : Finset I}
    (hg : ClosedMask D g) {i : I} (hi : i ∈ g) : atom D i ⊆ g := by
  intro j hj
  exact ((mem_atom D i j).mp hj g hg).mp hi

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_atom_minimal {D : K → Set (∀ i, V i)} {i : I} {g : Finset I}
    (hg : ClosedMask D g) (hs : g ⊆ atom D i) (hn : g.Nonempty) :
    g = atom D i := by
  obtain ⟨j,hj⟩ := hn
  have he := atom_equal_of_mem (hs hj)
  apply Finset.Subset.antisymm hs
  rw [he]
  exact closed_contains_atom hg hj

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem closed_iff_union_atoms (D : K → Set (∀ i, V i)) (g : Finset I) :
    ClosedMask D g ↔ ∀ i ∈ g, atom D i ⊆ g := by
  classical
  refine ⟨fun hg i hi => closed_contains_atom hg hi, ?_⟩
  intro h
  have he : g.biUnion (atom D) = g := by
    ext j
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨i,hi,hj⟩ => h i hi hj, fun hj => ⟨j,hj,self_mem_atom D j⟩⟩
  rw [← he]
  clear h he
  induction g using Finset.induction_on with
  | empty => simpa using closed_empty D
  | @insert i g hi ih =>
      rw [Finset.biUnion_insert]
      exact closed_union (atom_closed D i) ih

-- Product over the distinct atoms: one witness for each i suffices.

/- Paper: Definition 712 "Working group" (Section 7.4);
   Lemma 714 "The finest common partition" (Section 7.4). -/
theorem atom_product (D : K → Set (∀ i, V i)) (k : K)
    (hn : (D k).Nonempty) (z : ∀ i, V i) :
    z ∈ D k ↔ ∀ i, ∃ u ∈ D k, ∀ j ∈ atom D i, u j = z j := by
  classical
  constructor
  · intro hz i
    exact ⟨z,hz,fun _ _ => rfl⟩
  · intro h
    have aux : ∀ s : Finset I, ∃ w ∈ D k, ∀ j ∈ s, w j = z j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          obtain ⟨w,hw⟩ := hn
          exact ⟨w,hw,by simp⟩
      | @insert i s hi ih =>
          obtain ⟨w,hw,hwz⟩ := ih
          obtain ⟨u,hu,huz⟩ := h i
          refine ⟨mix (atom D i) u w, atom_closed D i k u w hu hw, ?_⟩
          intro j hj
          by_cases ha : j ∈ atom D i
          · simpa [mix,ha] using huz j ha
          · have hjs : j ∈ s := by
              rcases Finset.mem_insert.mp hj with he | he
              · subst j
                exact False.elim (ha (self_mem_atom D i))
              · exact he
            simpa [mix,ha] using hwz j hjs
    obtain ⟨w,hw,hwe⟩ := aux Finset.univ
    have he : w = z := funext fun j => hwe j (Finset.mem_univ j)
    simpa [he] using hw

variable {B T : Type*}

/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
structure Profile (I : Type*) (V : I → Type*) (K B T : Type*) where
  ctx : K → B
  donor : K → (∀ i, V i)
  target : K → T
  recipients : K → Set (∀ i, V i)

def Profile.rows (p : Profile I V K B T) : Set (Row I V B T) :=
  {r | ∃ k v, v ∈ p.recipients k ∧
    r = ⟨p.ctx k,p.donor k,v,p.target k⟩}

/- Paper: Definition 712 "Working group" (Section 7.4). -/
def Profile.augmented (p : Profile I V K B T) : Profile I V K B T :=
  {p with recipients := fun k => insert (p.donor k) (p.recipients k)}

theorem profile_work_iff (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (g : Finset I) :
    Works F p.rows Δ g ↔ Covers Δ g ∧
      ∀ k v, v ∈ p.recipients k →
        F (p.ctx k) (mix g (p.donor k) v) = some (p.target k) := by
  constructor
  · rintro ⟨hc,hw⟩
    exact ⟨hc,fun k v hv => hw _ ⟨k,v,hv,rfl⟩⟩
  · rintro ⟨hc,hw⟩
    refine ⟨hc,?_⟩
    intro r hr
    obtain ⟨k,v,hv,rfl⟩ := hr
    exact hw k v hv

/- Paper: Definition 712 "Working group" (Section 7.4). -/
theorem augment_control_iff (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (g : Finset I)
    (hc : ∀ k, F (p.ctx k) (p.donor k) = some (p.target k)) :
    Works F p.augmented.rows Δ g ↔ Works F p.rows Δ g := by
  rw [profile_work_iff,profile_work_iff]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun k v hv => h' k v (Set.mem_insert_of_mem _ hv)⟩
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    intro k v hv
    rcases (show v = p.donor k ∨ v ∈ p.recipients k from hv) with e | he
    · subst v
      simpa [Profile.augmented] using hc k
    · exact h' k v he

/- Paper: Theorem 718 "Existence criterion for a proper group" (Section 7.4). -/
theorem work_add_closed (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (g A : Finset I)
    (ha : ∀ k, p.donor k ∈ p.recipients k)
    (hA : ClosedMask p.recipients A) (hw : Works F p.rows Δ g) :
    Works F p.rows Δ (g ∪ A) := by
  rw [profile_work_iff] at hw ⊢
  refine ⟨covers_mono hw.1 Finset.subset_union_left,?_⟩
  intro k v hv
  rw [mix_union]
  exact hw.2 k _ (hA k _ _ (ha k) hv)

/- Paper: Definition 716 "Local solutions and cost" (Section 7.4). -/
def LocalWorks (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A S : Finset I) : Prop :=
  S ⊆ A ∧ Covers Δ ((Finset.univ \ A) ∪ S) ∧
    ∀ k v, v ∈ p.recipients k →
      (∀ i, i ∉ A → v i = p.donor k i) →
      F (p.ctx k) (mix S (p.donor k) v) = some (p.target k)

theorem work_project_local (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (g A : Finset I)
    (hw : Works F p.rows Δ g) : LocalWorks p F Δ A (g ∩ A) := by
  rw [profile_work_iff] at hw
  refine ⟨Finset.inter_subset_right, covers_mono hw.1 ?_, ?_⟩
  · intro i hi
    by_cases ha : i ∈ A <;> simp [ha,hi]
  · intro k v hv hsame
    have hm : mix (g ∩ A) (p.donor k) v = mix g (p.donor k) v := by
      funext i
      by_cases hi : i ∈ A
      · simp [mix,hi]
      · simp [mix,hi,hsame i hi]
    rw [hm]
    exact hw.2 k v hv

theorem local_extends_work (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (A S : Finset I)
    (ha : ∀ k, p.donor k ∈ p.recipients k)
    (hA : ClosedMask p.recipients A) (hl : LocalWorks p F Δ A S) :
    Works F p.rows Δ ((Finset.univ \ A) ∪ S) := by
  rw [profile_work_iff]
  refine ⟨hl.2.1,?_⟩
  intro k v hv
  rw [Finset.union_comm,mix_union]
  apply hl.2.2 k
  · exact closed_compl hA k _ _ (ha k) hv
  · intro i hi
    simp [mix,hi]

/- Paper: Theorem 718 "Existence criterion for a proper group" (Section 7.4). -/
theorem local_iff_projection (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) (A S : Finset I)
    (ha : ∀ k, p.donor k ∈ p.recipients k)
    (hA : ClosedMask p.recipients A) :
    LocalWorks p F Δ A S ↔
      ∃ g, Works F p.rows Δ g ∧ g ∩ A = S := by
  constructor
  · intro hl
    refine ⟨(Finset.univ \ A) ∪ S,local_extends_work p F Δ A S ha hA hl,?_⟩
    ext i
    by_cases hi : i ∈ A
    · simp [hi]
    · have hs : i ∉ S := fun h => hi (hl.1 h)
      simp [hi,hs]
  · rintro ⟨g,hg,rfl⟩
    exact work_project_local p F Δ g A hg

/- Paper: Theorem 718 "Existence criterion for a proper group" (Section 7.4). -/
theorem proper_work_iff_atom_reduction (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (ha : ∀ k, p.donor k ∈ p.recipients k)
    (hne : ¬ Works F p.rows Δ ∅) :
    (∃ g, Proper g ∧ Works F p.rows Δ g) ↔
    ∃ i S, LocalWorks p F Δ (atom p.recipients i) S ∧
      S ≠ atom p.recipients i := by
  classical
  constructor
  · rintro ⟨g,hg,hw⟩
    have hmissing : ∃ i : I, i ∉ g := by
      by_contra h
      push_neg at h
      apply hg.2
      ext i
      simp [h i]
    obtain ⟨i,hi⟩ := hmissing
    refine ⟨i,g ∩ atom p.recipients i,work_project_local p F Δ g _ hw,?_⟩
    intro he
    have hm : i ∈ g ∩ atom p.recipients i := he.symm ▸ self_mem_atom p.recipients i
    exact hi (Finset.mem_inter.mp hm).1
  · rintro ⟨i,S,hl,hs⟩
    let A := atom p.recipients i
    let g := (Finset.univ \ A) ∪ S
    have hw : Works F p.rows Δ g := local_extends_work p F Δ A S ha (atom_closed _ _) hl
    refine ⟨g,⟨?_,?_⟩,hw⟩
    · by_contra hn
      have he : g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      exact hne (he ▸ hw)
    · intro he
      apply hs
      apply Finset.Subset.antisymm hl.1
      intro j hj
      have hm : j ∈ g := he.symm ▸ Finset.mem_univ j
      have hj' : j ∈ A := hj
      simpa [g,hj'] using hm

end LTIntRelease.LTInt.P06

