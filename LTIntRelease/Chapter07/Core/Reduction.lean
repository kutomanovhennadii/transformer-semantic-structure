/- Semantic invariants and carriers.
In the paper: Section 7.4.
Related paper statements: Lemma 714, Definition 716, Corollary 719, Definition 721, Theorem 722. -/
import LTIntRelease.Chapter07.Core.AtomicLocalization

namespace LTIntRelease.LTInt.P06

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {V : I → Type*} {K B T : Type*}

noncomputable def atoms (D : K → Set (∀ i, V i)) : Finset (Finset I) :=
  Finset.univ.image (atom D)

theorem mem_atoms (D : K → Set (∀ i, V i)) (A : Finset I) :
    A ∈ atoms D ↔ ∃ i, atom D i = A := by
  simp [atoms]

/- Paper: Lemma 714 "The finest common partition" (Section 7.4). -/
theorem atom_family_disjoint (D : K → Set (∀ i, V i)) :
    ∀ A ∈ atoms D, ∀ B ∈ atoms D, A ≠ B → Disjoint A B := by
  intro A hA B hB hne
  obtain ⟨i,rfl⟩ := (mem_atoms D A).mp hA
  obtain ⟨j,rfl⟩ := (mem_atoms D B).mp hB
  exact (atom_disjoint_or_equal D i j).resolve_right hne

/- Paper: Lemma 714 "The finest common partition" (Section 7.4). -/
theorem atom_family_cover (D : K → Set (∀ i, V i)) :
    (atoms D).biUnion id = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
  exact ⟨atom D i, (mem_atoms D _).mpr ⟨i,rfl⟩,self_mem_atom D i⟩

theorem atom_family_closed {D : K → Set (∀ i, V i)} {A : Finset I}
    (hA : A ∈ atoms D) : ClosedMask D A := by
  obtain ⟨i,rfl⟩ := (mem_atoms D A).mp hA
  exact atom_closed D i

-- General additive cardinality on a finite disjoint family.

theorem card_disjoint_biUnion {J : Type*} [DecidableEq J]
    (U : Finset J) (f : J → Finset I)
    (hd : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (f a) (f b)) :
    (U.biUnion f).card = ∑ a ∈ U, (f a).card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
      have hd' : Disjoint (f a) (U.biUnion f) := by
        apply Finset.disjoint_left.mpr
        intro i hi hmem
        obtain ⟨b,hb,hib⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.disjoint_left.mp
          (hd a (by simp) b (Finset.mem_insert_of_mem hb)
            (fun e => ha (e.symm ▸ hb))) hi hib
      rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd',
        Finset.sum_insert ha,
        ih (fun b hb c hc hn => hd b (Finset.mem_insert_of_mem hb)
          c (Finset.mem_insert_of_mem hc) hn)]

/- Paper: Corollary 719 "Bounds on the minimal size" (Section 7.4). -/
theorem atom_projection_card (D : K → Set (∀ i, V i)) (g : Finset I) :
    g.card = ∑ A ∈ atoms D, (g ∩ A).card := by
  classical
  have hu : (atoms D).biUnion (fun A => g ∩ A) = g := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    refine ⟨fun ⟨_,_,hi,_⟩ => hi,fun hi => ?_⟩
    exact ⟨atom D i,(mem_atoms D _).mpr ⟨i,rfl⟩,hi,self_mem_atom D i⟩
  conv_lhs => rw [← hu]
  apply card_disjoint_biUnion
  intro A hA B hB hne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp (atom_family_disjoint D A hA B hB hne)
    (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2

/- Paper: Corollary 719 "Bounds on the minimal size" (Section 7.4). -/
theorem local_cost_lower (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (g : Finset I) (ell : Finset I → ℕ)
    (hw : Works F p.rows Δ g)
    (hl : ∀ A ∈ atoms p.recipients, ∀ S,
      LocalWorks p F Δ A S → ell A ≤ S.card) :
    ∑ A ∈ atoms p.recipients, ell A ≤ g.card := by
  rw [atom_projection_card p.recipients g]
  exact Finset.sum_le_sum fun A hA => hl A hA _ (work_project_local p F Δ g A hw)

/- Paper: Corollary 719 "Bounds on the minimal size" (Section 7.4). -/
theorem local_cost_upper (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A S : Finset I) (ha : ∀ k, p.donor k ∈ p.recipients k)
    (hA : A ∈ atoms p.recipients) (hl : LocalWorks p F Δ A S) :
    ∃ g, Works F p.rows Δ g ∧
      g.card = Fintype.card I - (A.card - S.card) := by
  refine ⟨(Finset.univ \ A) ∪ S,
    local_extends_work p F Δ A S ha (atom_family_closed hA) hl,?_⟩
  have hd : Disjoint (Finset.univ \ A) S := by
    apply Finset.disjoint_left.mpr
    intro i hi hs
    exact (Finset.mem_sdiff.mp hi).2 (hl.1 hs)
  rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff (Finset.subset_univ A),
    Finset.card_univ]
  have h1 := Finset.card_le_card hl.1
  have h2 := Finset.card_le_card (Finset.subset_univ A)
  rw [Finset.card_univ] at h2
  omega

-- A work set exists by the verified full control.
-- Minimum is defined over the actual finite masks, including the control.

/- Paper: Definition 716 "Local solutions and cost" (Section 7.4). -/
noncomputable def workMasks (F : B → (∀ i, V i) → Option T)
    (p : Profile I V K B T) (Δ : Set (Finset I)) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (Works F p.rows Δ)

/- Paper: Definition 716 "Local solutions and cost" (Section 7.4). -/
noncomputable def localMasks (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A : Finset I) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (LocalWorks p F Δ A)

theorem mem_workMasks (F : B → (∀ i, V i) → Option T)
    (p : Profile I V K B T) (Δ : Set (Finset I)) (g : Finset I) :
    g ∈ workMasks F p Δ ↔ Works F p.rows Δ g := by
  classical
  simp [workMasks]

theorem mem_localMasks (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A S : Finset I) : S ∈ localMasks p F Δ A ↔ LocalWorks p F Δ A S := by
  classical
  simp [localMasks]

/- Paper: Definition 716 "Local solutions and cost" (Section 7.4);
   Corollary 719 "Bounds on the minimal size" (Section 7.4). -/
theorem local_min_exists (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (A : Finset I) (hfull : Works F p.rows Δ Finset.univ) :
    ∃ S, LocalWorks p F Δ A S ∧
      ∀ S', LocalWorks p F Δ A S' → S.card ≤ S'.card := by
  classical
  let M := (localMasks p F Δ A).image Finset.card
  have hA : LocalWorks p F Δ A A := by
    simpa using work_project_local p F Δ Finset.univ A hfull
  have hn : M.Nonempty := ⟨A.card,Finset.mem_image.mpr
    ⟨A,(mem_localMasks _ _ _ _ _).mpr hA,rfl⟩⟩
  obtain ⟨S,hS,he⟩ := Finset.mem_image.mp (Finset.min'_mem M hn)
  refine ⟨S,(mem_localMasks _ _ _ _ _).mp hS,?_⟩
  intro S' hS'
  rw [he]
  exact Finset.min'_le M _ (Finset.mem_image.mpr
    ⟨S',(mem_localMasks _ _ _ _ _).mpr hS',rfl⟩)

/- Paper: Definition 716 "Local solutions and cost" (Section 7.4);
   Corollary 719 "Bounds on the minimal size" (Section 7.4). -/
theorem work_min_exists (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (hfull : Works F p.rows Δ Finset.univ) :
    ∃ g, Works F p.rows Δ g ∧ ∀ h, Works F p.rows Δ h → g.card ≤ h.card := by
  classical
  let M := (workMasks F p Δ).image Finset.card
  have hn : M.Nonempty := ⟨(Finset.univ : Finset I).card,Finset.mem_image.mpr
    ⟨Finset.univ,(mem_workMasks _ _ _ _).mpr hfull,rfl⟩⟩
  obtain ⟨g,hg,he⟩ := Finset.mem_image.mp (Finset.min'_mem M hn)
  refine ⟨g,(mem_workMasks _ _ _ _).mp hg,?_⟩
  intro h hh
  rw [he]
  exact Finset.min'_le M _ (Finset.mem_image.mpr
    ⟨h,(mem_workMasks _ _ _ _).mpr hh,rfl⟩)

-- Full statement: choose local minimum and global minimum; the upper bound
-- holds for every atom, hence for the largest single saving.

/- Paper: Corollary 719 "Bounds on the minimal size" (Section 7.4). -/
theorem n5_cost_bounds (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (ha : ∀ k,p.donor k ∈ p.recipients k)
    (hfull : Works F p.rows Δ Finset.univ) :
    ∃ (s : Finset I → Finset I) (g : Finset I),
      (∀ A,LocalWorks p F Δ A (s A) ∧
        ∀ S, LocalWorks p F Δ A S → (s A).card ≤ S.card) ∧
      Works F p.rows Δ g ∧
      (∀ h, Works F p.rows Δ h → g.card ≤ h.card) ∧
      (∑ A ∈ atoms p.recipients,(s A).card) ≤ g.card ∧
      ∀ A ∈ atoms p.recipients,
        g.card ≤ Fintype.card I - (A.card - (s A).card) := by
  classical
  choose s hs using fun A => local_min_exists p F Δ A hfull
  obtain ⟨g,hg,hmin⟩ := work_min_exists p F Δ hfull
  refine ⟨s,g,hs,hg,hmin,local_cost_lower p F Δ g _ hg
    (fun A _ S hS => (hs A).2 S hS),?_⟩
  intro A hA
  obtain ⟨h,hh,he⟩ := local_cost_upper p F Δ A (s A) ha hA (hs A).1
  rw [← he]
  exact hmin h hh

-- All work masks are determined by their projections; recovering full
-- atoms preserves work.  A reduction is a set of removed physical ports,
-- necessarily partitioned over the distinct atoms.

def ReductionWorks (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (removed : Finset I) : Prop :=
  Works F p.rows Δ (Finset.univ \ removed)

theorem restore_atom (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (ha : ∀ k,p.donor k ∈ p.recipients k)
    (removed A : Finset I) (hA : A ∈ atoms p.recipients)
    (hw : ReductionWorks p F Δ removed) :
    ReductionWorks p F Δ (removed \ A) := by
  unfold ReductionWorks at hw ⊢
  have he : Finset.univ \ (removed \ A) = (Finset.univ \ removed) ∪ A := by
    ext i
    by_cases hi : i ∈ removed <;> by_cases hia : i ∈ A <;> simp [hi,hia]
  rw [he]
  exact work_add_closed p F Δ _ _ ha (atom_family_closed hA) hw

-- Vertices: the atom and its retained proper subset, with exact local test.

/- Paper: Definition 721 "Vertices of reductions" (Section 7.4). -/
def Vertex (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I)) :=
  {q : Finset I × Finset I // q.1 ∈ atoms p.recipients ∧
    LocalWorks p F Δ q.1 q.2 ∧ q.2 ≠ q.1}

variable (p : Profile I V K B T)

variable (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))

def removedBy (W : Finset (Vertex p F Δ)) : Finset I :=
  W.biUnion fun q => q.val.1 \ q.val.2

/- Paper: Definition 721 "Vertices of reductions" (Section 7.4);
   Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
def keptBy (W : Finset (Vertex p F Δ)) : Finset I :=
  Finset.univ \ removedBy p F Δ W

/- Paper: Definition 721 "Vertices of reductions" (Section 7.4);
   Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
def OnePerAtom (W : Finset (Vertex p F Δ)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a.val.1 = b.val.1 → a = b

/- Paper: Definition 721 "Vertices of reductions" (Section 7.4);
   Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
def Compatible (W : Finset (Vertex p F Δ)) : Prop :=
  OnePerAtom p F Δ W ∧ Works F p.rows Δ (keptBy p F Δ W)

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem vertex_removed_disjoint
    (W : Finset (Vertex p F Δ)) (hW : OnePerAtom p F Δ W) :
    ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      Disjoint (a.val.1 \ a.val.2) (b.val.1 \ b.val.2) := by
  intro a ha b hb hn
  have hab : a.val.1 ≠ b.val.1 := fun he => hn (hW a ha b hb he)
  have hd := atom_family_disjoint p.recipients a.val.1 a.property.1
    b.val.1 b.property.1 hab
  exact Finset.disjoint_left.mpr fun i hi hj =>
    Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem saving_eq (W : Finset (Vertex p F Δ)) (hW : OnePerAtom p F Δ W) :
    (keptBy p F Δ W).card =
      Fintype.card I - ∑ q ∈ W, (q.val.1.card - q.val.2.card) := by
  classical
  unfold keptBy removedBy
  rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,
    card_disjoint_biUnion W _ (vertex_removed_disjoint p F Δ W hW)]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact Finset.card_sdiff q.property.2.1.1

-- Restoring exactly one chosen atom (not an arbitrary port).

theorem compatible_erase [DecidableEq (Vertex p F Δ)]
    (ha : ∀ k,p.donor k ∈ p.recipients k)
    (W : Finset (Vertex p F Δ)) (q : Vertex p F Δ)
    (hq : q ∈ W) (hw : Compatible p F Δ W) :
    Compatible p F Δ (W.erase q) := by
  classical
  have he : removedBy p F Δ (W.erase q) =
      removedBy p F Δ W \ q.val.1 := by
    ext i
    simp only [removedBy,Finset.mem_biUnion,Finset.mem_erase,Finset.mem_sdiff]
    constructor
    · rintro ⟨a,⟨han,haW⟩,hi,his⟩
      refine ⟨⟨a,haW,hi,his⟩,?_⟩
      intro hiq
      have hd := atom_family_disjoint p.recipients a.val.1 a.property.1
        q.val.1 q.property.1 (fun e => han (hw.1 a haW q hq e))
      exact Finset.disjoint_left.mp hd hi hiq
    · rintro ⟨⟨a,haW,hi,his⟩,hiq⟩
      refine ⟨a,⟨?_,haW⟩,hi,his⟩
      intro e
      subst a
      exact hiq hi
  refine ⟨fun a ha' b hb' e => hw.1 a
    (Finset.mem_erase.mp ha').2 b (Finset.mem_erase.mp hb').2 e,?_⟩
  have h := restore_atom p F Δ ha (removedBy p F Δ W) q.val.1 q.property.1 hw.2
  simpa [keptBy,he,ReductionWorks] using h

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem compatible_subset [DecidableEq (Vertex p F Δ)]
    (ha : ∀ k,p.donor k ∈ p.recipients k)
    (W U : Finset (Vertex p F Δ)) (hu : U ⊆ W)
    (hw : Compatible p F Δ W) :
    Compatible p F Δ U := by
  classical
  induction W using Finset.strongInductionOn generalizing U with
  | _ W ih =>
      by_cases he : U = W
      · simpa [he] using hw
      · have hdiff : ∃ q ∈ W, q ∉ U := by
          by_contra hn
          push_neg at hn
          exact he (Finset.Subset.antisymm hu hn)
        obtain ⟨q,hq,hqu⟩ := hdiff
        have hsub : U ⊆ W.erase q := by
          intro a ha'
          exact Finset.mem_erase.mpr ⟨fun e => hqu (e ▸ ha'),hu ha'⟩
        have hs : W.erase q ⊂ W := Finset.erase_ssubset hq
        exact ih _ hs U hsub (compatible_erase p F Δ ha W q hq hw)

-- Generic hereditary forbidden-face representation, no extra oracle.

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
def MinimalForbidden {J : Type*} [DecidableEq J]
    (ok : Finset J → Prop) (B : Finset J) : Prop :=
  ¬ ok B ∧ ∀ U ⊂ B, ok U

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem forbidden_faces_iff {J : Type*} [DecidableEq J]
    (ok : Finset J → Prop)
    (hered : ∀ U W : Finset J, U ⊆ W → ok W → ok U)
    (W : Finset J) :
    ok W ↔ ¬ ∃ B ⊆ W, MinimalForbidden ok B := by
  classical
  constructor
  · intro hw h
    obtain ⟨B,hB,hbad,_⟩ := h
    exact hbad (hered B W hB hw)
  · intro h
    by_contra hn
    have aux : ∀ S : Finset J, ¬ ok S → ∃ B ⊆ S, MinimalForbidden ok B := by
      intro S
      induction S using Finset.strongInductionOn with
      | _ S ih =>
          intro hs
          by_cases he : ∀ U ⊂ S, ok U
          · exact ⟨S,Finset.Subset.refl _,hs,he⟩
          · push_neg at he
            obtain ⟨U,hu,hU⟩ := he
            obtain ⟨B,hB,hbad⟩ := ih U hu hU
            exact ⟨B,hB.trans (Finset.ssubset_iff_subset_ne.mp hu).1,hbad⟩
    exact h (aux W hn)

end LTIntRelease.LTInt.P06

