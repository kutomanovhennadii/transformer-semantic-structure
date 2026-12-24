/- Semantic invariants and carriers.
In the paper: Sections 7.4, 7.6.
Related paper statements: Definition 721, Theorem 722, Proposition 723, Proposition 724,
  Remark 735. -/
import LTIntRelease.Chapter07.Core.Reduction

namespace LTIntRelease.LTInt.P06

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {V : I → Type*} {K B T : Type*}

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem work_has_reduction (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (g : Finset I) (hw : Works F p.rows Δ g) :
    ∃ W : Finset (Vertex p F Δ), Compatible p F Δ W ∧ keptBy p F Δ W = g := by
  classical
  let As := (atoms p.recipients).filter fun A => g ∩ A ≠ A
  let v : {A // A ∈ As} → Vertex p F Δ := fun A =>
    ⟨(A.val,g ∩ A.val), (Finset.mem_filter.mp A.property).1,
      work_project_local p F Δ g A.val hw, (Finset.mem_filter.mp A.property).2⟩
  let W := As.attach.image v
  have one : OnePerAtom p F Δ W := by
    intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    have hx : x = y := Subtype.ext he
    rw [hx]
  have hr : removedBy p F Δ W = Finset.univ \ g := by
    ext i
    constructor
    · intro hi
      obtain ⟨q,hq,hqi⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hq
      have h' : i ∈ A.val \ (g ∩ A.val) := hqi
      have hg : i ∉ g := fun h => (Finset.mem_sdiff.mp h').2
        (Finset.mem_inter.mpr ⟨h,(Finset.mem_sdiff.mp h').1⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hg⟩
    · intro hi
      have hg : i ∉ g := (Finset.mem_sdiff.mp hi).2
      let A := atom p.recipients i
      have hiA : i ∈ A := self_mem_atom _ _
      have hne : g ∩ A ≠ A := by
        intro e
        exact hg (Finset.mem_inter.mp (e.symm ▸ hiA)).1
      have hA : A ∈ As := Finset.mem_filter.mpr
        ⟨(mem_atoms p.recipients A).mpr ⟨i,rfl⟩,hne⟩
      let a : {A // A ∈ As} := ⟨A,hA⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨v a,Finset.mem_image.mpr ⟨a,Finset.mem_attach As a,rfl⟩,?_⟩
      change i ∈ A \ (g ∩ A)
      exact Finset.mem_sdiff.mpr ⟨hiA,fun h => hg (Finset.mem_inter.mp h).1⟩
  have hk : keptBy p F Δ W = g := by
    unfold keptBy
    rw [hr]
    ext i
    by_cases hi : i ∈ g <;> simp [hi]
  exact ⟨W,⟨one,hk.symm ▸ hw⟩,hk⟩

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem exact_reduction_feasible_iff
    (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (C : Finset I → Prop) :
    (∃ g, Works F p.rows Δ g ∧ C g) ↔
    ∃ W : Finset (Vertex p F Δ), Compatible p F Δ W ∧ C (keptBy p F Δ W) := by
  constructor
  · rintro ⟨g,hw,hc⟩
    obtain ⟨W,hW,he⟩ := work_has_reduction p F Δ g hw
    exact ⟨W,hW,he.symm ▸ hc⟩
  · rintro ⟨W,hW,hc⟩
    exact ⟨keptBy p F Δ W,hW.2,hc⟩

/- Paper: Definition 721 "Vertices of reductions" (Section 7.4);
   Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
def saving (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (W : Finset (Vertex p F Δ)) : ℕ :=
  ∑ q ∈ W, (q.val.1.card - q.val.2.card)

theorem saving_le_total (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (W : Finset (Vertex p F Δ)) (hW : OnePerAtom p F Δ W) :
    saving p F Δ W ≤ Fintype.card I := by
  classical
  have h := Finset.card_le_card (Finset.subset_univ (removedBy p F Δ W))
  rw [Finset.card_univ] at h
  unfold removedBy at h
  rw [card_disjoint_biUnion W _ (vertex_removed_disjoint p F Δ W hW)] at h
  have he : ∑ q ∈ W,(q.val.1 \ q.val.2).card = saving p F Δ W := by
    unfold saving
    apply Finset.sum_congr rfl
    intro q _
    exact Finset.card_sdiff q.property.2.1.1
  rw [he] at h
  exact h

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem exact_min_max
    (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (C : Finset I → Prop)
    (hf : ∃ g, Works F p.rows Δ g ∧ C g) :
    ∃ (g : Finset I) (W : Finset (Vertex p F Δ)),
      Works F p.rows Δ g ∧ C g ∧
      (∀ h, Works F p.rows Δ h → C h → g.card ≤ h.card) ∧
      Compatible p F Δ W ∧ C (keptBy p F Δ W) ∧ keptBy p F Δ W = g ∧
      (∀ U, Compatible p F Δ U → C (keptBy p F Δ U) →
        saving p F Δ U ≤ saving p F Δ W) ∧
      g.card = Fintype.card I - saving p F Δ W := by
  classical
  let A : Finset (Finset I) := Finset.univ.filter fun h => Works F p.rows Δ h ∧ C h
  let M := A.image Finset.card
  obtain ⟨g0,hg0,hc0⟩ := hf
  have hn : M.Nonempty := ⟨g0.card,Finset.mem_image.mpr
    ⟨g0,by simp [A,hg0,hc0],rfl⟩⟩
  obtain ⟨g,hg,he⟩ := Finset.mem_image.mp (Finset.min'_mem M hn)
  have hg' : Works F p.rows Δ g ∧ C g := by simpa [A] using hg
  have hmin : ∀ h, Works F p.rows Δ h → C h → g.card ≤ h.card := by
    intro h hh hc
    rw [he]
    exact Finset.min'_le M _ (Finset.mem_image.mpr ⟨h,by simp [A,hh,hc],rfl⟩)
  obtain ⟨W,hW,hk⟩ := work_has_reduction p F Δ g hg'.1
  have hs : g.card = Fintype.card I - saving p F Δ W := by
    rw [← hk]
    exact saving_eq p F Δ W hW.1
  refine ⟨g,W,hg'.1,hg'.2,hmin,hW,hk.symm ▸ hg'.2,hk,?_,hs⟩
  intro U hU hcU
  have h := hmin _ hU.2 hcU
  rw [hs,saving_eq p F Δ U hU.1] at h
  have hb := saving_le_total p F Δ U hU.1
  have hb' := saving_le_total p F Δ W hW.1
  change Fintype.card I - saving p F Δ W ≤ Fintype.card I - saving p F Δ U at h
  omega

-- Only rows agreeing outside the union of affected atoms are needed.

/- Paper: Theorem 722 "Exact solution through forbidden sets" (Section 7.4). -/
theorem restricted_rows_iff
    (p : Profile I V K B T)
    (F : B → (∀ i, V i) → Option T) (Δ : Set (Finset I))
    (g A : Finset I)
    (ha : ∀ k,p.donor k ∈ p.recipients k)
    (hA : ClosedMask p.recipients A) (hmiss : Finset.univ \ g ⊆ A) :
    Works F p.rows Δ g ↔ Covers Δ g ∧
      ∀ k v, v ∈ p.recipients k →
        (∀ i, i ∉ A → v i = p.donor k i) →
        F (p.ctx k) (mix g (p.donor k) v) = some (p.target k) := by
  rw [profile_work_iff]
  refine ⟨fun h => ⟨h.1,fun k v hv _ => h.2 k v hv⟩,?_⟩
  rintro ⟨hc,hr⟩
  refine ⟨hc,?_⟩
  intro k v hv
  let v' := mix (Finset.univ \ A) (p.donor k) v
  have hv' := closed_compl hA k (p.donor k) v (ha k) hv
  have he : mix g (p.donor k) v' = mix g (p.donor k) v := by
    funext i
    by_cases hi : i ∈ g
    · simp [mix,hi]
    · have hia : i ∈ A := hmiss (by simp [hi])
      simp [mix,hi,v',hia]
  rw [← he]
  apply hr k v' hv'
  intro i hi
  simp [v',mix,hi]

-- Natural trace on a complete downstream cut. W can be an
-- equivalence-class observation only if preservation is independently proved.

/- Paper: Proposition 723 "Witness at a complete intermediate boundary" (Section 7.4). -/
theorem natural_cut_sufficient {X W Y : Type*}
    (cut : X → W) (suffix : W → Y) (input : X) (target : Y)
    (h : ∃ natural : X, cut natural = cut input ∧ suffix (cut natural) = target) :
    suffix (cut input) = target := by
  obtain ⟨natural,he,hy⟩ := h
  rw [← he,hy]

/- Paper: Proposition 723 "Witness at a complete intermediate boundary" (Section 7.4). -/
theorem natural_cut_equiv_sufficient {X W Y : Type*}
    (cut : X → W) (suffix : W → Y) (E : W → W → Prop)
    (preserve : ∀ u v,E u v → suffix u = suffix v)
    (input : X) (target : Y)
    (h : ∃ natural : X, E (cut natural) (cut input) ∧ suffix (cut natural) = target) :
    suffix (cut input) = target := by
  obtain ⟨natural,he,hy⟩ := h
  rw [← preserve _ _ he,hy]

-- A single hostile completion handles every candidate simultaneously.
-- Unknown values are not physical refusal; the bad answer is an allowed Y.

/- Paper: Proposition 724 "Limit of inference from natural data" (Section 7.4);
   Remark 735 "Informational and functional failure" (Section 7.6). -/
theorem natural_extension_limit_rows {X B Y G R : Type*}
    (D : B → Set X) (known : B → X → Y) (bad : B → Y)
    (rows : G → Set R) (ctx : R → B) (input : G → R → X)
    (target : R → Y) (admissible : G → Prop)
    (hbad : ∀ g r,r ∈ rows g → bad (ctx r) ≠ target r) :
    (∀ F : B → X → Y,
      (∀ b x,x ∈ D b → F b x = known b x) →
      ∃ g,admissible g ∧ ∀ r ∈ rows g,F (ctx r) (input g r) = target r) ↔
    (∃ g,admissible g ∧ ∀ r ∈ rows g,
      input g r ∈ D (ctx r) ∧ known (ctx r) (input g r) = target r) := by
  classical
  constructor
  · intro h
    let F : B → X → Y := fun b x => if x ∈ D b then known b x else bad b
    obtain ⟨g,hg,hr⟩ := h F (fun b x hx => by simp [F,hx])
    refine ⟨g,hg,?_⟩
    intro r hr'
    by_cases hd : input g r ∈ D (ctx r)
    · exact ⟨hd,by simpa [F,hd] using hr r hr'⟩
    · exact False.elim (hbad g r hr' (by simpa [F,hd] using hr r hr'))
  · rintro ⟨g,hg,hr⟩ F hF
    exact ⟨g,hg,fun r hx => (hF _ _ (hr r hx).1).trans (hr r hx).2⟩

end LTIntRelease.LTInt.P06

