/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A03.Position

namespace LTIntRelease.LTabs.A03
open scoped BigOperators
open Function
noncomputable section
variable {I : Type*} [DecidableEq I]

def finiteMax (J : Finset I) (h : J.Nonempty) (s : I → ℝ) : ℝ :=
  (J.image s).max' (h.image _)

def finiteMin (J : Finset I) (h : J.Nonempty) (s : I → ℝ) : ℝ :=
  (J.image s).min' (h.image _)

theorem le_finiteMax (J : Finset I) (h : J.Nonempty) (s : I → ℝ) (j : I) (hj : j ∈ J) :
    s j ≤ finiteMax J h s :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)

theorem finiteMax_le (J : Finset I) (h : J.Nonempty) (s : I → ℝ) (b : ℝ)
    (hb : ∀ j ∈ J, s j ≤ b) : finiteMax J h s ≤ b := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.max'_mem (J.image s) (h.image s))
  simpa [finiteMax,← he] using hb j hj

theorem finiteMin_le (J : Finset I) (h : J.Nonempty) (s : I → ℝ) (j : I) (hj : j ∈ J) :
    finiteMin J h s ≤ s j :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)

theorem le_finiteMin (J : Finset I) (h : J.Nonempty) (s : I → ℝ) (b : ℝ)
    (hb : ∀ j ∈ J, b ≤ s j) : b ≤ finiteMin J h s := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.min'_mem (J.image s) (h.image s))
  simpa [finiteMin,← he] using hb j hj

def positionMargin (J : Finset I) (t : I) (h : (J.erase t).Nonempty) (s : I → ℝ) : ℝ :=
  s t - finiteMax (J.erase t) h s

def oscillation (J : Finset I) (h : J.Nonempty) (u : I → ℝ) : ℝ :=
  finiteMax J h u - finiteMin J h u

def StrictPosition (J : Finset I) (s : I → ℝ) (t : I) : Prop :=
  t ∈ J ∧ ∀ j ∈ J, j ≠ t → s j < s t

theorem margin_pos_iff (J : Finset I) (t : I) (ht : t ∈ J)
    (h : (J.erase t).Nonempty) (s : I → ℝ) :
    0 < positionMargin J t h s ↔ StrictPosition J s t := by
  constructor
  · intro hm
    refine ⟨ht,fun j hj hn => ?_⟩
    have hk := le_finiteMax (J.erase t) h s j (Finset.mem_erase.mpr ⟨hn,hj⟩)
    unfold positionMargin at hm
    linarith
  · rintro ⟨_,hs⟩
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp
      (Finset.max'_mem ((J.erase t).image s) (h.image s))
    have hk := Finset.mem_erase.mp hj
    unfold positionMargin finiteMax
    rw [← he]
    linarith [hs j hk.2 hk.1]

theorem margin_zero_iff (J : Finset I) (t : I) (h : (J.erase t).Nonempty) (s : I → ℝ) :
    positionMargin J t h s = 0 ↔
      (∀ j ∈ J.erase t, s j ≤ s t) ∧ ∃ j ∈ J.erase t, s j = s t := by
  unfold positionMargin
  constructor
  · intro hz
    refine ⟨fun j hj => ?_,?_⟩
    · linarith [le_finiteMax (J.erase t) h s j hj]
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp
        (Finset.max'_mem ((J.erase t).image s) (h.image s))
      exact ⟨j,hj,by change s j = _; change s j = finiteMax _ h s at he; linarith⟩
  · rintro ⟨ha,j,hj,he⟩
    linarith [finiteMax_le (J.erase t) h s (s t) ha,le_finiteMax (J.erase t) h s j hj]

theorem margin_neg_iff (J : Finset I) (t : I) (h : (J.erase t).Nonempty) (s : I → ℝ) :
    positionMargin J t h s < 0 ↔ ∃ j ∈ J.erase t, s t < s j := by
  constructor
  · intro hm
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp
      (Finset.max'_mem ((J.erase t).image s) (h.image s))
    change s j = finiteMax (J.erase t) h s at he
    exact ⟨j,hj,by unfold positionMargin at hm; linarith⟩
  · rintro ⟨j,hj,hj'⟩
    unfold positionMargin
    linarith [le_finiteMax (J.erase t) h s j hj]

theorem max_delta_bounds (K : Finset I) (hK : K.Nonempty) (s u : I → ℝ) (a b : ℝ)
    (hu : ∀ j ∈ K, a ≤ u j ∧ u j ≤ b) :
    a ≤ finiteMax K hK (fun j => s j+u j)-finiteMax K hK s ∧
    finiteMax K hK (fun j => s j+u j)-finiteMax K hK s ≤ b := by
  constructor
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.max'_mem (K.image s) (hK.image s))
    change s j = finiteMax K hK s at he
    linarith [(hu j hj).1,le_finiteMax K hK (fun j => s j+u j) j hj]
  · have h := finiteMax_le K hK (fun j => s j+u j) (finiteMax K hK s+b)
      (fun j hj => add_le_add (le_finiteMax K hK s j hj) (hu j hj).2)
    linarith

theorem margin_delta (J : Finset I) (hJ : J.Nonempty) (t : I) (ht : t ∈ J)
    (h : (J.erase t).Nonempty) (s u : I → ℝ) :
    |positionMargin J t h (fun j => s j+u j)-positionMargin J t h s|
      ≤ oscillation J hJ u := by
  have hb := max_delta_bounds (J.erase t) h s u (finiteMin J hJ u) (finiteMax J hJ u)
    (fun j hj => ⟨finiteMin_le J hJ u j (Finset.mem_erase.mp hj).2,
      le_finiteMax J hJ u j (Finset.mem_erase.mp hj).2⟩)
  have hl := finiteMin_le J hJ u t ht
  have hh := le_finiteMax J hJ u t ht
  simp only [positionMargin, oscillation]
  apply abs_le.mpr
  constructor <;> linarith [hb.1,hb.2]

theorem margin_stable (J : Finset I) (hJ : J.Nonempty) (t : I) (ht : t ∈ J)
    (h : (J.erase t).Nonempty) (s u : I → ℝ)
    (hm : oscillation J hJ u < positionMargin J t h s) :
    StrictPosition J (fun j => s j+u j) t := by
  apply (margin_pos_iff J t ht h _).1
  have hh := (abs_le.mp (margin_delta J hJ t ht h s u)).1
  linarith

theorem margin_shift (J : Finset I) (hJ : J.Nonempty) (t : I) (ht : t ∈ J)
    (h : (J.erase t).Nonempty) (s : I → ℝ) (c : ℝ) :
    positionMargin J t h (fun j => s j+c) = positionMargin J t h s := by
  have hb := max_delta_bounds (J.erase t) h s (fun _ => c) c c (fun _ _ => ⟨le_rfl,le_rfl⟩)
  simp only [positionMargin]
  linarith [hb.1,hb.2]

theorem osc_bound (J : Finset I) (hJ : J.Nonempty) (u : I → ℝ) (B : ℝ)
    (hu : ∀ j ∈ J, |u j| ≤ B) : oscillation J hJ u ≤ 2*B := by
  have h₁ := finiteMax_le J hJ u B (fun j hj => (abs_le.mp (hu j hj)).2)
  have h₂ := le_finiteMin J hJ u (-B) (fun j hj => (abs_le.mp (hu j hj)).1)
  unfold oscillation
  linarith

theorem margin_expand (J J' : Finset I) (hsub : J ⊆ J') (t : I)
    (h : (J.erase t).Nonempty) (h' : (J'.erase t).Nonempty) (s : I → ℝ) :
    positionMargin J' t h' s ≤ positionMargin J t h s := by
  have hm := finiteMax_le (J.erase t) h s (finiteMax (J'.erase t) h' s)
    (fun j hj => le_finiteMax (J'.erase t) h' s j
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,hsub (Finset.mem_erase.mp hj).2⟩))
  unfold positionMargin
  linarith

theorem min_expand (D D' : Finset I) (h : D.Nonempty) (h' : D'.Nonempty)
    (hs : D ⊆ D') (m m' : I → ℝ) (hm : ∀ i ∈ D, m' i ≤ m i) :
    finiteMin D' h' m' ≤ finiteMin D h m := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem (D.image m) (h.image m))
  change m i = finiteMin D h m at he
  rw [← he]
  exact (finiteMin_le D' h' m' i (hs hi)).trans (hm i hi)

def PicksMax (J : Finset I) (s : I → ℝ) (choose : I) : Prop :=
  choose ∈ J ∧ ∀ j ∈ J, s j ≤ s choose

def correctPosition (t choose : I) : Prop := choose = t

theorem strict_correct (J : Finset I) (s : I → ℝ) (t c : I)
    (hp : PicksMax J s c) (ht : StrictPosition J s t) :
    correctPosition t c := by
  by_contra hn
  exact (not_lt_of_ge (hp.2 t ht.1)) (ht.2 c hp.1 hn)

theorem forbidden_wrong (J : Finset I) (s : I → ℝ) (t c : I)
    (hp : PicksMax J s c) (ht : t ∉ J) : ¬ correctPosition t c := by
  intro he
  exact ht (he ▸ hp.1)

theorem singleton_correct (t c : I) (s : I → ℝ) (hp : PicksMax {t} s c) :
    correctPosition t c := by simpa [correctPosition] using hp.1

theorem negative_wrong (J : Finset I) (s : I → ℝ) (t c : I)
    (hp : PicksMax J s c) (h : (J.erase t).Nonempty)
    (hm : positionMargin J t h s < 0) : ¬ correctPosition t c := by
  intro he
  obtain ⟨j,hj,hlt⟩ := (margin_neg_iff J t h s).1 hm
  have hc : c = t := he
  subst hc
  exact (not_lt_of_ge (hp.2 j (Finset.mem_erase.mp hj).2)) hlt

theorem deep_row (cap i c : ℕ) (hi : i ≤ cap) (hc : c ≤ i)
    (κ : ℕ → ℝ) (hκ : ∀ d ≤ cap, d ≠ c → κ d < κ c) :
    StrictPosition (Finset.range (i+1)) (fun j => κ (i-j)) (i-c) := by
  refine ⟨Finset.mem_range.mpr (by omega),?_⟩
  intro j hj hne
  have hj' := Finset.mem_range.mp hj
  show κ (i-j) < κ (i-(i-c))
  rw [show i-(i-c)=c by omega]
  exact hκ (i-j) (by omega) (by omega)

theorem changing_scores_counterexample :
    positionMargin ({0,1,2} : Finset ℕ) 0 (by decide) (fun j => if j=0 then 4 else if j=1 then 0 else 1) >
    positionMargin ({0,1} : Finset ℕ) 0 (by decide) (fun j => if j=0 then 1 else 0) := by
  norm_num [positionMargin,finiteMax,Finset.max'_insert]

end
end LTIntRelease.LTabs.A03
