/- Semantic invariants and carriers.
In the paper: Sections 7.3, 7.4, 7.6.
Related paper statements: Definition 704, Theorem 706, Proposition 711, Definition 712,
  Lemma 733. -/
import Mathlib
import LTIntRelease.Chapter04.Core.OperationalFactor

namespace LTIntRelease.LTInt.P06

variable {I : Type*} [DecidableEq I] {V : I → Type*}

-- Dependent physical block types; each block is changed exactly once.
/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
def mix (g : Finset I) (a v : ∀ i, V i) : ∀ i, V i :=
  fun i => if i ∈ g then a i else v i

@[simp] theorem mix_empty (a v : ∀ i, V i) : mix ∅ a v = v := by
  funext i
  simp [mix]

@[simp] theorem mix_self (g : Finset I) (a : ∀ i, V i) : mix g a a = a := by
  funext i
  simp [mix]

theorem mix_univ [Fintype I] (a v : ∀ i, V i) :
    mix Finset.univ a v = a := by
  funext i
  simp [mix]

theorem mix_union (g B : Finset I) (a v : ∀ i, V i) :
    mix (g ∪ B) a v = mix g a (mix B a v) := by
  funext i
  by_cases hg : i ∈ g <;> by_cases hb : i ∈ B <;> simp [mix, hg, hb]

theorem mix_inter (g B : Finset I) (a v : ∀ i, V i) :
    mix (g ∩ B) a v = mix B (mix g a v) v := by
  funext i
  by_cases hg : i ∈ g <;> by_cases hb : i ∈ B <;> simp [mix, hg, hb]

theorem mix_compl [Fintype I] (g : Finset I) (a v : ∀ i, V i) :
    mix (Finset.univ \ g) a v = mix g v a := by
  funext i
  by_cases hi : i ∈ g <;> simp [mix, hi]

/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
noncomputable def differences [Fintype I] (a v : ∀ i, V i) : Finset I := by
  classical
  exact Finset.univ.filter fun i => a i ≠ v i

theorem mem_differences [Fintype I] (a v : ∀ i, V i) (i : I) :
    i ∈ differences a v ↔ a i ≠ v i := by
  classical
  simp [differences]

/- Paper: Theorem 706 "Exact selection under arbitrary compatibilities" (Section 7.3);
   Proposition 711 "Finite certificate of a mandatory profile" (Section 7.3). -/
theorem mix_eq_iff_inter [Fintype I] (g h : Finset I) (a v : ∀ i, V i) :
    mix g a v = mix h a v ↔
      g ∩ differences a v = h ∩ differences a v := by
  classical
  constructor
  · intro he
    ext i
    have hi := congrFun he i
    by_cases hd : a i = v i
    · simp [mem_differences, hd]
    · by_cases hg : i ∈ g <;> by_cases hh : i ∈ h <;>
        simp_all [mix, mem_differences, eq_comm]
  · intro he
    funext i
    by_cases hd : a i = v i
    · simp [mix, hd]
    · have hm : i ∈ g ↔ i ∈ h := by
        have e : i ∈ g ∩ differences a v ↔ i ∈ h ∩ differences a v := by rw [he]
        simpa [mem_differences, hd] using e
      by_cases hg : i ∈ g
      · simp [mix, hg, hm.mp hg]
      · have hh : i ∉ h := fun h' => hg (hm.mpr h')
        simp [mix, hg, hh]

/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
structure Row (I : Type*) (V : I → Type*) (B T : Type*) where
  context : B
  donor : ∀ i, V i
  recipient : ∀ i, V i
  target : T

variable {B T : Type*}

/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
def Covers (Δ : Set (Finset I)) (g : Finset I) : Prop :=
  ∀ d ∈ Δ, ∃ i ∈ d, i ∈ g

/- Paper: Definition 704 "Profile of a trial" (Section 7.3);
   Definition 712 "Working group" (Section 7.4). -/
def Works (F : B → (∀ i, V i) → Option T)
    (rows : Set (Row I V B T)) (Δ : Set (Finset I)) (g : Finset I) : Prop :=
  Covers Δ g ∧ ∀ r ∈ rows, F r.context (mix g r.donor r.recipient) = some r.target

/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
def Proper [Fintype I] (g : Finset I) : Prop :=
  g.Nonempty ∧ g ≠ Finset.univ

/- Paper: Definition 704 "Profile of a trial" (Section 7.3). -/
def Witness [Fintype I] (F : B → (∀ i, V i) → Option T)
    (rows : Set (Row I V B T)) (Δ C : Set (Finset I)) (g : Finset I) : Prop :=
  Proper g ∧ g ∈ C ∧ Works F rows Δ g

theorem covers_mono {Δ : Set (Finset I)} {g h : Finset I}
    (hg : Covers Δ g) (hgh : g ⊆ h) : Covers Δ h := by
  intro d hd
  obtain ⟨i, hi, hig⟩ := hg d hd
  exact ⟨i, hi, hgh hig⟩

/- Paper: Theorem 706 "Exact selection under arbitrary compatibilities" (Section 7.3). -/
theorem covers_difference_iff [Fintype I] {O S : Type*}
    (p : O → S) (z : O → ∀ i, V i) (g : Finset I) :
    Covers {d | ∃ x y, p x ≠ p y ∧ d = differences (z x) (z y)} g ↔
    ∀ x y, (∀ i ∈ g, z x i = z y i) → p x = p y := by
  classical
  constructor
  · intro h x y he
    by_contra hxy
    obtain ⟨i, hi, hg⟩ := h _ ⟨x,y,hxy,rfl⟩
    exact (mem_differences _ _ _).mp hi (he i hg)
  · intro h d hd
    obtain ⟨x,y,hxy,rfl⟩ := hd
    by_contra hn
    push_neg at hn
    apply hxy
    apply h x y
    intro i hi
    by_contra hne
    exact hn i ((mem_differences _ _ _).mpr hne) hi

-- The actual input, not an oracle assigning values to group masks.
def AvoidsForbidden [Fintype I]
    (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T))
    (g : Finset I) : Prop :=
  ∀ r ∈ rows, ∀ H : Finset I, H ⊆ differences r.donor r.recipient →
    F r.context (mix H r.donor r.recipient) ≠ some r.target →
    g ∩ differences r.donor r.recipient ≠ H

/- Paper: Theorem 706 "Exact selection under arbitrary compatibilities" (Section 7.3). -/
theorem n4_exact [Fintype I]
    (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T))
    (Δ : Set (Finset I)) (g : Finset I) :
    Works F rows Δ g ↔ Covers Δ g ∧ AvoidsForbidden F rows g := by
  classical
  constructor
  · rintro ⟨hc, hw⟩
    refine ⟨hc, ?_⟩
    intro r hr H hH hbad he
    have hHD : H ∩ differences r.donor r.recipient = H :=
      Finset.inter_eq_left.mpr hH
    have hm := (mix_eq_iff_inter g H r.donor r.recipient).2 (he.trans hHD.symm)
    apply hbad
    rw [← hm]
    exact hw r hr
  · rintro ⟨hc, ha⟩
    refine ⟨hc, ?_⟩
    intro r hr
    by_contra hbad
    let H := g ∩ differences r.donor r.recipient
    have hH : H ⊆ differences r.donor r.recipient := Finset.inter_subset_right
    have hHD : H ∩ differences r.donor r.recipient = H :=
      Finset.inter_eq_left.mpr hH
    have hm := (mix_eq_iff_inter g H r.donor r.recipient).2 hHD.symm
    exact ha r hr H hH (by rwa [← hm]) rfl

/- Paper: Theorem 706 "Exact selection under arbitrary compatibilities" (Section 7.3);
   Proposition 711 "Finite certificate of a mandatory profile" (Section 7.3). -/
theorem n4_witness_exact [Fintype I]
    (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T))
    (Δ C : Set (Finset I)) (g : Finset I) :
    Witness F rows Δ C g ↔ Proper g ∧ g ∈ C ∧
      Covers Δ g ∧ AvoidsForbidden F rows g := by
  unfold Witness
  rw [n4_exact]

/- Paper: Theorem 706 "Exact selection under arbitrary compatibilities" (Section 7.3). -/
theorem forbidden_clause_iff {D H g : Finset I} (hH : H ⊆ D) :
    g ∩ D ≠ H ↔ (∃ i ∈ H, i ∉ g) ∨ (∃ i ∈ D, i ∉ H ∧ i ∈ g) := by
  classical
  constructor
  · intro hn
    by_contra hc
    push_neg at hc
    apply hn
    ext i
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hg,hd⟩
      by_contra hi
      exact hc.2 i hd hi hg
    · intro hi
      exact ⟨hc.1 i hi,hH hi⟩
  · intro h he
    rcases h with ⟨i,hi,hg⟩ | ⟨i,hd,hi,hg⟩
    · have hm : i ∈ g ∩ D := he.symm ▸ hi
      exact hg (Finset.mem_inter.mp hm).1
    · exact hi (he ▸ Finset.mem_inter.mpr ⟨hg,hd⟩)

/- Paper: Lemma 733 "Monotonicity under refinement of profiles" (Section 7.6). -/
theorem works_restrict
    {F : B → (∀ i, V i) → Option T}
    {rows rows' : Set (Row I V B T)} {Δ Δ' : Set (Finset I)}
    {g : Finset I} (hr : rows' ⊆ rows) (hd : Δ' ⊆ Δ)
    (h : Works F rows Δ g) : Works F rows' Δ' g :=
  ⟨fun d hm => h.1 d (hd hm), fun r hm => h.2 r (hr hm)⟩

end LTIntRelease.LTInt.P06
