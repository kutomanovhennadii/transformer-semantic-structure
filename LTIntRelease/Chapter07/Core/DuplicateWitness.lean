/- Semantic invariants and carriers.
In the paper: Section 7.5.
Related paper statements: Theorem 725. -/
import LTIntRelease.Chapter07.Core.ExactReduction

namespace LTIntRelease.LTInt.P06

variable {J : Type*} [Fintype J] [DecidableEq J]

def signVal (b : Bool) : ℝ := if b then -1 else 1

def signProduct (t : J → Bool) : ℝ :=
  ∏ j, signVal (t j)

def duplicate (t : J → Bool) : J × Bool → Bool :=
  fun p => t p.1

def leftSigns (z : J × Bool → Bool) : J → Bool :=
  fun j => z (j,false)

noncomputable def mismatches (z : J × Bool → Bool) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => z (j,false) ≠ z (j,true))

noncomputable def omitted (g : Finset (J × Bool)) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => (j,true) ∉ g)

noncomputable def duplicateReader (K : Set (Finset J)) (z : J × Bool → Bool) : ℝ := by
  classical
  exact signProduct (leftSigns z) * (if mismatches z ∈ K then 1 else -1)

def FullDuplicateWork (K : Set (Finset J)) (g : Finset (J × Bool)) : Prop :=
  ∀ a v : J → Bool,
    duplicateReader K (mix g (duplicate a) (duplicate v)) = signProduct a

theorem signProduct_false : signProduct (fun _ : J => false) = 1 := by
  simp [signProduct,signVal]

theorem signProduct_single (j : J) :
    signProduct (fun i : J => decide (i = j)) = -1 := by
  classical
  unfold signProduct
  rw [Finset.prod_eq_single j]
  · simp [signVal]
  · intro i hi hij
    simp [hij,signVal]
  · simp

theorem duplicate_natural (K : Set (Finset J)) (h0 : ∅ ∈ K)
    (t : J → Bool) :
    duplicateReader K (duplicate t) = signProduct t := by
  have hm : mismatches (duplicate t) = ∅ := by
    ext j
    simp [mismatches,duplicate]
  have hl : leftSigns (duplicate t) = t := rfl
  rw [duplicateReader,hm,if_pos h0,hl,mul_one]

theorem duplicate_left_needed (K : Set (Finset J))
    (hdown : ∀ A ∈ K,∀ B ⊆ A,B ∈ K)
    (h1 : ∀ j : J, {j} ∈ K)
    (g : Finset (J × Bool)) (hw : FullDuplicateWork K g) :
    ∀ j,(j,false) ∈ g := by
  classical
  intro j
  by_contra hj
  let a : J → Bool := fun _ => false
  let v : J → Bool := fun i => decide (i = j)
  let z := mix g (duplicate a) (duplicate v)
  have hleft : leftSigns z = v := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [leftSigns,z,mix,duplicate,a,v,hj]
    · simp [leftSigns,z,mix,duplicate,a,v,hi]
  have hsub : mismatches z ⊆ {j} := by
    intro i hi
    by_contra hn
    have hne : i ≠ j := by simpa using hn
    simpa [mismatches,z,mix,duplicate,a,v,hne] using hi
  have hk := hdown {j} (h1 j) (mismatches z) hsub
  have he := hw a v
  change duplicateReader K z = signProduct a at he
  rw [duplicateReader,hleft,if_pos hk] at he
  have hl : signProduct v = -1 := signProduct_single j
  have ha : signProduct a = 1 := signProduct_false
  rw [hl,ha] at he
  norm_num at he

theorem mismatches_subset_omitted
    (g : Finset (J × Bool)) (hleft : ∀ j,(j,false) ∈ g)
    (a v : J → Bool) :
    mismatches (mix g (duplicate a) (duplicate v)) ⊆ omitted g := by
  classical
  intro j hj
  by_contra hn
  have hr : (j,true) ∈ g := by simpa [omitted] using hn
  simpa [mismatches,mix,duplicate,hleft j,hr] using hj

theorem mismatch_full_omission
    (g : Finset (J × Bool)) (hleft : ∀ j,(j,false) ∈ g) :
    mismatches (mix g (duplicate (fun _ : J => false))
      (duplicate (fun j => decide (j ∈ omitted g)))) = omitted g := by
  classical
  ext j
  by_cases hr : (j,true) ∈ g
  · simp [mismatches,mix,duplicate,hleft j,hr,omitted]
  · simp [mismatches,mix,duplicate,hleft j,hr,omitted]

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem duplicate_work_exact (K : Set (Finset J))
    (hdown : ∀ A ∈ K,∀ B ⊆ A,B ∈ K)
    (h1 : ∀ j : J,{j} ∈ K)
    (g : Finset (J × Bool)) :
    FullDuplicateWork K g ↔ (∀ j,(j,false) ∈ g) ∧ omitted g ∈ K := by
  classical
  constructor
  · intro hw
    have hl := duplicate_left_needed K hdown h1 g hw
    refine ⟨hl,?_⟩
    by_contra hn
    let a : J → Bool := fun _ => false
    let v : J → Bool := fun j => decide (j ∈ omitted g)
    have hleft' : leftSigns (mix g (duplicate a) (duplicate v)) = a := by
      funext j
      simp [leftSigns,mix,duplicate,hl j]
    have hd := mismatch_full_omission g hl
    have he := hw a v
    unfold duplicateReader at he
    rw [hleft',hd,if_neg hn] at he
    rw [show signProduct a = 1 from signProduct_false] at he
    norm_num at he
  · rintro ⟨hl,hk⟩ a v
    have hleft' : leftSigns (mix g (duplicate a) (duplicate v)) = a := by
      funext j
      simp [leftSigns,mix,duplicate,hl j]
    have hd := hdown _ hk _ (mismatches_subset_omitted g hl a v)
    simp [duplicateReader,hleft',hd]

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem duplicate_information
    (g : Finset (J × Bool)) (hl : ∀ j,(j,false) ∈ g) :
    Covers {d | ∃ a v : J → Bool, signProduct a ≠ signProduct v ∧
      d = differences (duplicate a) (duplicate v)} g := by
  apply (covers_difference_iff signProduct duplicate g).mpr
  intro a v h
  have he : a = v := funext fun j => h (j,false) (hl j)
  rw [he]

def pairMask (j : J) : Finset (J × Bool) := {(j,false),(j,true)}

def diagonalDomain (_ : Unit) : Set (J × Bool → Bool) :=
  Set.range duplicate

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem diagonal_closed_iff (g : Finset (J × Bool)) :
    ClosedMask diagonalDomain g ↔ ∀ j : J, ((j,false) ∈ g ↔ (j,true) ∈ g) := by
  classical
  constructor
  · intro hg j
    let a : J → Bool := fun _ => false
    let b : J → Bool := fun _ => true
    obtain ⟨t,ht⟩ := hg () (duplicate a) (duplicate b) ⟨a,rfl⟩ ⟨b,rfl⟩
    have e := (congrFun ht (j,false)).symm.trans (congrFun ht (j,true))
    by_cases hl : (j,false) ∈ g <;> by_cases hr : (j,true) ∈ g <;>
      simp_all [mix,duplicate,a,b]
  · intro h _ u v hu hv
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    let t : J → Bool := fun j => if (j,false) ∈ g then a j else b j
    refine ⟨t,?_⟩
    funext x
    rcases x with ⟨j,k⟩
    cases k
    · simp [duplicate,mix,t]
    · by_cases hj : (j,false) ∈ g
      · simp [duplicate,mix,t,hj,(h j).mp hj]
      · have hn : (j,true) ∉ g := fun e => hj ((h j).mpr e)
        simp [duplicate,mix,t,hj,hn]

theorem diagonal_pair_closed (j : J) :
    ClosedMask diagonalDomain (pairMask j) := by
  apply (diagonal_closed_iff _).mpr
  intro i
  by_cases h : i=j <;> simp [pairMask,h]

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem diagonal_atom (x : J × Bool) :
    atom diagonalDomain x = pairMask x.1 := by
  classical
  ext y
  rw [mem_atom]
  constructor
  · intro h
    have hx : x ∈ pairMask x.1 := by
      rcases x with ⟨j,b⟩
      cases b <;> simp [pairMask]
    exact (h _ (diagonal_pair_closed x.1)).mp hx
  · intro hy
    have hj : y.1 = x.1 := by
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
      · have he : y = (x.1,true) := Finset.mem_singleton.mp h
        rw [he]
    intro g hg
    have he := (diagonal_closed_iff g).mp hg x.1
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    dsimp at hj
    subst j
    cases b <;> cases c <;> simp_all

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem duplicate_card (g : Finset (J × Bool))
    (hl : ∀ j,(j,false) ∈ g) :
    g.card = 2 * Fintype.card J - (omitted g).card := by
  classical
  have he : Finset.univ \ g =
      (omitted g).image (fun j => (j,true)) := by
    ext x
    rcases x with ⟨j,b⟩
    cases b <;> simp [hl,omitted]
  have hcard := congrArg Finset.card he
  rw [Finset.card_sdiff (Finset.subset_univ g),Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool,
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)] at hcard
  have hg := Finset.card_le_card (Finset.subset_univ g)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at hg
  omega

noncomputable def keepFor (D : Finset J) : Finset (J × Bool) :=
  Finset.univ \ D.image (fun j => (j,true))

theorem keepFor_left (D : Finset J) : ∀ j,(j,false) ∈ keepFor D := by
  classical
  intro j
  simp [keepFor]

theorem keepFor_omitted (D : Finset J) : omitted (keepFor D) = D := by
  classical
  ext j
  simp [keepFor,omitted]

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem duplicate_min_exact (K : Set (Finset J))
    (hdown : ∀ A ∈ K,∀ B ⊆ A,B ∈ K)
    (h0 : ∅ ∈ K) (h1 : ∀ j : J,{j} ∈ K) :
    ∃ D ∈ K, (∀ E ∈ K,E.card ≤ D.card) ∧
      FullDuplicateWork K (keepFor D) ∧
      (keepFor D).card = 2 * Fintype.card J - D.card ∧
      ∀ g,FullDuplicateWork K g → (keepFor D).card ≤ g.card := by
  classical
  let M := ((Finset.univ : Finset (Finset J)).filter (fun D => D ∈ K)).image Finset.card
  have hn : M.Nonempty := ⟨0,Finset.mem_image.mpr ⟨∅,by simp [h0],rfl⟩⟩
  obtain ⟨D,hD,he⟩ := Finset.mem_image.mp (Finset.max'_mem M hn)
  have hDK : D ∈ K := (Finset.mem_filter.mp hD).2
  have hmax : ∀ E ∈ K,E.card ≤ D.card := by
    intro E hE
    rw [he]
    exact Finset.le_max' M _ (Finset.mem_image.mpr ⟨E,by simp [hE],rfl⟩)
  have hg : FullDuplicateWork K (keepFor D) :=
    (duplicate_work_exact K hdown h1 _).mpr ⟨keepFor_left D,by simpa [keepFor_omitted]⟩
  have hc := duplicate_card (keepFor D) (keepFor_left D)
  rw [keepFor_omitted] at hc
  refine ⟨D,hDK,hmax,hg,hc,?_⟩
  intro g hw
  obtain ⟨hl,hk⟩ := (duplicate_work_exact K hdown h1 g).mp hw
  rw [hc,duplicate_card g hl]
  exact Nat.sub_le_sub_left (hmax _ hk) _

-- At most one mismatching pair: every K containing singleton faces
-- yields the same response. More generally the r-skeleton controls it.

/- Paper: Theorem 725 "Sharpness of the bounds of the local cost" (Section 7.5). -/
theorem duplicate_read_equal_on_skeleton (K K' : Set (Finset J))
    (r : ℕ) (h : ∀ D : Finset J,D.card ≤ r → (D ∈ K ↔ D ∈ K'))
    (z : J × Bool → Bool) (hz : (mismatches z).card ≤ r) :
    duplicateReader K z = duplicateReader K' z := by
  classical
  simp [duplicateReader,h _ hz]

end LTIntRelease.LTInt.P06

