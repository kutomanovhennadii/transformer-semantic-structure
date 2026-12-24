/- Semantic invariants and carriers.
In the paper: Section 7.6.
Related paper statements: Definition 729, Proposition 732, Lemma 733, Proposition 736. -/
import LTIntRelease.Chapter07.Core.ExactReduction

namespace LTIntRelease.LTInt.P06

variable {P X L : Type*} {I : P → Type*}

variable [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]

-- The actual profile contract; physical types can vary by profile.

/- Paper: Definition 729 "Natural list" (Section 7.6);
   Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
structure Catalogue (P X L : Type*) (I : P → Type*)
    [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)] where
  V : ∀ p, I p → Type*
  B : P → Type*
  T : P → Type*
  F : ∀ p, B p → (∀ i, V p i) → Option (T p)
  rows : ∀ p, Set (Row (I p) (V p) (B p) (T p))
  delta : ∀ p, Set (Finset (I p))
  allowed : ∀ p, Set (Finset (I p))
  enabled : Set P
  donors : P → Set X
  label : P → X → L
  natural : X → Set L
  -- Evidence to be established separately, not inferred from count.
  label_sound : ∀ p ∈ enabled, ∀ y ∈ donors p, label p y ∈ natural y

variable (A : Catalogue P X L I)

/- Paper: Definition 729 "Natural list" (Section 7.6);
   Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
def costAt (E : Set X) (l : L) (n : ℕ) : Prop :=
  ∃ p ∈ A.enabled, ∃ y ∈ E, y ∈ A.donors p ∧ A.label p y = l ∧
    ∃ g : Finset (I p), Witness (A.F p) (A.rows p) (A.delta p) (A.allowed p) g ∧
      g.card = n

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
def budgetOK (k : Option ℕ) (n : ℕ) : Prop :=
  match k with
  | none => True
  | some b => n ≤ b

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
def Confirmed (k : Option ℕ) (E : Set X) (l : L) : Prop :=
  ∃ n, costAt A E l n ∧ budgetOK k n

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
def NaturalPairs (E : Set X) : Set L :=
  {l | ∃ y ∈ E, l ∈ A.natural y}

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
noncomputable def price (E : Set X) (l : L) : Option ℕ := by
  classical
  exact if h : ∃ n, costAt A E l n then some (Nat.find h) else none

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem price_some_spec (E : Set X) (l : L) (n : ℕ)
    (h : price A E l = some n) :
    costAt A E l n ∧ ∀ m, costAt A E l m → n ≤ m := by
  classical
  unfold price at h
  split at h
  next he =>
    have hn : Nat.find he = n := Option.some.inj h
    subst n
    exact ⟨Nat.find_spec he,fun m hm => Nat.find_min' he hm⟩
  next => contradiction

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem price_none_iff (E : Set X) (l : L) :
    price A E l = none ↔ ¬ ∃ n, costAt A E l n := by
  classical
  unfold price
  split <;> simp_all

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem confirmed_price (E : Set X) (l : L) (k : Option ℕ) :
    Confirmed A k E l ↔ ∃ n, price A E l = some n ∧ budgetOK k n := by
  classical
  constructor
  · rintro ⟨m,hm,hk⟩
    have he : ∃ n,costAt A E l n := ⟨m,hm⟩
    refine ⟨Nat.find he,by simp [price,he],?_⟩
    cases k with
    | none => trivial
    | some b =>
        exact (Nat.find_min' he hm).trans hk
  · rintro ⟨n,hn,hk⟩
    exact ⟨n,(price_some_spec A E l n hn).1,hk⟩

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem confirmed_natural (E : Set X) (l : L) (k : Option ℕ)
    (h : Confirmed A k E l) : l ∈ NaturalPairs A E := by
  obtain ⟨n,⟨p,hp,y,hy,hdy,hl,g,hg,hn⟩,hb⟩ := h
  exact ⟨y,hy,hl ▸ A.label_sound p hp y hdy⟩

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem confirmed_selection_mono (k : Option ℕ) {E E' : Set X}
    (he : E ⊆ E') (l : L) (h : Confirmed A k E l) :
    Confirmed A k E' l := by
  obtain ⟨n,⟨p,hp,y,hy,hdy,hl,g,hg,hn⟩,hk⟩ := h
  exact ⟨n,⟨p,hp,y,he hy,hdy,hl,g,hg,hn⟩,hk⟩

variable [Fintype L] [DecidableEq L]

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
noncomputable def confirmedSet (k : Option ℕ) (E : Set X) : Finset L := by
  classical
  exact Finset.univ.filter (Confirmed A k E)

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
noncomputable def naturalSet (E : Set X) : Finset L := by
  classical
  exact Finset.univ.filter (fun l => l ∈ NaturalPairs A E)

/- Paper: Definition 729 "Natural list" (Section 7.6). -/
noncomputable def count (k : Option ℕ) (E : Set X) : ℕ :=
  (confirmedSet A k E).card

theorem mem_confirmedSet (k : Option ℕ) (E : Set X) (l : L) :
    l ∈ confirmedSet A k E ↔ Confirmed A k E l := by
  classical
  simp [confirmedSet]

theorem mem_naturalSet (E : Set X) (l : L) :
    l ∈ naturalSet A E ↔ l ∈ NaturalPairs A E := by
  classical
  simp [naturalSet]

theorem confirmed_subset_natural (k : Option ℕ) (E : Set X) :
    confirmedSet A k E ⊆ naturalSet A E := by
  intro l hl
  exact (mem_naturalSet A E l).mpr
    (confirmed_natural A E l k ((mem_confirmedSet A k E l).mp hl))

open Classical in

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem count_indicator (k : Option ℕ) (E : Set X) :
    count A k E =
      ∑ l ∈ naturalSet A E,
        (if ∃ n, price A E l = some n ∧ budgetOK k n then 1 else 0) := by
  classical
  have he : (naturalSet A E).filter
      (fun l => ∃ n,price A E l = some n ∧ budgetOK k n) = confirmedSet A k E := by
    ext l
    simp only [Finset.mem_filter,mem_naturalSet,mem_confirmedSet,
      ← confirmed_price A E l k]
    exact ⟨fun h => h.2,fun h => ⟨confirmed_natural A E l k h,h⟩⟩
  unfold count
  rw [← he]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem count_full_iff (k : Option ℕ) (E : Set X) :
    count A k E = (naturalSet A E).card ↔
      ∀ l ∈ NaturalPairs A E, Confirmed A k E l := by
  classical
  constructor
  · intro h l hl
    have he : confirmedSet A k E = naturalSet A E :=
      Finset.eq_of_subset_of_card_le (confirmed_subset_natural A k E) h.ge
    apply (mem_confirmedSet A k E l).mp
    rw [he]
    exact (mem_naturalSet A E l).mpr hl
  · intro h
    have he : confirmedSet A k E = naturalSet A E := by
      apply Finset.Subset.antisymm (confirmed_subset_natural A k E)
      intro l hl
      exact (mem_confirmedSet A k E l).mpr (h l ((mem_naturalSet A E l).mp hl))
    unfold count
    rw [he]

/- Paper: Proposition 732 "Accounting formula and completeness criterion" (Section 7.6). -/
theorem all_selections_full_iff (k : Option ℕ) :
    (∀ E : Set X, count A k E = (naturalSet A E).card) ↔
      ∀ y l,l ∈ A.natural y → Confirmed A k {y} l := by
  constructor
  · intro h y l hl
    exact (count_full_iff A k {y}).mp (h {y}) l ⟨y,by simp,hl⟩
  · intro h E
    apply (count_full_iff A k E).mpr
    intro l hl
    obtain ⟨y,hy,hly⟩ := hl
    apply confirmed_selection_mono A k (Set.singleton_subset_iff.mpr hy) l
    exact h y l hly

-- This transfer premise is established by the actual restriction lemma
-- below for every original donor and group, not by count monotonicity.

/- Paper: Lemma 733 "Monotonicity under refinement of profiles" (Section 7.6). -/
theorem profile_cost_transfer_count {P' : Type*} {I' : P' → Type*}
    [∀ p, Fintype (I' p)] [∀ p, DecidableEq (I' p)]
    (A' : Catalogue P' X L I')
    (h : ∀ E l n,costAt A E l n → costAt A' E l n)
    (k : Option ℕ) (E : Set X) :
    count A k E ≤ count A' k E := by
  apply Finset.card_le_card
  intro l hl
  obtain ⟨n,hn,hk⟩ := (mem_confirmedSet A k E l).mp hl
  exact (mem_confirmedSet A' k E l).mpr ⟨n,h E l n hn,hk⟩

-- Concrete sufficient transfer for split profiles. The same I, V, B,T
-- and F occur for both row sets; no change of expected values allowed.

/- Paper: Lemma 733 "Monotonicity under refinement of profiles" (Section 7.6). -/
theorem restriction_preserves_witness {J : Type*} [Fintype J] [DecidableEq J]
    {V' : J → Type*} {B T : Type*}
    {F : B → (∀ i,V' i) → Option T}
    {rows rows' : Set (Row J V' B T)} {Δ Δ' C C' : Set (Finset J)}
    {g : Finset J} (hr : rows' ⊆ rows) (hd : Δ' ⊆ Δ) (hc : C ⊆ C')
    (h : Witness F rows Δ C g) : Witness F rows' Δ' C' g :=
  ⟨h.1,hc h.2.1,works_restrict hr hd h.2.2⟩

-- Explicit partial-catalogue bounds: passed ≤ true ≤ not ruled out.
-- Unknown rows must be represented as unknown, not as an input refusal.

/- Paper: Proposition 736 "Incomplete information" (Section 7.6). -/
theorem incomplete_count_bounds (Passed Actual Possible External : Finset L)
    (h1 : Passed ⊆ Actual) (h2 : Actual ⊆ Possible)
    (h3 : Possible ⊆ External) :
    Passed.card ≤ Actual.card ∧ Actual.card ≤ Possible.card ∧
      Possible.card ≤ External.card :=
  ⟨Finset.card_le_card h1,Finset.card_le_card h2,Finset.card_le_card h3⟩

end LTIntRelease.LTInt.P06

