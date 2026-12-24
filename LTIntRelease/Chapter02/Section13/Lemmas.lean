/- Helper lemmas of Section 2.13 of the paper: the partition of a cylinder, the units of the semantic
hierarchy and their masses. The statements of the paper are in `Section13.lean`. -/
import LTIntRelease.Chapter02.Section13.Definitions
import LTIntRelease.Chapter02.Section09.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w
set_option linter.unusedSectionVars false

/-! ### Prefix probabilities (Lemma 195) -/

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-- Every text of the language ends with `EOS`. -/
theorem str_ends (ω : L.Ω) : ∃ w, L.str ω = w ++ [eos] := by
  have h := (L.Y ω).2.1
  exact List.getLast?_eq_some_iff.mp h

/-- The mass of a cylinder is the sum of the masses of the cylinders of a partition into cylinders. -/
theorem P_eq_sum_partition (x : List Sym) {n : ℕ} (w : Fin n → List Sym)
    (hcov : ∀ ω ∈ L.cyl x, ∃ i, ω ∈ L.cyl (x ++ w i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (L.cyl (x ++ w i)) (L.cyl (x ++ w j))) :
    L.P x = ∑ i, L.P (x ++ w i) := by
  have hunion : P01R.cyl L.str x =
      (univ : Finset (Fin n)).biUnion (fun i => P01R.cyl L.str (x ++ w i)) := by
    ext ω
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · intro h
      exact hcov ω h
    · rintro ⟨i, hi⟩
      exact cyl_append_subset L.str x (w i) hi
  have hpd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => P01R.cyl L.str (x ++ w i)) := fun i _ j _ hij => hdisj i j hij
  show ∑ ω ∈ P01R.cyl L.str x, L.μ ω = ∑ i, ∑ ω ∈ P01R.cyl L.str (x ++ w i), L.μ ω
  rw [hunion, Finset.sum_biUnion hpd]

theorem textMass_nonneg (y : List Sym) : 0 ≤ L.textMass y :=
  Finset.sum_nonneg (fun ω _ => L.μ_nonneg ω)

/-- A text that is a prefix of a text is equal to it (the symbol `EOS` occurs only at the end). -/
theorem eq_of_isText_prefix {a b : List Sym} (ha : IsText eos N a) (hb : IsText eos N b)
    (hab : a <+: b) : a = b := by
  obtain ⟨t, rfl⟩ := hab
  cases t with
  | nil => simp
  | cons s t =>
    exfalso
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp ha.1
    have hmem : eos ∈ a := by rw [hys]; simp
    have hne : (s :: t) ≠ [] := List.cons_ne_nil s t
    apply hb.2.2
    rw [List.dropLast_append_of_ne_nil hne]
    exact List.mem_append_left _ hmem

/-- The cylinder of a text is the set of the realizations whose text is it. -/
theorem cyl_text_eq {y : List Sym} (hy : IsText eos N y) :
    L.cyl y = univ.filter (fun ω => L.str ω = y) := by
  ext ω
  simp only [FiniteLanguage.cyl, P01R.cyl, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact (eq_of_isText_prefix hy (L.Y ω).2 h).symm
  · intro h
    rw [← h]

/-- The mass of the cylinder of a text is the law of language of the text. -/
theorem P_text {y : List Sym} (hy : IsText eos N y) : L.P y = L.textMass y := by
  unfold FiniteLanguage.P P01R.cylP
  have := cyl_text_eq L hy
  unfold FiniteLanguage.cyl at this
  rw [this]
  rfl

/-- The cylinder of a string of length `N` without `EOS` is empty, so its mass is zero. -/
theorem P_horizon {y : List Sym} (hl : y.length = N) (he : eos ∉ y) : L.P y = 0 := by
  unfold FiniteLanguage.P P01R.cylP
  refine Finset.sum_eq_zero (fun ω hω => ?_)
  exfalso
  simp only [P01R.cyl, mem_filter, mem_univ, true_and] at hω
  have hlen : (L.str ω).length ≤ N := (L.Y ω).2.2.1
  have hle := hω.length_le
  have heq : y = L.str ω := hω.eq_of_length (by omega)
  apply he
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (L.Y ω).2.1
  have hys' : L.str ω = ys ++ [eos] := hys
  rw [heq, hys']
  simp

/-- The mass of the cylinder of a complete string `x w` is the mass of the realizations of the cylinder
of `x` whose text continues `x` by exactly `w`. -/
theorem P_append_eq_fiber (x w : List Sym) (hw : w ∈ completeContinuations eos N x) :
    L.P (x ++ w) = ∑ ω ∈ (L.cyl x).filter (fun ω => (L.str ω).drop x.length = w), L.μ ω := by
  have hw' := mem_completeContinuations.mp hw
  by_cases hT : IsText eos N (x ++ w)
  · rw [L.P_text hT]
    unfold FiniteLanguage.textMass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_univ, true_and, FiniteLanguage.cyl, P01R.cyl]
    constructor
    · intro hs
      refine ⟨?_, ?_⟩
      · rw [hs]
        exact List.prefix_append x w
      · rw [hs]
        exact List.drop_left' rfl
    · rintro ⟨hp, hd⟩
      have hs : x ++ (L.str ω).drop x.length = L.str ω := List.prefix_iff_eq_append.mp hp
      rw [hd] at hs
      exact hs.symm
  · have hH : (x ++ w).length = N ∧ eos ∉ x ++ w := by
      rcases hw' with h | h
      · exact absurd h hT
      · exact h
    rw [L.P_horizon hH.1 hH.2]
    symm
    refine Finset.sum_eq_zero (fun ω hω => ?_)
    exfalso
    simp only [mem_filter, FiniteLanguage.cyl, P01R.cyl, mem_univ, true_and] at hω
    obtain ⟨hp, hd⟩ := hω
    have hs : x ++ (L.str ω).drop x.length = L.str ω := List.prefix_iff_eq_append.mp hp
    rw [hd] at hs
    exact hT (by rw [hs]; exact (L.Y ω).2)

/-- The continuation law of a prefix of positive mass is a probability on its complete continuations:
`∑_w P_x(w) = 1`. -/
theorem sum_cont_completeContinuations (x : List Sym) (hx : 0 < L.P x) :
    ∑ w ∈ completeContinuations eos N x, L.cont x w = 1 := by
  have e : ∀ w ∈ completeContinuations eos N x, L.cont x w =
      (∑ ω ∈ (L.cyl x).filter (fun ω => (L.str ω).drop x.length = w), L.μ ω) / L.P x := by
    intro w hw
    have hc : L.cont x w = L.P (x ++ w) / L.P x := rfl
    rw [hc, L.P_append_eq_fiber x w hw]
  rw [Finset.sum_congr rfl e, ← Finset.sum_div]
  have hs : ∑ w ∈ completeContinuations eos N x,
      ∑ ω ∈ (L.cyl x).filter (fun ω => (L.str ω).drop x.length = w), L.μ ω = L.P x := by
    show _ = ∑ ω ∈ L.cyl x, L.μ ω
    refine Finset.sum_fiberwise_of_maps_to
      (g := fun ω => (L.str ω).drop x.length) (fun ω hω => ?_) L.μ
    simp only [FiniteLanguage.cyl, P01R.cyl, mem_filter, mem_univ, true_and] at hω
    rw [mem_completeContinuations]
    have hs : x ++ (L.str ω).drop x.length = L.str ω := List.prefix_iff_eq_append.mp hω
    show x ++ (L.str ω).drop x.length ∈ AugmentedTerminal eos N
    rw [hs]
    exact Or.inl (L.Y ω).2
  rw [hs, div_self hx.ne']

/-- Definition 202. For a prefix `x` of positive mass the continuation law of the language
`P_x(w) = P(x w) / P(x)` is a probability on the complete continuations of `x`, that is, a `CompletionLaw`;
`P_x` is thus an admissible value of the law `Q` of Definition 202. -/
def completionLaw (x : List Sym) (hx : 0 < L.P x) : CompletionLaw eos N x where
  law := L.cont x
  nonneg _ := div_nonneg (cylP_nonneg L.str (fun ω => (L.μ_pos ω).le) _)
    (cylP_nonneg L.str (fun ω => (L.μ_pos ω).le) _)
  sum_one := L.sum_cont_completeContinuations x hx

end FiniteLanguage

/-! ### Units of the semantic hierarchy (Lemmas 198, 200, 201) -/

namespace SemanticHierarchy
variable {Q : Type*} {C : Q → Type*} {S : P01.Signature Q C} {A0 : ∀ q, Set (C q)}
  {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} {L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill}
  {T : Type*} [Fintype T] [DecidableEq T] {lev : ℕ} (H : SemanticHierarchy S A0 L T lev)

/-- The unit of level `k + 1` is the unit of level `k` extended by the type of the next occurrence
(`E_k` is a function of `E_{k+1}` by truncation). -/
theorem accUnit_succ (k : ℕ) (hk : k < lev) (ω : L.Ω) :
    H.accUnit (k + 1) hk ω =
      Fin.snoc (α := fun _ => T) (H.accUnit k hk.le ω) (H.typeAt ω ⟨k, hk⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [accUnit]
  · simp [accUnit]

theorem accUnit_succ_eq_iff (k : ℕ) (hk : k < lev) (τ : Fin k → T) (t : T) (ω : L.Ω) :
    H.accUnit (k + 1) hk ω = Fin.snoc (α := fun _ => T) τ t ↔
      H.accUnit k hk.le ω = τ ∧ H.typeAt ω ⟨k, hk⟩ = t := by
  rw [accUnit_succ]
  constructor
  · intro h
    have h1 := congrArg Fin.init h
    have h2 := congrFun h (Fin.last k)
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem cyl_nil_eq_univ : P01R.cyl L.str ([] : List Sym) = univ := by
  ext ω
  simp [P01R.cyl]

theorem mass_eq_typeMass (k : ℕ) (hk : k ≤ lev) (τ : Fin k → T) :
    H.mass k hk τ = typeMass L.μ L.str (H.accUnit k hk) [] τ := by
  unfold mass typeMass
  rw [cyl_nil_eq_univ (L := L)]

theorem typeMass_nonneg (k : ℕ) (hk : k ≤ lev) (x : List Sym) (τ : Fin k → T) :
    0 ≤ typeMass L.μ L.str (H.accUnit k hk) x τ :=
  Finset.sum_nonneg (fun ω _ => L.μ_nonneg ω)

theorem typeMass_mono (k : ℕ) (hk : k ≤ lev) (x y : List Sym) (τ : Fin k → T) :
    typeMass L.μ L.str (H.accUnit k hk) (x ++ y) τ ≤
      typeMass L.μ L.str (H.accUnit k hk) x τ :=
  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (cyl_append_subset L.str x y))
    (fun ω _ _ => L.μ_nonneg ω)

theorem mass_nonneg (k : ℕ) (hk : k ≤ lev) (τ : Fin k → T) : 0 ≤ H.mass k hk τ :=
  Finset.sum_nonneg (fun ω _ => L.μ_nonneg ω)

/-- The mass of a unit of level `k` at a prefix is the sum of the masses of its upper refinements. -/
theorem typeMass_succ_sum (k : ℕ) (hk : k < lev) (x : List Sym) (τ : Fin k → T) :
    typeMass L.μ L.str (H.accUnit k hk.le) x τ =
      ∑ t, typeMass L.μ L.str (H.accUnit (k + 1) hk) x (Fin.snoc (α := fun _ => T) τ t) := by
  unfold typeMass
  rw [← Finset.sum_fiberwise ((cyl L.str x).filter (fun ω => H.accUnit k hk.le ω = τ))
    (fun ω => H.typeAt ω ⟨k, hk⟩) L.μ]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter, accUnit_succ_eq_iff]

theorem mass_succ_sum (k : ℕ) (hk : k < lev) (τ : Fin k → T) :
    H.mass k hk.le τ = ∑ t, H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) := by
  simp only [mass_eq_typeMass]
  exact typeMass_succ_sum H k hk [] τ

theorem mass_succ_le (k : ℕ) (hk : k < lev) (τ : Fin k → T) (t : T) :
    H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) ≤ H.mass k hk.le τ := by
  rw [H.mass_succ_sum k hk τ]
  exact Finset.single_le_sum (f := fun t => H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t))
    (fun t _ => mass_nonneg H _ _ _) (mem_univ t)

theorem mass_eq_multiplicity_mul (k : ℕ) (hk : k < lev) (τ : Fin k → T) (c : ℝ)
    (h : ∀ t, 0 < H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) →
      H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) = c) :
    H.mass k hk.le τ = H.multiplicity k hk τ * c := by
  rw [H.mass_succ_sum k hk τ, ← Finset.sum_filter_add_sum_filter_not univ
    (fun t => 0 < H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t))]
  have h1 : ∑ t ∈ univ.filter (fun t => 0 < H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t)),
      H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) = H.multiplicity k hk τ * c := by
    rw [Finset.sum_congr rfl (fun t ht => h t (mem_filter.mp ht).2)]
    simp [multiplicity]
  have h2 : ∑ t ∈ univ.filter
      (fun t => ¬ 0 < H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t)),
      H.mass (k + 1) hk (Fin.snoc (α := fun _ => T) τ t) = 0 :=
    Finset.sum_eq_zero (fun t ht => le_antisymm (not_lt.mp (mem_filter.mp ht).2)
      (mass_nonneg H _ _ _))
  rw [h1, h2, add_zero]

/-! #### Variants -/

theorem variants_nonneg (k : ℕ) (hk : k ≤ lev) (x : List Sym) (hx : 0 < L.P x) (τ : Fin k → T) :
    0 ≤ H.variants k hk x τ :=
  div_nonneg (typeMass_nonneg H k hk x τ) hx.le

theorem variants_pos_iff (k : ℕ) (hk : k ≤ lev) (x : List Sym) (hx : 0 < L.P x) (τ : Fin k → T) :
    0 < H.variants k hk x τ ↔ 0 < typeMass L.μ L.str (H.accUnit k hk) x τ :=
  div_pos_iff_of_pos_right hx

theorem mem_variantSupport (k : ℕ) (hk : k ≤ lev) (x : List Sym) (τ : Fin k → T) :
    τ ∈ H.variantSupport k hk x ↔ 0 < H.variants k hk x τ := by
  simp [variantSupport]

theorem variantSupport_mono (k : ℕ) (hk : k ≤ lev) (x y : List Sym) (hx : 0 < L.P x)
    (hxy : 0 < L.P (x ++ y)) : H.variantSupport k hk (x ++ y) ⊆ H.variantSupport k hk x := by
  intro τ hτ
  rw [mem_variantSupport, variants_pos_iff H k hk _ hxy] at hτ
  rw [mem_variantSupport, variants_pos_iff H k hk _ hx]
  exact lt_of_lt_of_le hτ (typeMass_mono H k hk x y τ)

theorem typeMass_eq_zero_of_not_mem_image (k : ℕ) (hk : k ≤ lev) (x : List Sym) (τ : Fin k → T)
    (h : τ ∉ univ.image (H.accUnit k hk)) :
    typeMass L.μ L.str (H.accUnit k hk) x τ = 0 := by
  unfold typeMass
  refine Finset.sum_eq_zero (fun ω hω => ?_)
  exact absurd (mem_image.mpr ⟨ω, mem_univ ω, (mem_filter.mp hω).2⟩) h

/-- A sum over the values of the unit that occur equals the sum over the support of the variants. -/
theorem sum_image_eq_sum_support (k : ℕ) (hk : k ≤ lev) (x : List Sym) (hx : 0 < L.P x)
    (f : (Fin k → T) → ℝ) (hf : ∀ τ, H.variants k hk x τ = 0 → f τ = 0) :
    ∑ τ ∈ univ.image (H.accUnit k hk), f τ = ∑ τ ∈ H.variantSupport k hk x, f τ := by
  have hsub : H.variantSupport k hk x ⊆ univ.image (H.accUnit k hk) := by
    intro τ hτ
    by_contra hn
    have h0 := typeMass_eq_zero_of_not_mem_image H k hk x τ hn
    have := (variants_pos_iff H k hk x hx τ).mp ((mem_variantSupport H k hk x τ).mp hτ)
    linarith
  symm
  refine Finset.sum_subset hsub (fun τ _ hτ => hf τ ?_)
  rw [mem_variantSupport] at hτ
  exact le_antisymm (not_lt.mp hτ) (variants_nonneg H k hk x hx τ)

/-- The probability of a unit of level `k + 1` is the product of the probability of the lower unit and the
conditional probability of the type of the next occurrence. -/
theorem variants_succ (k : ℕ) (hk : k < lev) (x : List Sym) (τ : Fin k → T) (t : T) :
    H.variants (k + 1) hk x (Fin.snoc (α := fun _ => T) τ t) =
      H.variants k hk.le x τ * H.condOnUnit k hk.le x τ (H.typeEvent k hk t) := by
  have e := ladder_conditional_factor L.μ L.str (H.accUnit k hk.le)
    (fun ω => H.typeAt ω ⟨k, hk⟩) L.μ_nonneg x τ t
  unfold variants condOnUnit typeEvent
  rw [← e]
  unfold postType typeMass resMass
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter, accUnit_succ_eq_iff]

theorem variants_succ_sum (k : ℕ) (hk : k < lev) (x : List Sym) (τ : Fin k → T) :
    ∑ t, H.variants (k + 1) hk x (Fin.snoc (α := fun _ => T) τ t) = H.variants k hk.le x τ := by
  unfold variants postType
  rw [← Finset.sum_div, ← typeMass_succ_sum H k hk x τ]

/-- Bayes' formula for the variants at a lengthened prefix, with the sum over all units
(the units that do not occur have zero mass). -/
theorem variants_narrow (k : ℕ) (hk : k ≤ lev) (x y : List Sym) (hxy : 0 < L.P (x ++ y))
    (τ : Fin k → T) :
    H.variants k hk (x ++ y) τ =
      H.variants k hk x τ * H.condOnUnit k hk x τ (L.cyl (x ++ y)) /
        ∑ τ', H.variants k hk x τ' * H.condOnUnit k hk x τ' (L.cyl (x ++ y)) := by
  have h := refine_bayes L.str (H.accUnit k hk) L.μ_nonneg x y τ hxy
  have hsum : ∑ τ' ∈ univ.image (H.accUnit k hk),
      postType L.μ L.str (H.accUnit k hk) x τ' *
        condLaw L.μ L.str (H.accUnit k hk) x τ' (P01R.cyl L.str (x ++ y)) =
      ∑ τ', H.variants k hk x τ' * H.condOnUnit k hk x τ' (L.cyl (x ++ y)) := by
    unfold variants condOnUnit FiniteLanguage.cyl
    refine Finset.sum_subset (subset_univ _) (fun τ' _ hτ' => ?_)
    have h0 := typeMass_eq_zero_of_not_mem_image H k hk x τ' hτ'
    simp [postType, h0]
  rw [hsum] at h
  exact h

/-- An exactly recognized unit has only upper variants that refine it, and there are at most
`K_k(τ)` of them. -/
theorem exactly_recognized_refines (k : ℕ) (hk : k < lev) (x : List Sym) (hx : 0 < L.P x)
    (τ : Fin k → T) (h : H.ExactlyRecognized k hk.le x τ) :
    (∀ σ ∈ H.variantSupport (k + 1) hk x, ∃ t,
        σ = Fin.snoc (α := fun _ => T) τ t ∧ 0 < H.mass (k + 1) hk σ) ∧
      (H.variantSupport (k + 1) hk x).card ≤ H.multiplicity k hk τ := by
  unfold ExactlyRecognized at h
  have key : ∀ σ ∈ H.variantSupport (k + 1) hk x, ∃ t,
      σ = Fin.snoc (α := fun _ => T) τ t ∧ 0 < H.mass (k + 1) hk σ := by
    intro σ hσ
    have hσ' := (mem_variantSupport H _ _ _ _).mp hσ
    have hsn : σ = Fin.snoc (α := fun _ => T) (Fin.init σ) (σ (Fin.last k)) :=
      (Fin.snoc_init_self σ).symm
    have hv := variants_succ H k hk x (Fin.init σ) (σ (Fin.last k))
    rw [← hsn] at hv
    have hpos : 0 < H.variants k hk.le x (Fin.init σ) := by
      by_contra hn
      have h0 : H.variants k hk.le x (Fin.init σ) = 0 :=
        le_antisymm (not_lt.mp hn) (variants_nonneg H k hk.le x hx _)
      rw [hv, h0, zero_mul] at hσ'
      exact lt_irrefl _ hσ'
    have hmem : Fin.init σ ∈ H.variantSupport k hk.le x := (mem_variantSupport H _ _ _ _).mpr hpos
    rw [h] at hmem
    have hτ : Fin.init σ = τ := Finset.mem_singleton.mp hmem
    refine ⟨σ (Fin.last k), ?_, ?_⟩
    · rw [hτ] at hsn
      exact hsn
    · have h1 := (variants_pos_iff H (k + 1) hk x hx σ).mp hσ'
      have h2 := typeMass_mono H (k + 1) hk [] x σ
      rw [List.nil_append] at h2
      rw [mass_eq_typeMass]
      exact lt_of_lt_of_le h1 h2
  refine ⟨key, ?_⟩
  calc (H.variantSupport (k + 1) hk x).card
      ≤ ((univ.filter (fun t : T => 0 < H.mass (k + 1) hk
          (Fin.snoc (α := fun _ => T) τ t))).image
          (fun t => Fin.snoc (α := fun _ => T) τ t)).card := by
        apply Finset.card_le_card
        intro σ hσ
        obtain ⟨t, ht, hm⟩ := key σ hσ
        rw [mem_image]
        refine ⟨t, mem_filter.mpr ⟨mem_univ t, ?_⟩, ht.symm⟩
        rw [← ht]
        exact hm
    _ ≤ H.multiplicity k hk τ := Finset.card_image_le

/-- The law of the next symbol is a mixture over the units of the support of the variants. -/
theorem next_symbol_mixture_aux (k : ℕ) (hk : k ≤ lev) (x : List Sym) (hx : 0 < L.P x)
    (a : Sym) :
    L.P (x ++ [a]) / L.P x =
      ∑ τ ∈ H.variantSupport k hk x, H.variants k hk x τ *
        H.condOnUnit k hk x τ (L.cyl (x ++ [a])) := by
  have h := next_mixture L.μ L.str (H.accUnit k hk) L.μ_nonneg x a
  have h2 := sum_image_eq_sum_support H k hk x hx
    (fun τ => H.variants k hk x τ * H.condOnUnit k hk x τ (L.cyl (x ++ [a])))
    (fun τ h0 => by simp [h0])
  exact h.trans h2

/-! #### Interpretation of a complete string (Definition 202) -/

theorem interp_nonneg (k : ℕ) (hk : k ≤ lev) (y : List Sym) (s : Option (Fin k → T)) :
    0 ≤ H.interp k hk y s := by
  unfold interp
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (Finset.sum_nonneg (fun ω _ => L.μ_nonneg ω)) (L.textMass_nonneg y)

theorem interp_filter_eq (k : ℕ) (hk : k ≤ lev) (y : List Sym) (τ : Fin k → T) :
    univ.filter (fun ω => L.str ω = y ∧ some (H.accUnit k hk ω) = some τ) =
      (univ.filter (fun ω => L.str ω = y)).filter (fun ω => H.accUnit k hk ω = τ) := by
  ext ω
  simp only [mem_filter, mem_univ, true_and, Option.some.injEq]

theorem interp_sum_one (k : ℕ) (hk : k ≤ lev) (y : List Sym) :
    ∑ s, H.interp k hk y s = 1 := by
  rw [Fintype.sum_option]
  unfold interp
  by_cases h : L.textMass y = 0
  · simp [h]
  · simp only [if_neg h]
    have h0 : (univ.filter (fun ω => L.str ω = y ∧ some (H.accUnit k hk ω) = none)) = ∅ := by
      ext ω
      simp
    rw [h0, ← Finset.sum_div]
    have hs : ∑ τ : Fin k → T, ∑ ω ∈ univ.filter
        (fun ω => L.str ω = y ∧ some (H.accUnit k hk ω) = some τ), L.μ ω = L.textMass y := by
      calc ∑ τ : Fin k → T, ∑ ω ∈ univ.filter
            (fun ω => L.str ω = y ∧ some (H.accUnit k hk ω) = some τ), L.μ ω
          = ∑ τ : Fin k → T, ∑ ω ∈ (univ.filter (fun ω => L.str ω = y)).filter
              (fun ω => H.accUnit k hk ω = τ), L.μ ω :=
            Finset.sum_congr rfl (fun τ _ => by rw [interp_filter_eq])
        _ = L.textMass y := Finset.sum_fiberwise _ _ _
    rw [hs]
    simp [h]

theorem interp_succ_some (k : ℕ) (hk : k < lev) (y : List Sym) (τ : Fin k → T) :
    H.interp k hk.le y (some τ) =
      ∑ t, H.interp (k + 1) hk y (some (Fin.snoc (α := fun _ => T) τ t)) := by
  unfold interp
  by_cases h : L.textMass y = 0
  · simp [h]
  · simp only [if_neg h]
    rw [← Finset.sum_div]
    congr 1
    have e : ∀ t : T, univ.filter (fun ω => L.str ω = y ∧
        some (H.accUnit (k + 1) hk ω) = some (Fin.snoc (α := fun _ => T) τ t)) =
        (univ.filter (fun ω => L.str ω = y ∧ some (H.accUnit k hk.le ω) = some τ)).filter
          (fun ω => H.typeAt ω ⟨k, hk⟩ = t) := by
      intro t
      ext ω
      simp only [mem_filter, mem_univ, true_and, Option.some.injEq, accUnit_succ_eq_iff]
      tauto
    simp only [e]
    exact (Finset.sum_fiberwise _ _ _).symm

theorem interp_succ_none (k : ℕ) (hk : k < lev) (y : List Sym) :
    H.interp k hk.le y none = H.interp (k + 1) hk y none := by
  unfold interp
  by_cases h : L.textMass y = 0
  · simp [h]
  · simp [h]

/-- Definition 202 (properties of the interpretation). For every complete string `y` the interpretation
`κ_k(· | y)` is a probability on the units of level `k` and `⊥` for every level `k`, and the
interpretations of the levels are consistent with the truncation `E_{k+1} ↦ E_k`, with `⊥` going to `⊥`:
`κ_k(τ | y) = ∑_t κ_{k+1}((τ, t) | y)` and `κ_k(⊥ | y) = κ_{k+1}(⊥ | y)`. -/
theorem interpretation_properties (y : List Sym) :
    (∀ (k : ℕ) (hk : k ≤ lev), (∀ s, 0 ≤ H.interp k hk y s) ∧ ∑ s, H.interp k hk y s = 1) ∧
    (∀ (k : ℕ) (hk : k < lev),
      (∀ τ : Fin k → T, H.interp k hk.le y (some τ) =
        ∑ t, H.interp (k + 1) hk y (some (Fin.snoc (α := fun _ => T) τ t))) ∧
      H.interp k hk.le y none = H.interp (k + 1) hk y none) :=
  ⟨fun k hk => ⟨fun s => H.interp_nonneg k hk y s, H.interp_sum_one k hk y⟩,
    fun k hk => ⟨fun τ => H.interp_succ_some k hk y τ, H.interp_succ_none k hk y⟩⟩

/-- The mass of the realizations of the cylinder of `x` with the given unit and the given continuation
after `x`, divided by the mass `P(x)`, is the term of `variants_of_language_law`. -/
theorem variants_of_language_law_term (x : List Sym) (k : ℕ) (hk : k ≤ lev) (τ : Fin k → T)
    (w : List Sym) (hw : w ∈ completeContinuations eos N x) :
    L.cont x w * H.interp k hk (x ++ w) (some τ) =
      (∑ ω ∈ ((L.cyl x).filter (fun ω => H.accUnit k hk ω = τ)).filter
        (fun ω => (L.str ω).drop x.length = w), L.μ ω) / L.P x := by
  have hw' := mem_completeContinuations.mp hw
  have hc : L.cont x w = L.P (x ++ w) / L.P x := rfl
  have hF : ((L.cyl x).filter (fun ω => H.accUnit k hk ω = τ)).filter
      (fun ω => (L.str ω).drop x.length = w) =
      univ.filter (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = some τ) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Option.some.injEq, FiniteLanguage.cyl, P01R.cyl]
    constructor
    · rintro ⟨⟨hp, hacc⟩, hd⟩
      have hs : x ++ (L.str ω).drop x.length = L.str ω := List.prefix_iff_eq_append.mp hp
      rw [hd] at hs
      exact ⟨hs.symm, hacc⟩
    · rintro ⟨hs, hacc⟩
      refine ⟨⟨?_, hacc⟩, ?_⟩
      · rw [hs]
        exact List.prefix_append x w
      · rw [hs]
        exact List.drop_left' rfl
  rw [hF, hc]
  by_cases hT : IsText eos N (x ++ w)
  · have hP : L.P (x ++ w) = L.textMass (x ++ w) := L.P_text hT
    have hnum_le : ∑ ω ∈ univ.filter
        (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = some τ), L.μ ω ≤
        L.textMass (x ++ w) := by
      unfold FiniteLanguage.textMass
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => L.μ_nonneg ω)
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact hω.1
    have hnum_nonneg : 0 ≤ ∑ ω ∈ univ.filter
        (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = some τ), L.μ ω :=
      Finset.sum_nonneg (fun ω _ => L.μ_nonneg ω)
    by_cases h0 : L.textMass (x ++ w) = 0
    · have hnum : ∑ ω ∈ univ.filter
          (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = some τ), L.μ ω = 0 :=
        le_antisymm (hnum_le.trans h0.le) hnum_nonneg
      have hi : H.interp k hk (x ++ w) (some τ) = 0 := by
        unfold interp
        rw [if_pos h0]
        simp
      rw [hi, hnum]
      simp
    · have hi : H.interp k hk (x ++ w) (some τ) =
          (∑ ω ∈ univ.filter
            (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = some τ), L.μ ω) /
            L.textMass (x ++ w) := by
        unfold interp
        rw [if_neg h0]
      rw [hi, hP, div_mul_div_comm, mul_comm (L.P x) (L.textMass (x ++ w)),
        mul_div_mul_left _ _ h0]
  · have hH : (x ++ w).length = N ∧ eos ∉ x ++ w := by
      rcases hw' with h | h
      · exact absurd h hT
      · exact h
    have hP : L.P (x ++ w) = 0 := L.P_horizon hH.1 hH.2
    have hempty : univ.filter
        (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = some τ) = ∅ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Finset.not_mem_empty, iff_false]
      rintro ⟨hs, -⟩
      exact hT (by rw [← hs]; exact (L.Y ω).2)
    rw [hempty, hP]
    simp

/-- Definition 202 (the law of the language). For a prefix `x` of positive mass the continuation law
of the language, `P_x(w) = P(x w) / P(x)`, taken on the complete continuations, gives by the same
interpretation the variants of Definition 199:
`∑_w P_x(w) κ_k(τ | x w) = r^k_x(τ)`. -/
theorem variants_of_language_law (x : List Sym) (_hx : 0 < L.P x) (k : ℕ) (hk : k ≤ lev)
    (τ : Fin k → T) :
    ∑ w ∈ completeContinuations eos N x, L.cont x w * H.interp k hk (x ++ w) (some τ) =
      H.variants k hk x τ := by
  rw [Finset.sum_congr rfl (fun w hw => H.variants_of_language_law_term x k hk τ w hw),
    ← Finset.sum_div]
  unfold variants postType typeMass
  congr 1
  refine Finset.sum_fiberwise_of_maps_to
    (g := fun ω => (L.str ω).drop x.length) (fun ω hω => ?_) L.μ
  simp only [mem_filter, FiniteLanguage.cyl, P01R.cyl, mem_univ, true_and] at hω
  rw [mem_completeContinuations]
  have hs : x ++ (L.str ω).drop x.length = L.str ω := List.prefix_iff_eq_append.mp hω.1
  show x ++ (L.str ω).drop x.length ∈ AugmentedTerminal eos N
  rw [hs]
  exact Or.inl (L.Y ω).2

/-- A complete continuation `w` of `x` with `P(x w) = 0` contributes nothing to the value `⊥` of the
interpretation: `P_x(w) κ_k(⊥ | x w) = 0`. -/
theorem cont_mul_interp_none (x w : List Sym) (hw : w ∈ completeContinuations eos N x) (k : ℕ)
    (hk : k ≤ lev) : L.cont x w * H.interp k hk (x ++ w) none = 0 := by
  have hw' := mem_completeContinuations.mp hw
  unfold interp
  by_cases h0 : L.textMass (x ++ w) = 0
  · rw [if_pos h0]
    have hP : L.P (x ++ w) = 0 := by
      by_cases hT : IsText eos N (x ++ w)
      · rw [L.P_text hT]
        exact h0
      · have hH : (x ++ w).length = N ∧ eos ∉ x ++ w := by
          rcases hw' with h | h
          · exact absurd h hT
          · exact h
        exact L.P_horizon hH.1 hH.2
    have hc : L.cont x w = L.P (x ++ w) / L.P x := rfl
    simp [hc, hP]
  · rw [if_neg h0]
    have hempty : univ.filter
        (fun ω => L.str ω = x ++ w ∧ some (H.accUnit k hk ω) = none) = ∅ := by
      ext ω
      simp
    simp [hempty]

/-- Definition 202. For a prefix `x` of positive mass the variants of level `k` of the law `P_x` of the
language, taken as a law of complete continuations (`FiniteLanguage.completionLaw`), are the variants
`r^k_x` of Definition 199, and the value `⊥` has the variant `0`:
`r_x^{P_x,k}(τ) = r^k_x(τ)` and `r_x^{P_x,k}(⊥) = 0`. -/
theorem variantsOfLaw_completionLaw (x : List Sym) (hx : 0 < L.P x) (k : ℕ) (hk : k ≤ lev) :
    (∀ τ : Fin k → T, H.variantsOfLaw (L.completionLaw x hx) k hk (some τ) = H.variants k hk x τ) ∧
      H.variantsOfLaw (L.completionLaw x hx) k hk none = 0 := by
  refine ⟨fun τ => H.variants_of_language_law x hx k hk τ, ?_⟩
  unfold variantsOfLaw
  exact Finset.sum_eq_zero (fun w hw => H.cont_mul_interp_none x w hw k hk)

end SemanticHierarchy

end

end LTIntRelease.LTInt.Ch2
