/- Language and semantic patterns.
In the paper: Sections 2.9, 2.12, 2.13; Appendix G.3.
Related paper statements: Definition 165, Definition 187, Remark 189, Theorem 190, Theorem 191,
  Proposition 192, Definition 196, Definition 199, Lemma 200, Lemma 824, Lemma 825,
  Proposition 826. -/
import LTIntRelease.Chapter02.Revised.Law

/-!
# Chapter 2 of the paper: recognition of an unfinished pattern

Formalization of the statements of the paper listed in the header.
A further lemma of this part is in the module `LateContrast`.

A realization `ω` of a finite probabilistic language carries the type of a distinguished occurrence `pt ω` and
an assignment of roles `ra ω`; events are finite sets of realizations. The law of the future after
a prefix `x` is the conditional probability on the cylinder `Ω_x`. The bounds are proved for all events on `Ω`;
events on a not yet read continuation are a special case, so the bound on the total variation
of the continuation laws follows from the bound for each event.
-/

namespace LTIntRelease.LTInt.P01R
noncomputable section
open Finset

/-! ## Residual structure of an unfinished manifestation -/

section Residual
variable {Ω Sym Ty As : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq Sym] [DecidableEq Ty]
  [DecidableEq As]
variable (μ : Ω → ℝ) (Y : Ω → List Sym) (pt : Ω → Ty) (ra : Ω → As)

/- Paper: Definition 165 "Joint distribution" (Section 2.9);
   Definition 187 "Posterior distribution" (Section 2.12). -/
/-- Residual mass `M_x(p,a)`. -/
def resMass (x : List Sym) (p : Ty) (a : As) : ℝ :=
  ∑ ω ∈ (cyl Y x).filter (fun ω => pt ω = p ∧ ra ω = a), μ ω

/- Paper: Definition 187 "Posterior distribution" (Section 2.12);
   Remark 189 "Recognition and filling" (Section 2.12);
   Definition 199 "Variants of a level of the hierarchy" (Section 2.13). -/
/-- Possible types `Π(x)`. -/
def possTypes (x : List Sym) : Set Ty := {p | ∃ a, 0 < resMass μ Y pt ra x p a}

/- Paper: Definition 187 "Posterior distribution" (Section 2.12);
   Remark 189 "Recognition and filling" (Section 2.12). -/
/-- Still admissible fillings `A_p(x)`. -/
def admFill (x : List Sym) (p : Ty) : Set As := {a | 0 < resMass μ Y pt ra x p a}

/- Paper: Definition 187 "Posterior distribution" (Section 2.12);
   Definition 196 "Semantic hierarchy and embedding multiplicity" (Section 2.13). -/
/-- Mass of the type `p` in the cylinder `x`. -/
def typeMass (x : List Sym) (p : Ty) : ℝ := ∑ ω ∈ (cyl Y x).filter (fun ω => pt ω = p), μ ω

/- Paper: Definition 187 "Posterior distribution" (Section 2.12);
   Remark 189 "Recognition and filling" (Section 2.12);
   Definition 199 "Variants of a level of the hierarchy" (Section 2.13). -/
/-- Posterior probability of the type `r_x(p)`. -/
def postType (x : List Sym) (p : Ty) : ℝ := typeMass μ Y pt x p / cylP μ Y x

/- Paper: Definition 187 "Posterior distribution" (Section 2.12);
   Remark 189 "Recognition and filling" (Section 2.12). -/
/-- Conditional law given the type `μ^p_x(E)`. -/
def condLaw (x : List Sym) (p : Ty) (E : Finset Ω) : ℝ :=
  (∑ ω ∈ (cyl Y x ∩ E).filter (fun ω => pt ω = p), μ ω) / typeMass μ Y pt x p

/- Paper: Definition 165 "Joint distribution" (Section 2.9). -/
/-- Conditional probability of an event given a prefix `P(E | Ω_x)`. -/
def condP (x : List Sym) (E : Finset Ω) : ℝ := (∑ ω ∈ cyl Y x ∩ E, μ ω) / cylP μ Y x

/- Paper: Definition 187 "Posterior distribution" (Section 2.12). -/
/-- Support of a feature `g` at a prefix `x`: the values with positive residual mass.
The feature `g = h ∘ pt` gives the coarse type, the feature `ω ↦ [s(ω)]` the content class. -/
def featSupp {Z : Type*} [DecidableEq Z] (g : Ω → Z) (x : List Sym) : Set Z :=
  {z | 0 < ∑ ω ∈ (cyl Y x).filter (fun ω => g ω = z), μ ω}

omit [DecidableEq Ω] in
/- Paper: Definition 187 "Posterior distribution" (Section 2.12). -/
/-- `r_x(p) = (1/P(x)) Σ_a M_x(p,a)`, as in the paper. -/
theorem typeMass_eq_sum (x : List Sym) (p : Ty) :
    typeMass μ Y pt x p = ∑ a ∈ univ.image ra, resMass μ Y pt ra x p a := by
  unfold typeMass resMass
  rw [← Finset.sum_fiberwise_of_maps_to (s := (cyl Y x).filter (fun ω => pt ω = p))
    (t := univ.image ra) (g := ra) (fun ω _ => mem_image_of_mem ra (mem_univ ω))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.filter_filter]

omit [DecidableEq Ω] in
/- Paper: Theorem 190 "Posterior distribution" (Section 2.12). -/
theorem cyl_append_subset (x y : List Sym) : cyl Y (x ++ y) ⊆ cyl Y x := by
  intro ω hω
  simp only [cyl, mem_filter, mem_univ, true_and] at hω ⊢
  exact (List.prefix_append x y).trans hω

variable {μ}

omit [DecidableEq Ω] in
/- Paper: Theorem 190 "Posterior distribution" (Section 2.12);
   Lemma 824 "Continuation and type" (Appendix G.3). -/
theorem resMass_mono (hμ : ∀ ω, 0 ≤ μ ω) (x y : List Sym) (p : Ty) (a : As) :
    resMass μ Y pt ra (x ++ y) p a ≤ resMass μ Y pt ra x p a :=
  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (cyl_append_subset Y x y))
    (fun ω _ _ => hμ ω)

omit [DecidableEq Ω] in
/- Paper: Theorem 190 "Posterior distribution" (Section 2.12);
   Lemma 200 "Narrowing of variants" (Section 2.13). -/
/-- Item 1: the possible types do not expand. -/
theorem possTypes_mono (hμ : ∀ ω, 0 ≤ μ ω) (x y : List Sym) :
    possTypes μ Y pt ra (x ++ y) ⊆ possTypes μ Y pt ra x := by
  rintro p ⟨a, ha⟩
  exact ⟨a, lt_of_lt_of_le ha (resMass_mono Y pt ra hμ x y p a)⟩

omit [DecidableEq Ω] in
/- Paper: Theorem 190 "Posterior distribution" (Section 2.12). -/
/-- Item 1: the admissible fillings do not expand. -/
theorem admFill_mono (hμ : ∀ ω, 0 ≤ μ ω) (x y : List Sym) (p : Ty) :
    admFill μ Y pt ra (x ++ y) p ⊆ admFill μ Y pt ra x p := fun a ha =>
  lt_of_lt_of_le ha (resMass_mono Y pt ra hμ x y p a)

omit [DecidableEq Ω] in
/- Paper: Theorem 190 "Posterior distribution" (Section 2.12). -/
/-- Item 1: the support of any feature, in particular of the coarse type and of the content
class, does not expand. -/
theorem featSupp_mono (hμ : ∀ ω, 0 ≤ μ ω) {Z : Type*} [DecidableEq Z] (g : Ω → Z)
    (x y : List Sym) : featSupp μ Y g (x ++ y) ⊆ featSupp μ Y g x := fun _ hz =>
  lt_of_lt_of_le hz (Finset.sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (cyl_append_subset Y x y)) (fun ω _ _ => hμ ω))

omit [DecidableEq Ω] in
theorem possTypes_nonempty (hμ : ∀ ω, 0 ≤ μ ω) {x : List Sym} (hx : 0 < cylP μ Y x) :
    (possTypes μ Y pt ra x).Nonempty := by
  have hlt : ∑ ω ∈ cyl Y x, (0 : ℝ) < ∑ ω ∈ cyl Y x, μ ω := by
    rw [Finset.sum_const_zero]
    exact hx
  obtain ⟨ω, hω, hpos⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨pt ω, ra ω, lt_of_lt_of_le hpos ?_⟩
  exact Finset.single_le_sum (fun ω' _ => hμ ω') (mem_filter.mpr ⟨hω, rfl, rfl⟩)

omit [DecidableEq Ω] in
/- Paper: Theorem 190 "Posterior distribution" (Section 2.12);
   Lemma 824 "Continuation and type" (Appendix G.3). -/
/-- Item 1: an exactly recognized type is preserved on all continuations
of positive mass. -/
theorem exact_type_persists (hμ : ∀ ω, 0 ≤ μ ω) {x y : List Sym} {p : Ty}
    (hx : possTypes μ Y pt ra x = {p}) (hxy : 0 < cylP μ Y (x ++ y)) :
    possTypes μ Y pt ra (x ++ y) = {p} := by
  have hsub : possTypes μ Y pt ra (x ++ y) ⊆ {p} := by
    rw [← hx]
    exact possTypes_mono Y pt ra hμ x y
  obtain ⟨q, hq⟩ := possTypes_nonempty Y pt ra hμ hxy
  have hqp : q = p := hsub hq
  refine Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ?_)
  rw [← hqp]
  exact hq

/- Paper: Remark 189 "Recognition and filling" (Section 2.12);
   Theorem 190 "Posterior distribution" (Section 2.12). -/
/-- Item 1: the set of fillings can strictly decrease. Example: two
realizations with texts `[0,0]` and `[0,1]`, one type and a filling equal to the last symbol. -/
theorem admFill_strict_example :
    admFill (fun _ : Bool => (1 : ℝ)) (fun ω : Bool => [false, ω]) (fun _ => ()) id
        ([false] ++ [true]) () ⊂
      admFill (fun _ : Bool => (1 : ℝ)) (fun ω : Bool => [false, ω]) (fun _ => ()) id
        [false] () := by
  refine ⟨admFill_mono (fun ω : Bool => [false, ω]) (fun _ => ()) id (fun _ => zero_le_one)
    [false] [true] (), fun h => ?_⟩
  have hf : false ∈ admFill (fun _ : Bool => (1 : ℝ)) (fun ω : Bool => [false, ω])
      (fun _ => ()) id [false] () := by
    simp [admFill, resMass, cyl]
    exact ⟨false, by simp⟩
  have := h hf
  simp [admFill, resMass, cyl] at this
  obtain ⟨ω, hω⟩ := this
  simp only [Finset.mem_filter] at hω
  have h2 : ω = false := hω.2
  rw [hω.1.2] at h2
  exact absurd h2 (by decide)

/-- Summand of the mixture over types. -/
theorem condTerm (hμ : ∀ ω, 0 ≤ μ ω) (x : List Sym) (p : Ty) (E : Finset Ω) :
    postType μ Y pt x p * condLaw μ Y pt x p E =
      (∑ ω ∈ (cyl Y x ∩ E).filter (fun ω => pt ω = p), μ ω) / cylP μ Y x := by
  unfold postType condLaw
  by_cases h0 : typeMass μ Y pt x p = 0
  · have hz : ∑ ω ∈ (cyl Y x ∩ E).filter (fun ω => pt ω = p), μ ω = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg (fun ω _ => hμ ω))
      rw [← h0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inter_subset_left)
        (fun ω _ _ => hμ ω)
    rw [h0, hz]
    simp
  · rw [div_mul_div_comm, mul_comm (typeMass μ Y pt x p), mul_div_mul_right _ _ h0]

/- Paper: Theorem 190 "Posterior distribution" (Section 2.12);
   Lemma 824 "Continuation and type" (Appendix G.3). -/
/-- Item 2: the law of the future is a mixture over types. -/
theorem future_mixture (hμ : ∀ ω, 0 ≤ μ ω) (x : List Sym) (E : Finset Ω) :
    condP μ Y x E = ∑ p ∈ univ.image pt, postType μ Y pt x p * condLaw μ Y pt x p E := by
  simp_rw [condTerm Y pt hμ x _ E]
  rw [← Finset.sum_div]
  unfold condP
  congr 1
  exact (Finset.sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem pt (mem_univ ω)) μ).symm

/- Paper: Theorem 190 "Posterior distribution" (Section 2.12). -/
/-- Item 3: refinement is the restriction of the conditional measure to `Ω_{xy}` with normalization. -/
theorem refine_restrict (hμ : ∀ ω, 0 ≤ μ ω) (x y : List Sym) (E : Finset Ω)
    (hxy : 0 < cylP μ Y (x ++ y)) :
    condP μ Y (x ++ y) E = condP μ Y x (cyl Y (x ++ y) ∩ E) / condP μ Y x (cyl Y (x ++ y)) := by
  have hx : 0 < cylP μ Y x := lt_of_lt_of_le hxy (cylP_mono Y hμ x y)
  have hsub := cyl_append_subset Y x y
  have h1 : cyl Y x ∩ (cyl Y (x ++ y) ∩ E) = cyl Y (x ++ y) ∩ E := by
    rw [← inter_assoc, inter_eq_right.mpr hsub]
  have h2 : cyl Y x ∩ cyl Y (x ++ y) = cyl Y (x ++ y) := inter_eq_right.mpr hsub
  unfold condP
  rw [h1, h2, div_div_div_cancel_right₀ hx.ne']
  rfl

/-- Item 3: refinement does not transfer mass between fixed types. -/
theorem refine_condLaw (hμ : ∀ ω, 0 ≤ μ ω) (x y : List Sym) (p : Ty) (E : Finset Ω) :
    condLaw μ Y pt (x ++ y) p E =
      condLaw μ Y pt x p (cyl Y (x ++ y) ∩ E) / condLaw μ Y pt x p (cyl Y (x ++ y)) := by
  have hsub := cyl_append_subset Y x y
  have h1 : cyl Y x ∩ (cyl Y (x ++ y) ∩ E) = cyl Y (x ++ y) ∩ E := by
    rw [← inter_assoc, inter_eq_right.mpr hsub]
  have h2 : cyl Y x ∩ cyl Y (x ++ y) = cyl Y (x ++ y) := inter_eq_right.mpr hsub
  unfold condLaw
  rw [h1, h2]
  by_cases h0 : typeMass μ Y pt x p = 0
  · have h0' : typeMass μ Y pt (x ++ y) p = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg (fun ω _ => hμ ω))
      rw [← h0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
        (fun ω _ _ => hμ ω)
    rw [h0, h0']
    simp
  · rw [div_div_div_cancel_right₀ h0]
    rfl

/- Paper: Theorem 190 "Posterior distribution" (Section 2.12);
   Lemma 200 "Narrowing of variants" (Section 2.13). -/
/-- Item 3: Bayes' formula for the posterior probability of a type. -/
theorem refine_bayes (hμ : ∀ ω, 0 ≤ μ ω) (x y : List Sym) (p : Ty)
    (hxy : 0 < cylP μ Y (x ++ y)) :
    postType μ Y pt (x ++ y) p = postType μ Y pt x p * condLaw μ Y pt x p (cyl Y (x ++ y)) /
      ∑ p' ∈ univ.image pt, postType μ Y pt x p' * condLaw μ Y pt x p' (cyl Y (x ++ y)) := by
  have hx : 0 < cylP μ Y x := lt_of_lt_of_le hxy (cylP_mono Y hμ x y)
  have h2 : cyl Y x ∩ cyl Y (x ++ y) = cyl Y (x ++ y) :=
    inter_eq_right.mpr (cyl_append_subset Y x y)
  rw [← future_mixture Y pt hμ x (cyl Y (x ++ y)), condTerm Y pt hμ x p]
  unfold condP postType
  rw [h2, div_div_div_cancel_right₀ hx.ne']
  rfl

/-- Bound for a mixture of two parts, used in item 4. -/
theorem mix_bound {m mp m' e ep e' : ℝ} (hm : 0 < m) (hm_eq : m = mp + m') (he : e = ep + e')
    (h1 : 0 ≤ ep) (h2 : ep ≤ mp) (h3 : 0 ≤ e') (h4 : e' ≤ m') :
    |e / m - ep / mp| ≤ 1 - mp / m := by
  rcases (le_trans h1 h2).lt_or_eq with hmp | hmp
  · subst he hm_eq
    have hne := hm.ne'
    rw [div_sub_div _ _ hm.ne' hmp.ne', abs_div, abs_of_pos (mul_pos hm hmp),
      div_le_iff₀ (mul_pos hm hmp)]
    have hrhs : (1 - mp / (mp + m')) * ((mp + m') * mp) = m' * mp := by
      field_simp
      ring
    rw [hrhs, abs_le]
    constructor <;> nlinarith [mul_nonneg h3 hmp.le, mul_nonneg (sub_nonneg.mpr h4) hmp.le,
      mul_nonneg (le_trans h3 h4) h1, mul_nonneg (le_trans h3 h4) (sub_nonneg.mpr h2)]
  · have hep : ep = 0 := le_antisymm (by rw [hmp]; exact h2) h1
    rw [← hmp, hep, div_zero, sub_zero, zero_div, sub_zero, abs_le]
    constructor
    · have : 0 ≤ e / m := div_nonneg (by rw [he, hep]; linarith) hm.le
      linarith
    · rw [div_le_one hm, he, hm_eq, hep, ← hmp]
      linarith

/- Paper: Theorem 190 "Posterior distribution" (Section 2.12);
   Lemma 824 "Continuation and type" (Appendix G.3). -/
/-- Item 4: `|P(E | Ω_x) − μ^p_x(E)| ≤ 1 − r_x(p)` for every event `E`;
hence for `r_x(p) ≥ 1 − ε` the total variation of the laws of the future is at most `ε`. -/
theorem future_close (hμ : ∀ ω, 0 ≤ μ ω) (x : List Sym) (p : Ty) (E : Finset Ω)
    (hx : 0 < cylP μ Y x) :
    |condP μ Y x E - condLaw μ Y pt x p E| ≤ 1 - postType μ Y pt x p := by
  unfold condP condLaw postType
  exact mix_bound hx (Finset.sum_filter_add_sum_filter_not (cyl Y x) (fun ω => pt ω = p) μ).symm
    (Finset.sum_filter_add_sum_filter_not (cyl Y x ∩ E) (fun ω => pt ω = p) μ).symm
    (Finset.sum_nonneg (fun ω _ => hμ ω))
    (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inter_subset_left)
      (fun ω _ _ => hμ ω))
    (Finset.sum_nonneg (fun ω _ => hμ ω))
    (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inter_subset_left)
      (fun ω _ _ => hμ ω))

omit [DecidableEq Ω] in
theorem postType_le_one (hμ : ∀ ω, 0 ≤ μ ω) (x : List Sym) (p : Ty) (hx : 0 < cylP μ Y x) :
    postType μ Y pt x p ≤ 1 := by
  unfold postType
  rw [div_le_one hx]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ => hμ ω)

/-! ## Geometry of type tests -/

/-- Distance from the external forecast of the tests to the forecast given the type `p`. -/
theorem tests_dist (hμ : ∀ ω, 0 ≤ μ ω) {J : Type*} [Fintype J] (Bt : J → Finset Ω)
    (x : List Sym) (hx : 0 < cylP μ Y x) (p : Ty) :
    dist (fun j => condP μ Y x (Bt j)) (fun j => condLaw μ Y pt x p (Bt j)) ≤
      1 - postType μ Y pt x p := by
  rw [dist_pi_le_iff (sub_nonneg.mpr (postType_le_one Y pt hμ x p hx))]
  intro j
  rw [Real.dist_eq]
  exact future_close Y pt hμ x p (Bt j) hx

/- Paper: Proposition 192 "Geometry of type tests" (Section 2.12);
   Proposition 826 "Recognition by tests" (Appendix G.3). -/
/-- Item 1: `dist_∞(E_x, C_p) ≤ ε`. Convexity, compactness and the embedding
`C_p ⊆ [0,1]^d` are not needed for this item. -/
theorem type_tests_close (hμ : ∀ ω, 0 ≤ μ ω) {J : Type*} [Fintype J] (Bt : J → Finset Ω)
    (x : List Sym) (hx : 0 < cylP μ Y x) (Cs : Ty → Set (J → ℝ)) (p : Ty)
    (hp : (fun j => condLaw μ Y pt x p (Bt j)) ∈ Cs p) {ε : ℝ}
    (hr : 1 - ε ≤ postType μ Y pt x p) :
    Metric.infDist (fun j => condP μ Y x (Bt j)) (Cs p) ≤ ε := by
  have h1 := tests_dist Y pt hμ Bt x hx p
  exact (Metric.infDist_le_dist_of_mem hp).trans (by linarith)

/- Paper: Proposition 192 "Geometry of type tests" (Section 2.12);
   Proposition 826 "Recognition by tests" (Appendix G.3). -/
/-- Item 2: if `‖E − E_x‖_∞ ≤ η` and `2(ε + η) < γ`, the type `p` is the unique
minimum of the distance `q ↦ dist_∞(E, C_q)`. Only nonemptiness of the sets `C_q` is needed. -/
theorem type_tests_unique (hμ : ∀ ω, 0 ≤ μ ω) {J : Type*} [Fintype J] (Bt : J → Finset Ω)
    (x : List Sym) (hx : 0 < cylP μ Y x) (Cs : Ty → Set (J → ℝ)) (p : Ty)
    (hp : (fun j => condLaw μ Y pt x p (Bt j)) ∈ Cs p) (hne : ∀ q, (Cs q).Nonempty)
    {γ ε η : ℝ} (hsep : ∀ q q', q ≠ q' → ∀ y ∈ Cs q, ∀ z ∈ Cs q', γ ≤ dist y z)
    (hr : 1 - ε ≤ postType μ Y pt x p) (E : J → ℝ)
    (hE : dist E (fun j => condP μ Y x (Bt j)) ≤ η) (hγ : 2 * (ε + η) < γ) (q : Ty)
    (hq : q ≠ p) :
    Metric.infDist E (Cs p) < Metric.infDist E (Cs q) := by
  have h1 := tests_dist Y pt hμ Bt x hx p
  have hEp : dist E (fun j => condLaw μ Y pt x p (Bt j)) ≤ ε + η := by
    have := dist_triangle E (fun j => condP μ Y x (Bt j)) (fun j => condLaw μ Y pt x p (Bt j))
    linarith
  have hlow : γ - (ε + η) ≤ Metric.infDist E (Cs q) := by
    rw [Metric.le_infDist (hne q)]
    intro y hy
    have h2 := hsep p q (Ne.symm hq) _ hp y hy
    have h3 := dist_triangle (fun j => condLaw μ Y pt x p (Bt j)) E y
    rw [dist_comm (fun j => condLaw μ Y pt x p (Bt j)) E] at h3
    linarith
  have hup : Metric.infDist E (Cs p) ≤ ε + η := (Metric.infDist_le_dist_of_mem hp).trans hEp
  linarith

end Residual

/-! ## Maximal inequality for partitions -/

section Maximal
variable {Ω Z T : Type*} [Fintype Ω] [DecidableEq Z]

/-- Cell of the partition by the observation `obs t`. The index `t` is a time moment in the maximal inequality or
a set of roles in the Hoeffding–Efron–Stein decomposition (module `Contrasts`). -/
def cellOf (obs : T → Ω → Z) (t : T) (ω : Ω) : Finset Ω :=
  univ.filter (fun ω' => obs t ω' = obs t ω)

/-- Conditional mean of `f` over the cell of the partition `obs t` under the weights `μ`. -/
def condE (μ f : Ω → ℝ) (obs : T → Ω → Z) (t : T) (ω : Ω) : ℝ :=
  (∑ ω' ∈ cellOf obs t ω, μ ω' * f ω') / ∑ ω' ∈ cellOf obs t ω, μ ω'

/-- Realizations for which the conditional mean on the interval `[k, t]` first reaches `δ`
at the moment `t`. -/
def hitSet (μ f : Ω → ℝ) (obs : ℕ → Ω → Z) (k : ℕ) (δ : ℝ) (t : ℕ) : Finset Ω :=
  univ.filter (fun ω => δ ≤ condE μ f obs t ω ∧ ∀ s ∈ Ico k t, condE μ f obs s ω < δ)

theorem condE_congr (μ f : Ω → ℝ) (obs : T → Ω → Z) {t : T} {ω ω' : Ω}
    (h : obs t ω' = obs t ω) : condE μ f obs t ω' = condE μ f obs t ω := by
  have : cellOf obs t ω' = cellOf obs t ω := by
    unfold cellOf
    rw [h]
  unfold condE
  rw [this]

/-- Martingale property: on a set composed of cells of level `t`, the sum does not change
when `f` is replaced by its conditional mean. -/
theorem cell_sum (μ f : Ω → ℝ) (obs : T → Ω → Z) (hμ : ∀ ω, 0 ≤ μ ω) (t : T) (S : Finset Ω)
    (hS : ∀ ω ∈ S, ∀ ω', obs t ω' = obs t ω → ω' ∈ S) :
    ∑ ω ∈ S, μ ω * condE μ f obs t ω = ∑ ω ∈ S, μ ω * f ω := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem (obs t) hω)
      (fun ω => μ ω * condE μ f obs t ω),
    ← Finset.sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem (obs t) hω)
      (fun ω => μ ω * f ω)]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  obtain ⟨ω0, hω0, rfl⟩ := mem_image.mp hz
  have hfib : S.filter (fun ω => obs t ω = obs t ω0) = cellOf obs t ω0 := by
    ext ω
    simp only [mem_filter, cellOf, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hS ω0 hω0 ω h, h⟩⟩
  rw [hfib]
  have hc : ∀ ω ∈ cellOf obs t ω0, μ ω * condE μ f obs t ω = μ ω * condE μ f obs t ω0 := by
    intro ω hω
    simp only [cellOf, mem_filter, mem_univ, true_and] at hω
    rw [condE_congr μ f obs hω]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
  unfold condE
  by_cases hD : ∑ ω' ∈ cellOf obs t ω0, μ ω' = 0
  · have h0 : ∀ ω ∈ cellOf obs t ω0, μ ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hμ ω)).mp hD
    have hN : ∑ ω' ∈ cellOf obs t ω0, μ ω' * f ω' = 0 :=
      Finset.sum_eq_zero (fun ω hω => by rw [h0 ω hω, zero_mul])
    rw [hD, hN]
    simp
  · field_simp

/- Paper: Lemma 825 "Simultaneous protection up to the horizon" (Appendix G.3). -/
/-- Doob's maximal inequality for a nonnegative martingale of conditional means over
successively refined partitions. No sign condition on `δ` is needed: for `δ ≤ 0` the left-hand side is nonpositive. -/
theorem doob_maximal (μ f : Ω → ℝ) (obs : ℕ → Ω → Z) (hμ : ∀ ω, 0 ≤ μ ω) (hf : ∀ ω, 0 ≤ f ω)
    (hrefine : ∀ s t, s ≤ t → ∀ ω ω', obs t ω = obs t ω' → obs s ω = obs s ω')
    (k N : ℕ) (δ : ℝ) :
    δ * ∑ ω ∈ univ.filter (fun ω => ∃ t ∈ Icc k N, δ ≤ condE μ f obs t ω), μ ω ≤
      ∑ ω, μ ω * f ω := by
  classical
  have hunion : univ.filter (fun ω => ∃ t ∈ Icc k N, δ ≤ condE μ f obs t ω) =
      (Icc k N).biUnion (hitSet μ f obs k δ) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hitSet]
    constructor
    · intro h
      have hP : ∃ t, t ∈ Icc k N ∧ δ ≤ condE μ f obs t ω := by
        obtain ⟨t, ht, h'⟩ := h
        exact ⟨t, ht, h'⟩
      refine ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2, fun s hs => ?_⟩
      have hs' := mem_Ico.mp hs
      by_contra hns
      push_neg at hns
      exact Nat.find_min hP hs'.2
        ⟨mem_Icc.mpr ⟨hs'.1, hs'.2.le.trans (mem_Icc.mp (Nat.find_spec hP).1).2⟩, hns⟩
    · rintro ⟨t, ht, hδt, -⟩
      exact ⟨t, ht, hδt⟩
  have hdisj : Set.PairwiseDisjoint (↑(Icc k N) : Set ℕ) (hitSet μ f obs k δ) := by
    intro t ht t' ht' hne
    show Disjoint (hitSet μ f obs k δ t) (hitSet μ f obs k δ t')
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [hitSet, mem_filter, mem_univ, true_and] at h1 h2
    have hkt : k ≤ t := (mem_Icc.mp (mem_coe.mp ht)).1
    have hkt' : k ≤ t' := (mem_Icc.mp (mem_coe.mp ht')).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h1.1 (not_le.mpr (h2.2 t (mem_Ico.mpr ⟨hkt, hlt⟩)))
    · exact absurd h2.1 (not_le.mpr (h1.2 t' (mem_Ico.mpr ⟨hkt', hlt⟩)))
  have hcellA : ∀ t, ∀ ω ∈ hitSet μ f obs k δ t, ∀ ω', obs t ω' = obs t ω →
      ω' ∈ hitSet μ f obs k δ t := by
    intro t ω hω ω' hobs
    have hsame : ∀ s, s ≤ t → condE μ f obs s ω' = condE μ f obs s ω := fun s hs =>
      condE_congr μ f obs (hrefine s t hs ω' ω hobs)
    simp only [hitSet, mem_filter, mem_univ, true_and] at hω ⊢
    refine ⟨by rw [hsame t le_rfl]; exact hω.1, fun s hs => ?_⟩
    rw [hsame s (mem_Ico.mp hs).2.le]
    exact hω.2 s hs
  rw [hunion, Finset.sum_biUnion hdisj, Finset.mul_sum]
  calc ∑ t ∈ Icc k N, δ * ∑ ω ∈ hitSet μ f obs k δ t, μ ω
      ≤ ∑ t ∈ Icc k N, ∑ ω ∈ hitSet μ f obs k δ t, μ ω * condE μ f obs t ω := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun ω hω => ?_)
        have h1 : δ ≤ condE μ f obs t ω := by
          simp only [hitSet, mem_filter, mem_univ, true_and] at hω
          exact hω.1
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (hμ ω)
    _ = ∑ t ∈ Icc k N, ∑ ω ∈ hitSet μ f obs k δ t, μ ω * f ω :=
        Finset.sum_congr rfl (fun t _ => cell_sum μ f obs hμ t _ (hcellA t))
    _ = ∑ ω ∈ (Icc k N).biUnion (hitSet μ f obs k δ), μ ω * f ω :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ ω, μ ω * f ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun ω _ _ => mul_nonneg (hμ ω) (hf ω))

end Maximal

/-! ## Stability of early recognition -/

section Early
variable {Ω Sym : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq Sym]
variable (μ : Ω → ℝ) (Y : Ω → List Sym)

/-- Observation of the first `t` symbols of a text. The text after `EOS` is not padded: the partition by
`List.take t` coincides with the partition by padded prefixes of length `t`. -/
def prefObs : ℕ → Ω → List Sym := fun t ω => (Y ω).take t

/-- Posterior probability `r_t(ω)` of the event `B` after the first `t` symbols of the text `ω`. -/
def postAt (B : Finset Ω) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ ω' ∈ cellOf (prefObs Y) t ω ∩ B, μ ω') / ∑ ω' ∈ cellOf (prefObs Y) t ω, μ ω'

omit [Fintype Ω] [DecidableEq Ω] [DecidableEq Sym] in
theorem prefObs_refine :
    ∀ s t, s ≤ t → ∀ ω ω', prefObs Y t ω = prefObs Y t ω' → prefObs Y s ω = prefObs Y s ω' := by
  intro s t hst ω ω' h
  have h' := congrArg (List.take s) h
  simp only [prefObs, List.take_take, min_eq_left hst] at h' ⊢
  exact h'

variable {μ}

/- Paper: Theorem 191 "Stability of early recognition" (Section 2.12);
   Lemma 825 "Simultaneous protection up to the horizon" (Appendix G.3). -/
/-- If `r_k = μ(B | Ω_x) ≥ 1 − ε`, then the probability of at least one drop
of the posterior probability to `1 − δ` on the interval `[k, N]` is at most `ε/δ`. It suffices that `δ > 0`. -/
theorem early_recognition_stable (hμ : ∀ ω, 0 ≤ μ ω) (B : Finset Ω) (x : List Sym)
    (hx : 0 < cylP μ Y x) {ε δ : ℝ} (hδ : 0 < δ)
    (hr : 1 - ε ≤ (∑ ω ∈ cyl Y x ∩ B, μ ω) / cylP μ Y x) (N : ℕ) :
    (∑ ω ∈ (cyl Y x).filter (fun ω => ∃ t ∈ Icc x.length N, postAt μ Y B t ω ≤ 1 - δ), μ ω) /
      cylP μ Y x ≤ ε / δ := by
  classical
  set μ' : Ω → ℝ := fun ω => if ω ∈ cyl Y x then μ ω else 0 with hμ'def
  set f : Ω → ℝ := fun ω => if ω ∈ B then 0 else 1 with hfdef
  have hμ' : ∀ ω, 0 ≤ μ' ω := fun ω => by
    simp only [hμ'def]
    split_ifs
    · exact hμ ω
    · exact le_rfl
  have hf : ∀ ω, 0 ≤ f ω := fun ω => by
    simp only [hfdef]
    split_ifs <;> norm_num
  have hmax := doob_maximal μ' f (prefObs Y) hμ' hf (prefObs_refine Y) x.length N δ
  have hsub : ∀ ω ∈ cyl Y x, ∀ t, x.length ≤ t → cellOf (prefObs Y) t ω ⊆ cyl Y x := by
    intro ω hω t ht ω' hω'
    simp only [cellOf, prefObs, mem_filter, mem_univ, true_and] at hω'
    simp only [cyl, mem_filter, mem_univ, true_and] at hω ⊢
    rw [List.prefix_iff_eq_take] at hω ⊢
    have h' := congrArg (List.take x.length) hω'
    simp only [List.take_take, min_eq_left ht] at h'
    rw [h']
    exact hω
  have hcond : ∀ ω ∈ cyl Y x, 0 < μ ω → ∀ t, x.length ≤ t →
      condE μ' f (prefObs Y) t ω = 1 - postAt μ Y B t ω := by
    intro ω hω hpos t ht
    have hs := hsub ω hω t ht
    have hD : 0 < ∑ ω' ∈ cellOf (prefObs Y) t ω, μ ω' :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun ω' _ => hμ ω') (by simp [cellOf]))
    have e1 : ∑ ω' ∈ cellOf (prefObs Y) t ω, μ' ω' = ∑ ω' ∈ cellOf (prefObs Y) t ω, μ ω' :=
      Finset.sum_congr rfl (fun ω' h => by simp only [hμ'def, if_pos (hs h)])
    have e2 : ∑ ω' ∈ cellOf (prefObs Y) t ω, μ' ω' * f ω' =
        ∑ ω' ∈ cellOf (prefObs Y) t ω, μ ω' - ∑ ω' ∈ cellOf (prefObs Y) t ω ∩ B, μ ω' := by
      rw [← Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ω' h => ?_)
      simp only [hμ'def, hfdef, if_pos (hs h)]
      split_ifs <;> ring
    unfold condE postAt
    rw [e1, e2, sub_div, div_self hD.ne']
  set S1 := (cyl Y x).filter (fun ω => ∃ t ∈ Icc x.length N, postAt μ Y B t ω ≤ 1 - δ) with hS1
  set S2 := univ.filter (fun ω => ∃ t ∈ Icc x.length N, δ ≤ condE μ' f (prefObs Y) t ω)
    with hS2
  have hS12 : ∑ ω ∈ S1, μ ω ≤ ∑ ω ∈ S2, μ' ω := by
    rw [← Finset.sum_filter_of_ne (p := fun ω => 0 < μ ω)
      (fun ω _ h => lt_of_le_of_ne (hμ ω) (Ne.symm h))]
    calc ∑ ω ∈ S1.filter (fun ω => 0 < μ ω), μ ω
        = ∑ ω ∈ S1.filter (fun ω => 0 < μ ω), μ' ω := by
          refine Finset.sum_congr rfl (fun ω h => ?_)
          have hc : ω ∈ cyl Y x := (mem_filter.mp (mem_filter.mp h).1).1
          simp only [hμ'def, if_pos hc]
      _ ≤ ∑ ω ∈ S2, μ' ω := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hμ' ω)
          intro ω h
          obtain ⟨h1, hpos⟩ := mem_filter.mp h
          obtain ⟨hcyl, t, ht, hpost⟩ := mem_filter.mp h1
          refine mem_filter.mpr ⟨mem_univ _, t, ht, ?_⟩
          rw [hcond ω hcyl hpos t (mem_Icc.mp ht).1]
          linarith
  have hfsum : ∑ ω, μ' ω * f ω = cylP μ Y x - ∑ ω ∈ cyl Y x ∩ B, μ ω := by
    have hpt : ∀ ω, μ' ω * f ω =
        (if ω ∈ cyl Y x then μ ω else 0) - (if ω ∈ cyl Y x ∩ B then μ ω else 0) := by
      intro ω
      by_cases h1 : ω ∈ cyl Y x <;> by_cases h2 : ω ∈ B <;> simp [hμ'def, hfdef, h1, h2]
    rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.sum_ite_mem, univ_inter, univ_inter]
    rfl
  have hB : (1 - ε) * cylP μ Y x ≤ ∑ ω ∈ cyl Y x ∩ B, μ ω := (le_div_iff₀ hx).mp hr
  rw [div_le_div_iff₀ hx hδ]
  have h3 : δ * ∑ ω ∈ S1, μ ω ≤ δ * ∑ ω ∈ S2, μ' ω := mul_le_mul_of_nonneg_left hS12 hδ.le
  linarith [hmax, h3, hfsum, hB]

end Early

end

end LTIntRelease.LTInt.P01R
