/- Operational factorization and semantic capacity.
In the paper: Sections 4.7, 4.8, 5.4.
Related paper statements: Definition 427, Theorem 431, Corollary 434, Definition 436,
  Proposition 437, Corollary 438, Proposition 440, Remark 441, Proposition 442, Theorem 444,
  Corollary 477. -/
import LTIntRelease.Chapter04.Core.OperationalFactor

namespace LTIntRelease.LTInt.P03.Suffix

noncomputable section

variable {X A Y H : Type*}

/- Paper: Definition 427 "Observation of the output at a given boundary" (Section 4.7). -/
def support (I : X → A) (O : X → Set Y) (a : A) : Set Y :=
  {y | ∃ x, I x = a ∧ y ∈ O x}

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7). -/
def overlap (U : A → Set Y) (a b : A) : Prop :=
  ∃ y, y ∈ U a ∧ y ∈ U b

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7). -/
def component (U : A → Set Y) : A → Quotient (Relation.EqvGen.setoid (overlap U)) :=
  Quotient.mk _

-- The observer is only required to act on responses that occur.

/- Paper: Definition 427 "Observation of the output at a given boundary" (Section 4.7). -/
def Reads (U : A → Set Y) (f : A → H) : Prop :=
  ∃ d : {y : Y // ∃ a, y ∈ U a} → H, ∀ a y (hy : y ∈ U a),
    d ⟨y, a, hy⟩ = f a

/- Paper: Definition 427 "Observation of the output at a given boundary" (Section 4.7). -/
theorem support_iff (I : X → A) (O : X → Set Y) (f : A → H) (d : Y → H) :
    (∀ x y, y ∈ O x → d y = f (I x)) ↔
      ∀ a y, y ∈ support I O a → d y = f a := by
  constructor
  · rintro h a y ⟨x, rfl, hy⟩
    exact h x y hy
  · exact fun h x y hy => h (I x) y ⟨x, rfl, hy⟩

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7);
   Proposition 440 "Refinement of the observation and the error threshold" (Section 4.7);
   Corollary 477 "Number of recoverable classes" (Section 5.4). -/
theorem decode_iff (U : A → Set Y) (f : A → H) :
    Reads U f ↔ ∀ a b, overlap U a b → f a = f b := by
  constructor
  · rintro ⟨d, hd⟩ a b ⟨y, ha, hb⟩
    exact (hd a y ha).symm.trans (hd b y hb)
  · intro h
    refine ⟨fun y => f (Classical.choose y.property), ?_⟩
    intro a y hy
    exact h _ a ⟨y, Classical.choose_spec (show ∃ b, y ∈ U b from ⟨a, hy⟩), hy⟩

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7). -/
theorem component_iff (U : A → Set Y) (f : A → H) :
    Reads U f ↔ ∀ a b, component U a = component U b → f a = f b := by
  rw [decode_iff]
  constructor
  · intro h a b e
    have he : Relation.EqvGen (overlap U) a b := Quotient.exact e
    clear e
    induction he with
    | rel a b hab => exact h a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc
  · intro h a b hab
    exact h a b (Quotient.sound (Relation.EqvGen.rel a b hab))

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7). -/
theorem component_decoder (U : A → Set Y) : Reads U (component U) :=
  (component_iff _ _).2 fun _ _ h => h

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7);
   Remark 441 "Comparison of complete live boundaries" (Section 4.7);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8);
   Corollary 477 "Number of recoverable classes" (Section 5.4). -/
theorem component_universal (U : A → Set Y) (f : A → H) :
    Reads U f ↔ ∃! g : Quotient (Relation.EqvGen.setoid (overlap U)) → H,
      ∀ a, g (component U a) = f a := by
  apply (component_iff U f).trans
  apply velocity_factors_iff
  intro q
  refine Quotient.inductionOn q ?_
  exact fun a => ⟨a, rfl⟩

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7). -/
def posterior (U : A → Set Y) (y : Y) : Set A := {a | y ∈ U a}

/- Paper: Theorem 431 "Extraction on the entire domain" (Section 4.7). -/
theorem posterior_overlap (U : A → Set Y) (a b : A) :
    overlap (fun i => {s : Set A | s ∈ Set.range (posterior U) ∧ i ∈ s}) a b ↔
      overlap U a b := by
  constructor
  · rintro ⟨s, ⟨⟨y, rfl⟩, ha⟩, _, hb⟩
    exact ⟨y, ha, hb⟩
  · rintro ⟨y, ha, hb⟩
    exact ⟨posterior U y, ⟨⟨y, rfl⟩, ha⟩, ⟨y, rfl⟩, hb⟩

/- Paper: Corollary 434 "Number of independent features" (Section 4.7). -/
theorem readable_scalar (U : A → Set Y) (f : A → ℝ) :
    Reads U f ↔ f ∈ fiberSpace (component U) :=
  component_iff U f

/- Paper: Corollary 434 "Number of independent features" (Section 4.7). -/
theorem readable_card [Finite A] (U : A → Set Y) :
    Module.finrank ℝ (fiberSpace (component U)) = Nat.card (Set.range (component U)) :=
  fiberSpace_finrank _

/- Paper: Corollary 434 "Number of independent features" (Section 4.7). -/
theorem candidate_kernel (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) :
    V ⊓ fiberSpace (component U) = V ⊓ LinearMap.ker (contrast (component U)) :=
  operationalCandidate_kernel _ _

/- Paper: Corollary 434 "Number of independent features" (Section 4.7). -/
def difference (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) :
    V →ₗ[ℝ] ({p : A × A // overlap U p.1 p.2} → ℝ) where
  toFun f p := f.val p.val.1 - f.val p.val.2
  map_add' f g := by funext p; simp; ring
  map_smul' c f := by funext p; simp; ring

/- Paper: Corollary 434 "Number of independent features" (Section 4.7). -/
theorem difference_kernel (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) (f : V) :
    f ∈ LinearMap.ker (difference U V) ↔ Reads U f.val := by
  rw [LinearMap.mem_ker, decode_iff]
  constructor
  · intro h a b e
    exact sub_eq_zero.mp (congrFun h ⟨(a,b), e⟩)
  · intro h
    funext p
    exact sub_eq_zero.mpr (h _ _ p.property)

/- Paper: Corollary 434 "Number of independent features" (Section 4.7). -/
theorem dimension [Finite A] (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) :
    Module.finrank ℝ (LinearMap.ker (difference U V)) =
      Module.finrank ℝ V - Module.finrank ℝ (LinearMap.range (difference U V)) := by
  have h := (difference U V).finrank_range_add_finrank_ker
  omega

/- Paper: Corollary 434 "Number of independent features" (Section 4.7);
   Corollary 477 "Number of recoverable classes" (Section 5.4). -/
theorem required_bound [Finite A] (U : A → Set Y) (p : A → H)
    (h : Reads U p) (hp : Function.Surjective p) :
    Nat.card H ≤ Nat.card (Set.range (component U)) := by
  obtain ⟨g, hg, _⟩ := (component_universal U p).1 h
  apply Nat.card_le_card_of_surjective (fun z : Set.range (component U) => g z.val)
  intro v
  obtain ⟨a, rfl⟩ := hp v
  exact ⟨⟨component U a, a, rfl⟩, hg a⟩

/- Paper: Definition 436 "Admissible code" (Section 4.7). -/
def Separate (U : A → Set Y) (S : Finset A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, overlap U a b → a = b

/- Paper: Definition 436 "Admissible code" (Section 4.7);
   Proposition 437 "Maximum number of messages" (Section 4.7). -/
theorem code_iff (U : A → Set Y) (S : Finset A) :
    Reads (fun a : ↥S => U a) (fun a => a.val) ↔ Separate U S := by
  rw [decode_iff]
  constructor
  · exact fun h a ha b hb => h ⟨a, ha⟩ ⟨b, hb⟩
  · exact fun h a b => h a a.property b b.property

/- Paper: Proposition 437 "Maximum number of messages" (Section 4.7). -/
theorem optimum [Fintype A] (U : A → Set Y) (legal : Finset A → Prop)
    (empty : legal ∅) :
    ∃ S, legal S ∧ Reads (fun a : ↥S => U a) (fun a => a.val) ∧
      ∀ T, legal T → Separate U T → T.card ≤ S.card := by
  classical
  let L := Finset.univ.filter (fun S : Finset A => legal S ∧ Separate U S)
  have hn : L.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty, ?_⟩⟩
    simp [Separate]
  obtain ⟨S, hs, hm⟩ := Finset.exists_max_image L Finset.card hn
  obtain ⟨_, hl, he⟩ := Finset.mem_filter.mp hs
  exact ⟨S, hl, (code_iff U S).2 he, fun T ht hy =>
    hm T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hy⟩)⟩

/- Paper: Corollary 438 "Choice of realizations of a single label" (Section 4.7). -/
theorem table_iff (I : X → A) (O : X → Set Y) (T : Set X) :
    Reads (support (fun x : T => I x) (fun x => O x)) id ↔
      ∀ x ∈ T, ∀ z ∈ T, overlap O x z → I x = I z := by
  rw [decode_iff]
  constructor
  · rintro h x hx z hz ⟨y, hxy, hzy⟩
    exact h (I x) (I z) ⟨y, ⟨⟨x, hx⟩, rfl, hxy⟩, ⟨⟨z, hz⟩, rfl, hzy⟩⟩
  · rintro h a b ⟨y, ⟨x, rfl, hx⟩, z, rfl, hz⟩
    exact h x x.property z z.property ⟨y, hx, hz⟩

/- Paper: Proposition 440 "Refinement of the observation and the error threshold" (Section 4.7);
   Remark 441 "Comparison of complete live boundaries" (Section 4.7). -/
theorem refine (U : A → Set Y) {Z : Type*} (W : A → Set Z)
    (h : ∀ a b, overlap W a b → overlap U a b) (f : A → H)
    (hf : Reads U f) : Reads W f :=
  (decode_iff _ _).2 fun a b e => (decode_iff _ _).1 hf a b (h a b e)

def band (η x : ℝ) : Set ℝ := Set.Icc (x - η) (x + η)

/- Paper: Proposition 440 "Refinement of the observation and the error threshold" (Section 4.7);
   Proposition 442 "Two messages with one component" (Section 4.7). -/
theorem radius_iff (η x z : ℝ) :
    overlap (band η) x z ↔ |x - z| ≤ 2 * η := by
  rw [abs_le]
  constructor
  · rintro ⟨y, ⟨h₁,h₂⟩, h₃,h₄⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(x + z) / 2, ⟨?_,?_⟩, ?_,?_⟩ <;> linarith

/- Paper: Proposition 442 "Two messages with one component" (Section 4.7). -/
theorem low {η : ℝ} (h : η < 1 / 8) :
    ¬overlap (band η) (1/4) (1/2) ∧ ¬overlap (band η) (1/2) (3/4) ∧
    ¬overlap (band η) (1/4) (3/4) := by
  simp only [radius_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_div] <;> linarith

/- Paper: Proposition 442 "Two messages with one component" (Section 4.7). -/
theorem middle {η : ℝ} (h : 1 / 8 ≤ η) (k : η < 1 / 4) :
    overlap (band η) (1/4) (1/2) ∧ overlap (band η) (1/2) (3/4) ∧
    ¬overlap (band η) (1/4) (3/4) := by
  simp only [radius_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_div] <;> linarith

/- Paper: Proposition 442 "Two messages with one component" (Section 4.7). -/
theorem high {η : ℝ} (h : 1 / 4 ≤ η) :
    overlap (band η) (1/4) (1/2) ∧ overlap (band η) (1/2) (3/4) ∧
    overlap (band η) (1/4) (3/4) := by
  simp only [radius_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_div] <;> linarith

/- Paper: Proposition 442 "Two messages with one component" (Section 4.7). -/
theorem threshold_decode {η : ℝ} (h : η < 1 / 4) (y : ℝ) :
    (y ∈ band η (1/4) → y < 1/2) ∧ (y ∈ band η (3/4) → 1/2 < y) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> linarith

end

end LTIntRelease.LTInt.P03.Suffix

