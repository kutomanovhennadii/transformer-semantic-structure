/- Operational factorization and semantic capacity.
Related numbered paper statements: 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 274. -/
import LTIntRelease.Chapter04.Core.OperationalFactor

namespace LTIntRelease.LTInt.P03.Suffix

noncomputable section

variable {X A Y H : Type*}

/- Paper statement 244 (partial). -/
def support (I : X → A) (O : X → Set Y) (a : A) : Set Y :=
  {y | ∃ x, I x = a ∧ y ∈ O x}

/- Paper statement 245 (full). -/
def overlap (U : A → Set Y) (a b : A) : Prop :=
  ∃ y, y ∈ U a ∧ y ∈ U b

/- Paper statement 245 (full). -/
def component (U : A → Set Y) : A → Quotient (Relation.EqvGen.setoid (overlap U)) :=
  Quotient.mk _

-- The observer is only required to act on responses that occur.

/- Paper statement 244 (partial). -/
def Reads (U : A → Set Y) (f : A → H) : Prop :=
  ∃ d : {y : Y // ∃ a, y ∈ U a} → H, ∀ a y (hy : y ∈ U a),
    d ⟨y, a, hy⟩ = f a

/- Paper statement 244 (partial). -/
theorem support_iff (I : X → A) (O : X → Set Y) (f : A → H) (d : Y → H) :
    (∀ x y, y ∈ O x → d y = f (I x)) ↔
      ∀ a y, y ∈ support I O a → d y = f a := by
  constructor
  · rintro h a y ⟨x, rfl, hy⟩
    exact h x y hy
  · exact fun h x y hy => h (I x) y ⟨x, rfl, hy⟩

/- Paper statements 245 (full), 250 (partial), 274 (full). -/
theorem decode_iff (U : A → Set Y) (f : A → H) :
    Reads U f ↔ ∀ a b, overlap U a b → f a = f b := by
  constructor
  · rintro ⟨d, hd⟩ a b ⟨y, ha, hb⟩
    exact (hd a y ha).symm.trans (hd b y hb)
  · intro h
    refine ⟨fun y => f (Classical.choose y.property), ?_⟩
    intro a y hy
    exact h _ a ⟨y, Classical.choose_spec (show ∃ b, y ∈ U b from ⟨a, hy⟩), hy⟩

/- Paper statement 245 (full). -/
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

/- Paper statement 245 (full). -/
theorem component_decoder (U : A → Set Y) : Reads U (component U) :=
  (component_iff _ _).2 fun _ _ h => h

/- Paper statements 245 (full), 251 (partial), 253 (partial), 274 (full). -/
theorem component_universal (U : A → Set Y) (f : A → H) :
    Reads U f ↔ ∃! g : Quotient (Relation.EqvGen.setoid (overlap U)) → H,
      ∀ a, g (component U a) = f a := by
  apply (component_iff U f).trans
  apply velocity_factors_iff
  intro q
  refine Quotient.inductionOn q ?_
  exact fun a => ⟨a, rfl⟩

/- Paper statement 245 (full). -/
def posterior (U : A → Set Y) (y : Y) : Set A := {a | y ∈ U a}

/- Paper statement 245 (full). -/
theorem posterior_overlap (U : A → Set Y) (a b : A) :
    overlap (fun i => {s : Set A | s ∈ Set.range (posterior U) ∧ i ∈ s}) a b ↔
      overlap U a b := by
  constructor
  · rintro ⟨s, ⟨⟨y, rfl⟩, ha⟩, _, hb⟩
    exact ⟨y, ha, hb⟩
  · rintro ⟨y, ha, hb⟩
    exact ⟨posterior U y, ⟨⟨y, rfl⟩, ha⟩, ⟨y, rfl⟩, hb⟩

/- Paper statement 246 (partial). -/
theorem readable_scalar (U : A → Set Y) (f : A → ℝ) :
    Reads U f ↔ f ∈ fiberSpace (component U) :=
  component_iff U f

/- Paper statement 246 (partial). -/
theorem readable_card [Finite A] (U : A → Set Y) :
    Module.finrank ℝ (fiberSpace (component U)) = Nat.card (Set.range (component U)) :=
  fiberSpace_finrank _

/- Paper statement 246 (partial). -/
theorem candidate_kernel (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) :
    V ⊓ fiberSpace (component U) = V ⊓ LinearMap.ker (contrast (component U)) :=
  operationalCandidate_kernel _ _

/- Paper statement 246 (partial). -/
def difference (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) :
    V →ₗ[ℝ] ({p : A × A // overlap U p.1 p.2} → ℝ) where
  toFun f p := f.val p.val.1 - f.val p.val.2
  map_add' f g := by funext p; simp; ring
  map_smul' c f := by funext p; simp; ring

/- Paper statement 246 (partial). -/
theorem difference_kernel (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) (f : V) :
    f ∈ LinearMap.ker (difference U V) ↔ Reads U f.val := by
  rw [LinearMap.mem_ker, decode_iff]
  constructor
  · intro h a b e
    exact sub_eq_zero.mp (congrFun h ⟨(a,b), e⟩)
  · intro h
    funext p
    exact sub_eq_zero.mpr (h _ _ p.property)

/- Paper statement 246 (partial). -/
theorem dimension [Finite A] (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) :
    Module.finrank ℝ (LinearMap.ker (difference U V)) =
      Module.finrank ℝ V - Module.finrank ℝ (LinearMap.range (difference U V)) := by
  have h := (difference U V).finrank_range_add_finrank_ker
  omega

/- Paper statements 246 (partial), 274 (full). -/
theorem required_bound [Finite A] (U : A → Set Y) (p : A → H)
    (h : Reads U p) (hp : Function.Surjective p) :
    Nat.card H ≤ Nat.card (Set.range (component U)) := by
  obtain ⟨g, hg, _⟩ := (component_universal U p).1 h
  apply Nat.card_le_card_of_surjective (fun z : Set.range (component U) => g z.val)
  intro v
  obtain ⟨a, rfl⟩ := hp v
  exact ⟨⟨component U a, a, rfl⟩, hg a⟩

/- Paper statement 247 (full). -/
def Separate (U : A → Set Y) (S : Finset A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, overlap U a b → a = b

/- Paper statements 247 (full), 248 (partial). -/
theorem code_iff (U : A → Set Y) (S : Finset A) :
    Reads (fun a : ↥S => U a) (fun a => a.val) ↔ Separate U S := by
  rw [decode_iff]
  constructor
  · exact fun h a ha b hb => h ⟨a, ha⟩ ⟨b, hb⟩
  · exact fun h a b => h a a.property b b.property

/- Paper statement 248 (partial). -/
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

/- Paper statement 249 (partial). -/
theorem table_iff (I : X → A) (O : X → Set Y) (T : Set X) :
    Reads (support (fun x : T => I x) (fun x => O x)) id ↔
      ∀ x ∈ T, ∀ z ∈ T, overlap O x z → I x = I z := by
  rw [decode_iff]
  constructor
  · rintro h x hx z hz ⟨y, hxy, hzy⟩
    exact h (I x) (I z) ⟨y, ⟨⟨x, hx⟩, rfl, hxy⟩, ⟨⟨z, hz⟩, rfl, hzy⟩⟩
  · rintro h a b ⟨y, ⟨x, rfl, hx⟩, z, rfl, hz⟩
    exact h x x.property z z.property ⟨y, hx, hz⟩

/- Paper statements 250 (partial), 251 (partial). -/
theorem refine (U : A → Set Y) {Z : Type*} (W : A → Set Z)
    (h : ∀ a b, overlap W a b → overlap U a b) (f : A → H)
    (hf : Reads U f) : Reads W f :=
  (decode_iff _ _).2 fun a b e => (decode_iff _ _).1 hf a b (h a b e)

def band (η x : ℝ) : Set ℝ := Set.Icc (x - η) (x + η)

/- Paper statements 250 (partial), 252 (partial). -/
theorem radius_iff (η x z : ℝ) :
    overlap (band η) x z ↔ |x - z| ≤ 2 * η := by
  rw [abs_le]
  constructor
  · rintro ⟨y, ⟨h₁,h₂⟩, h₃,h₄⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(x + z) / 2, ⟨?_,?_⟩, ?_,?_⟩ <;> linarith

/- Paper statement 252 (partial). -/
theorem low {η : ℝ} (h : η < 1 / 8) :
    ¬overlap (band η) (1/4) (1/2) ∧ ¬overlap (band η) (1/2) (3/4) ∧
    ¬overlap (band η) (1/4) (3/4) := by
  simp only [radius_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_div] <;> linarith

/- Paper statement 252 (partial). -/
theorem middle {η : ℝ} (h : 1 / 8 ≤ η) (k : η < 1 / 4) :
    overlap (band η) (1/4) (1/2) ∧ overlap (band η) (1/2) (3/4) ∧
    ¬overlap (band η) (1/4) (3/4) := by
  simp only [radius_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_div] <;> linarith

/- Paper statement 252 (partial). -/
theorem high {η : ℝ} (h : 1 / 4 ≤ η) :
    overlap (band η) (1/4) (1/2) ∧ overlap (band η) (1/2) (3/4) ∧
    overlap (band η) (1/4) (3/4) := by
  simp only [radius_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_div] <;> linarith

/- Paper statement 252 (partial). -/
theorem threshold_decode {η : ℝ} (h : η < 1 / 4) (y : ℝ) :
    (y ∈ band η (1/4) → y < 1/2) ∧ (y ∈ band η (3/4) → 1/2 < y) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> linarith

end

end LTIntRelease.LTInt.P03.Suffix

