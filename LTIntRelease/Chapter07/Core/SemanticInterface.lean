/- Semantic invariants and carriers.
In the paper: Sections 7.1, 7.2, 7.3, 8.3, 8.5.
Related paper statements: Definition 673, Proposition 680, Corollary 697, Definition 698,
  Remark 699, Proposition 711, Definition 749, Theorem 752, Theorem 760. -/
import LTIntRelease.Chapter07.Core.Localization
import LTIntRelease.Chapter04.Core.OperationalFactor
import LTIntRelease.Chapter02.Revised.Masses

namespace LTIntRelease.LTInt.P06
noncomputable section

-- The multiplicative identity must come from the actual causal law,
-- with the same event and the same normalization on both sides.
/- Paper: Proposition 680 "Refinement by the continuation law" (Section 7.1);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
theorem conditional_update_exact {A W Z : Type*}
    (step : Z → A → Z) (mass : Z → A → ℝ)
    (joint : Z → A → W → ℝ) (tail : Z → W → ℝ)
    (h : ∀ z a w,joint z a w = mass z a * tail (step z a) w)
    (z : Z) (a : A) (w : W) (hp : 0 < mass z a) :
    tail (step z a) w = joint z a w / mass z a := by
  rw [h z a w]
  field_simp

/- Paper: Proposition 680 "Refinement by the continuation law" (Section 7.1);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
theorem conditional_update_factors {A W Z : Type*}
    (step : Z → A → Z) (mass : Z → A → ℝ)
    (joint : Z → A → W → ℝ) (tail : Z → W → ℝ)
    (h : ∀ z a w,joint z a w = mass z a * tail (step z a) w)
    (z z' : Z) (a : A) (hp : 0 < mass z a)
    (hm : mass z a = mass z' a)
    (hj : ∀ w,joint z a w = joint z' a w) :
    tail (step z a) = tail (step z' a) := by
  funext w
  have hp' : 0 < mass z' a := hm ▸ hp
  rw [conditional_update_exact step mass joint tail h z a w hp,
    conditional_update_exact step mass joint tail h z' a w hp',hm,hj w]

-- No semantics is assigned to non-natural response fibers.
-- All functions constant on the P-fibers extend to Y-fiber functions
-- on the larger, intervention-augmented domain.
theorem reaction_restriction_exact {O R S : Type*}
    (D : Set O) (Y : O → R) (P : D → S)
    (hk : ∀ x y : D,Y x.val = Y y.val ↔ P x = P y)
    (u : D → ℝ) :
    (∀ x y : D,P x = P y → u x = u y) ↔
    ∃ f : O → ℝ,
      (∀ x y,Y x = Y y → f x = f y) ∧ ∀ x : D,f x.val = u x := by
  classical
  constructor
  · intro hu
    let w : R → ℝ := fun r =>
      if h : ∃ x : D,Y x.val = r then u (Classical.choose h) else 0
    refine ⟨w ∘ Y,fun x y h => congrArg w h,?_⟩
    intro x
    change w (Y x.val) = u x
    have he : ∃ y : D,Y y.val = Y x.val := ⟨x,rfl⟩
    unfold w
    rw [dif_pos he]
    exact hu _ x ((hk _ x).mp (Classical.choose_spec he))
  · rintro ⟨f,hf,he⟩ x y hp
    rw [← he x,← he y]
    exact hf _ _ ((hk x y).mpr hp)

-- Recorded value must be read in an actual intervention
-- at one fixed marked interface. Target is an independently given
-- table, not a decoder fitted from the responses.
/- Paper: Corollary 697 "Uniqueness of a traced record" (Section 7.2);
   Definition 749 "Representations of a semantic unit at sites" (Section 8.3). -/
theorem record_identifies_iff {X P J C Y : Type*}
    (p : X → P) (record : X → J)
    (F : C → J → Option Y) (target : X → C → Y)
    (admissible : X → C → Prop)
    (hpure : ∀ x y,p x = p y → record x = record y)
    (hsep : ∀ x y,p x ≠ p y →
      ∃ c,admissible x c ∧ admissible y c ∧ target x c ≠ target y c)
    (hactual : ∀ x c,admissible x c →
      F c (record x) = some (target x c)) :
    ∀ x y,p x = p y ↔ record x = record y := by
  intro x y
  refine ⟨hpure x y,?_⟩
  intro hj
  by_contra hp
  obtain ⟨c,hx,hy,hne⟩ := hsep x y hp
  have he := (hactual x c hx).symm.trans
    ((congrArg (F c) hj).trans (hactual y c hy))
  exact hne (Option.some.inj he)

-- Output-record experiment, with explicit distinction between
-- physical refusal (outer none) and undefined language operation
-- (some none). Target class is fixed before any actual evaluation.
/- Paper: Definition 673 "External signature" (Section 7.1);
   Definition 698 "Trial of a record" (Section 7.2);
   Theorem 752 "Internal homomorphism on sites" (Section 8.3). -/
def RecordTest {X Y S J : Type*}
    (F : X → Option (Option Y)) (out : Y → J)
    (record : S → J) (target : X → Option S) (D : Set X) : Prop :=
  ∀ x ∈ D,(F x).map (fun r => r.map out) = some ((target x).map record)

/- Paper: Definition 698 "Trial of a record" (Section 7.2);
   Theorem 752 "Internal homomorphism on sites" (Section 8.3). -/
theorem record_test_defined {X Y S J : Type*}
    (F : X → Option (Option Y)) (out : Y → J)
    (record : S → J) (target : X → Option S) (D : Set X)
    (h : RecordTest F out record target D)
    {x : X} (hx : x ∈ D) {s : S} (hs : target x = some s) :
    ∃ y,F x = some (some y) ∧ out y = record s := by
  have he := h x hx
  rw [hs] at he
  cases hf : F x with
  | none => simp [hf] at he
  | some r =>
      cases hr : r with
      | none => simp [hf,hr] at he
      | some y =>
          refine ⟨y,by simp [hf,hr],?_⟩
          simpa [hf,hr] using he

/- Paper: Definition 698 "Trial of a record" (Section 7.2);
   Theorem 752 "Internal homomorphism on sites" (Section 8.3). -/
theorem record_test_undefined {X Y S J : Type*}
    (F : X → Option (Option Y)) (out : Y → J)
    (record : S → J) (target : X → Option S) (D : Set X)
    (h : RecordTest F out record target D)
    {x : X} (hx : x ∈ D) (hs : target x = none) :
    F x = some none := by
  have he := h x hx
  rw [hs] at he
  cases hf : F x with
  | none => simp [hf] at he
  | some r =>
      cases hr : r with
      | none => simp
      | some y => simp [hf,hr] at he

-- Actual output record used as the observed value.
-- Outer none retains its physical-refusal meaning.
/- Paper: Definition 698 "Trial of a record" (Section 7.2);
   Proposition 711 "Finite certificate of a mandatory profile" (Section 7.3). -/
theorem record_n4_exact {I B Y S J : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*}
    (F : B → (∀ i,V i) → Option (Option Y))
    (out : Y → J)
    (rows : Set (Row I V B (Option J))) (Δ C : Set (Finset I))
    (g : Finset I) :
    Witness (fun b z => (F b z).map (fun r => r.map out)) rows Δ C g ↔
      Proper g ∧ g ∈ C ∧ Covers Δ g ∧
      AvoidsForbidden (fun b z => (F b z).map (fun r => r.map out)) rows g :=
  n4_witness_exact _ _ _ _ _

-- Transfer between two marked boundaries, with distinct code spaces.
-- The actual second continuation is evaluated only on certified output
-- values and separately checked admissibility; no arbitrary bijection.
/- Paper: Definition 698 "Trial of a record" (Section 7.2);
   Theorem 752 "Internal homomorphism on sites" (Section 8.3). -/
theorem record_transfer_chain {S A B C : Type*}
    (ja : S → A) (jb : S → B) (jc : S → C)
    (F : A → Option B) (G : B → Option C)
    (D : Set S) (admissible : B → Prop)
    (hF : ∀ s ∈ D,F (ja s) = some (jb s))
    (hA : ∀ s ∈ D,admissible (jb s))
    (hG : ∀ s ∈ D,admissible (jb s) → G (jb s) = some (jc s)) :
    ∀ s ∈ D,(F (ja s)).bind G = some (jc s) := by
  intro s hs
  rw [hF s hs]
  exact hG s hs (hA s hs)

-- Counterexample: correct sign does not imply exact code.
/- Paper: Definition 698 "Trial of a record" (Section 7.2);
   Remark 699 (Section 7.2). -/
theorem record_reaction_counterexample :
    let h : ℝ := -1
    let uv : ℝ := 1
    let o := h+(uv-h)/4
    o < 0 ∧ o ≠ h := by norm_num

end
end LTIntRelease.LTInt.P06
