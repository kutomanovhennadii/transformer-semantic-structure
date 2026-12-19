/- Operational factorization and semantic capacity.
Related numbered paper statements: 212, 213, 435, 445. -/
import LTIntRelease.Chapter04.Core.Operational
import Mathlib

namespace LTIntRelease.LTInt.P03

-- A relation describes normal results of actual permitted joint executions.
-- Absence of a normal result is NOT a certificate of semantic undefinedness.
-- The separate outcome/provenance contract is retained in the article.
/- Paper statement 212 (partial). -/
def ensembleComp {X Y Z : Type*}
    (R : X → Y → Prop) (S : Y → Z → Prop) : X → Z → Prop :=
  fun x z => ∃ y, R x y ∧ S y z

/- Paper statement 212 (partial). -/
def ensembleId (X : Type*) : X → X → Prop := fun x y => x = y

theorem ensembleComp_assoc {X Y Z W : Type*}
    (R : X → Y → Prop) (S : Y → Z → Prop) (T : Z → W → Prop) :
    ensembleComp (ensembleComp R S) T =
      ensembleComp R (ensembleComp S T) := by
  funext x w
  apply propext
  constructor
  · rintro ⟨z, ⟨y, hR, hS⟩, hT⟩
    exact ⟨y, hR, ⟨z, hS, hT⟩⟩
  · rintro ⟨y, hR, ⟨z, hS, hT⟩⟩
    exact ⟨z, ⟨y, hR, hS⟩, hT⟩

theorem ensembleComp_id_left {X Y : Type*} (R : X → Y → Prop) :
    ensembleComp (ensembleId X) R = R := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z, hz, hR⟩
    change x = z at hz
    exact hz.symm ▸ hR
  · intro h
    exact ⟨x, rfl, h⟩

theorem ensembleComp_id_right {X Y : Type*} (R : X → Y → Prop) :
    ensembleComp R (ensembleId Y) = R := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z, hR, hz⟩
    change z = y at hz
    exact hz ▸ hR
  · intro h
    exact ⟨y, h, rfl⟩

/- Paper statement 212 (partial). -/
def ensembleOutputClass {X Y B : Type*}
    (p : Y → B) (R : X → Y → Prop) (x : X) (b : B) : Prop :=
  ∃ y, R x y ∧ p y = b

def ensembleStable {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) : Prop :=
  ∀ x x', q x = q x' → ∀ b,
    ensembleOutputClass p R x b ↔ ensembleOutputClass p R x' b

def ensembleSingle {X Y B : Type*}
    (p : Y → B) (R : X → Y → Prop) : Prop :=
  ∀ x b b', ensembleOutputClass p R x b →
    ensembleOutputClass p R x b' → b = b'

def ensembleProjected {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) : A → B → Prop :=
  fun a b => ∃ x, q x = a ∧ ensembleOutputClass p R x b

-- Every representative, not just one fortunate representative, lifts a step.
theorem ensembleProjected_at {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop)
    (hs : ensembleStable q p R) (x : X) (b : B) :
    ensembleProjected q p R (q x) b ↔ ensembleOutputClass p R x b := by
  constructor
  · rintro ⟨x', hq, h⟩
    exact (hs x' x hq b).mp h
  · intro h
    exact ⟨x, rfl, h⟩

theorem ensembleProjected_single {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop)
    (hs : ensembleStable q p R) (hu : ensembleSingle p R) :
    ∀ a b b', ensembleProjected q p R a b →
      ensembleProjected q p R a b' → b = b' := by
  rintro a b b' ⟨x, hx, hb⟩ ⟨x', hx', hb'⟩
  exact hu x b b' hb ((hs x' x (hx'.trans hx.symm) b').mp hb')

noncomputable def ensembleOption {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) : A → Option B := by
  classical
  exact fun a => if h : ∃ b, ensembleProjected q p R a b
    then some (Classical.choose h) else none

/- Paper statement 213 (partial). -/
theorem ensembleOption_spec {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop)
    (hs : ensembleStable q p R) (hu : ensembleSingle p R)
    (x : X) (b : B) :
    ensembleOption q p R (q x) = some b ↔
      ensembleOutputClass p R x b := by
  classical
  unfold ensembleOption
  split
  next h =>
    have hc : ensembleOutputClass p R x (Classical.choose h) :=
      (ensembleProjected_at q p R hs x _).mp (Classical.choose_spec h)
    constructor
    · intro heq
      exact Option.some.inj heq ▸ hc
    · intro hb
      exact congrArg some (hu x _ _ hc hb)
  next h =>
    constructor
    · intro heq
      cases heq
    · intro hb
      exact False.elim (h ⟨b, (ensembleProjected_at q p R hs x b).mpr hb⟩)

theorem ensembleOption_eq {B : Type*} {u v : Option B}
    (h : ∀ b, u = some b ↔ v = some b) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some b =>
      have e := (h b).mpr rfl
      cases e
  | some b =>
    exact ((h b).mp rfl).symm

-- ALG-09a/B2: exact equivalence, including availability from each representative.
-- Surjectivity restricts the abstract source to the declared attained classes.
/- Paper statements 213 (partial), 435 (partial), 445 (partial). -/
theorem ensembleDescent_iff {X Y A B : Type*}
    (q : X → A) (p : Y → B) (R : X → Y → Prop)
    (hq : Function.Surjective q) :
    (ensembleStable q p R ∧ ensembleSingle p R) ↔
      ∃! f : A → Option B, ∀ x b,
        f (q x) = some b ↔ ensembleOutputClass p R x b := by
  constructor
  · rintro ⟨hs, hu⟩
    refine ⟨ensembleOption q p R, ensembleOption_spec q p R hs hu, ?_⟩
    intro g hg
    funext a
    obtain ⟨x, hx⟩ := hq a
    rw [← hx]
    apply ensembleOption_eq
    intro b
    exact (hg x b).trans (ensembleOption_spec q p R hs hu x b).symm
  · rintro ⟨f, hf, _⟩
    constructor
    · intro x x' hx b
      exact (hf x b).symm.trans
        ((show f (q x) = some b ↔ f (q x') = some b from by rw [hx]).trans
          (hf x' b))
    · intro x b b' hb hb'
      exact Option.some.inj (((hf x b).mpr hb).symm.trans ((hf x b').mpr hb'))

-- B2 does not license composition of independently chosen physical witnesses.
-- Stability of the second relation provides a witness at the actual first result.
/- Paper statement 213 (partial). -/
theorem ensembleComp_outputs {X Y Z A B C : Type*}
    (q : X → A) (p : Y → B) (s : Z → C)
    (R : X → Y → Prop) (S : Y → Z → Prop)
    (hS : ensembleStable p s S) (x : X) (c : C) :
    ensembleOutputClass s (ensembleComp R S) x c ↔
      ∃ b, ensembleOutputClass p R x b ∧
        ensembleProjected p s S b c := by
  constructor
  · rintro ⟨z, ⟨y, hR, hSz⟩, hz⟩
    exact ⟨p y, ⟨y, hR, rfl⟩, ⟨y, rfl, ⟨z, hSz, hz⟩⟩⟩
  · rintro ⟨b, ⟨y, hR, hy⟩, h⟩
    have h' : ensembleProjected p s S (p y) c := by
      rw [hy]
      exact h
    obtain ⟨z, hSz, hz⟩ := (ensembleProjected_at p s S hS y c).mp h'
    exact ⟨z, ⟨y, hR, hSz⟩, hz⟩

/- Paper statement 213 (partial). -/
theorem ensembleComp_stable {X Y Z A B C : Type*}
    (q : X → A) (p : Y → B) (s : Z → C)
    (R : X → Y → Prop) (S : Y → Z → Prop)
    (hR : ensembleStable q p R) (hS : ensembleStable p s S) :
    ensembleStable q s (ensembleComp R S) := by
  intro x x' hx c
  rw [ensembleComp_outputs q p s R S hS x c,
      ensembleComp_outputs q p s R S hS x' c]
  constructor
  · rintro ⟨b, hb, hc⟩
    exact ⟨b, (hR x x' hx b).mp hb, hc⟩
  · rintro ⟨b, hb, hc⟩
    exact ⟨b, (hR x x' hx b).mpr hb, hc⟩

/- Paper statement 213 (partial). -/
theorem ensembleComp_single {X Y Z A B C : Type*}
    (q : X → A) (p : Y → B) (s : Z → C)
    (R : X → Y → Prop) (S : Y → Z → Prop)
    (hS : ensembleStable p s S)
    (uR : ensembleSingle p R) (uS : ensembleSingle s S) :
    ensembleSingle s (ensembleComp R S) := by
  intro x c c' hc hc'
  obtain ⟨b, hb, h⟩ := (ensembleComp_outputs q p s R S hS x c).mp hc
  obtain ⟨b', hb', h'⟩ := (ensembleComp_outputs q p s R S hS x c').mp hc'
  have e : b = b' := uR x b b' hb hb'
  rw [← e] at h'
  exact ensembleProjected_single p s S hS uS b c c' h h'

/- Paper statements 213 (partial), 435 (partial). -/
theorem ensembleProjected_comp {X Y Z A B C : Type*}
    (q : X → A) (p : Y → B) (s : Z → C)
    (R : X → Y → Prop) (S : Y → Z → Prop)
    (hS : ensembleStable p s S) :
    ensembleProjected q s (ensembleComp R S) =
      ensembleComp (ensembleProjected q p R) (ensembleProjected p s S) := by
  funext a c
  apply propext
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨b, hb, hs⟩ := (ensembleComp_outputs q p s R S hS x c).mp hc
    exact ⟨b, ⟨x, hx, hb⟩, hs⟩
  · rintro ⟨b, ⟨x, hx, hb⟩, hs⟩
    exact ⟨x, hx, (ensembleComp_outputs q p s R S hS x c).mpr ⟨b, hb, hs⟩⟩

-- Regression: different physical results can implement one class of results.
theorem ensemble_regression_alternative :
    ensembleStable (fun _ : Bool => ()) (fun _ : Bool => ())
      (fun x y : Bool => y = x) ∧
    ensembleSingle (fun _ : Bool => ()) (fun x y : Bool => y = x) := by
  constructor
  · intro x x' _ b
    cases b
    constructor
    · intro _
      exact ⟨x', rfl, rfl⟩
    · intro _
      exact ⟨x, rfl, rfl⟩
  · intro x b b' _ _
    cases b
    cases b'
    rfl

-- Regression: one successful representative cannot certify all representatives.
theorem ensemble_regression_missing_rep :
    ¬ ensembleStable (fun _ : Bool => ()) (fun y : Bool => y)
      (fun x y : Bool => x = true ∧ y = true) := by
  intro hs
  have h := (hs true false rfl true).mp ⟨true, ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨y, hy, _⟩ := h
  exact Bool.noConfusion hy.1

-- Regression: two different output classes violate single-class descent.
theorem ensemble_regression_two_classes :
    ¬ ensembleSingle (fun y : Bool => y) (fun _ : Unit => fun _ : Bool => True) := by
  intro h
  have e := h () false true ⟨false, trivial, rfl⟩ ⟨true, trivial, rfl⟩
  exact Bool.noConfusion e

-- Regression: the abstract projections compose although the physical witnesses
-- do not. This is a failure of lifting, not an example language.
theorem ensemble_regression_incompatible :
    ensembleComp
      (ensembleProjected (fun x : Unit => x) (fun _ : Bool => ())
        (fun _ : Unit => fun y : Bool => y = false))
      (ensembleProjected (fun _ : Bool => ()) (fun z : Unit => z)
        (fun y : Bool => fun _ : Unit => y = true)) () () ∧
    ¬ ensembleComp (fun _ : Unit => fun y : Bool => y = false)
      (fun y : Bool => fun _ : Unit => y = true) () () := by
  constructor
  · exact ⟨(), ⟨(), rfl, ⟨false, rfl, rfl⟩⟩,
      ⟨true, rfl, ⟨(), rfl, rfl⟩⟩⟩
  · rintro ⟨y, hy, hy'⟩
    exact Bool.noConfusion (hy.symm.trans hy')

end LTIntRelease.LTInt.P03
