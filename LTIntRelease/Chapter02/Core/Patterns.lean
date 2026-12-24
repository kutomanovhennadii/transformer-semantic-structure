/- Language and semantic patterns.
In the paper: Sections 2.1, 2.2, 2.3, 2.4, 2.8.
Related paper statements: Definition 99, Definition 101, Definition 105, Lemma 107, Remark 108,
  Definition 109, Lemma 112, Definition 120, Theorem 122, Definition 154. -/
import Mathlib

namespace LTIntRelease.LTInt.P01
open Set
universe u v w z

/- Paper: Definition 99 "Regular configuration" (Section 2.1);
   Definition 154 "Semantic operation and correctness of inference" (Section 2.8). -/
structure Signature (Q : Type u) (C : Q → Type v) where
  Op : Q → Type w
  arity : {q : Q} → Op q → Nat
  arg : {q : Q} → (f : Op q) → Fin (arity f) → Q
  run : {q : Q} → (f : Op q) → (∀ i, C (arg f i)) → Option (C q)

/- Paper: Definition 109 "Partial composition of patterns" (Section 2.3). -/
def jointImage {I : Type u} {A : I → Type v} {B : Type w}
    (f : (∀ i, A i) → Option B) (R : Set (∀ i, A i))
    (S : ∀ i, Set (A i)) : Set B :=
  {b | ∃ x, x ∈ R ∧ (∀ i, x i ∈ S i) ∧ f x = some b}

theorem invariant_joint_image {G : Type u} [Group G]
    {I : Type v} {A : I → Type w} {B : Type z}
    [∀ i, MulAction G (A i)] [MulAction G B]
    (f : (∀ i, A i) → Option B) (R : Set (∀ i, A i))
    (S : ∀ i, Set (A i))
    (hR : ∀ g : G, ∀ x ∈ R, (fun i => g • x i) ∈ R)
    (hS : ∀ (g : G) i x, x ∈ S i → g • x ∈ S i)
    (hf : ∀ (g : G) x b, f x = some b →
      f (fun i => g • x i) = some (g • b)) :
    ∀ (g : G) b, b ∈ jointImage f R S ↔
      g • b ∈ jointImage f R S := by
  intro g b
  have forward : ∀ (h : G) y, y ∈ jointImage f R S →
      h • y ∈ jointImage f R S := by
    rintro h y ⟨x, hx, hxs, hfx⟩
    exact ⟨fun i => h • x i, hR h x hx, fun i => hS h i _ (hxs i), hf h x y hfx⟩
  constructor
  · exact forward g b
  · intro h
    have h' := forward g⁻¹ (g • b) h
    simpa [smul_smul] using h'

/- Paper: Definition 109 "Partial composition of patterns" (Section 2.3). -/
theorem joint_image_nonempty {I : Type u} {A : I → Type v} {B : Type w}
    {f : (∀ i, A i) → Option B} {R : Set (∀ i, A i)}
    {S : ∀ i, Set (A i)} :
    (jointImage f R S).Nonempty ↔
      ∃ x, x ∈ R ∧ (∀ i, x i ∈ S i) ∧ ∃ b, f x = some b := by
  constructor
  · rintro ⟨b, x, hR, hS, hf⟩
    exact ⟨x, hR, hS, b, hf⟩
  · rintro ⟨x, hR, hS, b, hf⟩
    exact ⟨b, x, hR, hS, hf⟩

/- Paper: Definition 101 "Pattern" (Section 2.2);
   Definition 105 "Parameterized scheme" (Section 2.2);
   Remark 108 "Schemes over composite objects" (Section 2.2). -/
structure Scheme (X : Type u) (A : Type v) where
  expr : X → Option A
  admissible : Set X

/- Paper: Definition 101 "Pattern" (Section 2.2);
   Definition 105 "Parameterized scheme" (Section 2.2);
   Lemma 107 "Joint substitution into a scheme" (Section 2.2). -/
def Scheme.graph {X : Type u} {A : Type v} (P : Scheme X A) :
    Set (X × A) := {p | p.1 ∈ P.admissible ∧ P.expr p.1 = some p.2}

/- Paper: Definition 101 "Pattern" (Section 2.2);
   Definition 105 "Parameterized scheme" (Section 2.2). -/
def Scheme.instances {X : Type u} {A : Type v} (P : Scheme X A) :
    Set A := {a | ∃ x, (x,a) ∈ P.graph}

/- Paper: Definition 105 "Parameterized scheme" (Section 2.2);
   Lemma 107 "Joint substitution into a scheme" (Section 2.2);
   Remark 108 "Schemes over composite objects" (Section 2.2). -/
noncomputable def Scheme.app {X : Type u} {A : Type v} (P : Scheme X A) (x : X) :
    Option A := by
  classical
  exact if x ∈ P.admissible then P.expr x else none

/- Paper: Definition 105 "Parameterized scheme" (Section 2.2);
   Lemma 107 "Joint substitution into a scheme" (Section 2.2). -/
theorem scheme_application {X : Type u} {A : Type v} (P : Scheme X A) (x : X) (a : A) :
    P.app x = some a ↔ (x,a) ∈ P.graph := by
  classical
  by_cases h : x ∈ P.admissible <;> simp [Scheme.app, Scheme.graph, h]

/- Paper: Definition 109 "Partial composition of patterns" (Section 2.3). -/
def jointSubstitutions {X : Type u} {I : Type v} {A : I → Type w}
    (P : ∀ i, Scheme X (A i)) (H : Set X) : Set (∀ i, A i) :=
  {a | ∃ x ∈ H, ∀ i, (x,a i) ∈ (P i).graph}

/- Paper: Lemma 112 "Joint composition of schemes" (Section 2.3). -/
theorem joint_substitution_image {X : Type u} {I : Type v} {A : I → Type w}
    {B : Type z} (P : ∀ i, Scheme X (A i)) (H : Set X)
    (f : (∀ i, A i) → Option B) :
    {b | ∃ x ∈ H, ∃ a : ∀ i, A i,
      (∀ i, (x,a i) ∈ (P i).graph) ∧ f a = some b} =
    {b | ∃ a ∈ jointSubstitutions P H, f a = some b} := by
  ext b
  constructor
  · rintro ⟨x,hx,a,ha,hf⟩
    exact ⟨a,⟨x,hx,ha⟩,hf⟩
  · rintro ⟨a,⟨x,hx,ha⟩,hf⟩
    exact ⟨x,hx,a,ha,hf⟩

/- Paper: Lemma 112 "Joint composition of schemes" (Section 2.3). -/
theorem independent_substitution_product {I : Type u} {X : I → Type v}
    {A : I → Type w} (P : ∀ i, Scheme (X i) (A i)) (a : ∀ i, A i) :
    (∃ x : ∀ i, X i, ∀ i, (x i,a i) ∈ (P i).graph) ↔
    ∀ i, a i ∈ (P i).instances := by
  constructor
  · rintro ⟨x,h⟩ i
    exact ⟨x i,h i⟩
  · intro h
    classical
    exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

/- Paper: Lemma 107 "Joint substitution into a scheme" (Section 2.2);
   Remark 108 "Schemes over composite objects" (Section 2.2). -/
noncomputable def composeScheme {I : Type u} {X : I → Type v} {Y : Type w}
    {B : Type z} (P : Scheme (∀ i, X i) B) (T : ∀ i, Scheme Y (X i)) :
    Scheme Y B := by
  classical
  exact ⟨fun y => if h : ∃ a : ∀ i, X i, ∀ i, (T i).app y = some (a i)
    then P.app (Classical.choose h) else none, Set.univ⟩

/- Paper: Lemma 107 "Joint substitution into a scheme" (Section 2.2). -/
theorem parameter_scheme_comp {I : Type u} {X : I → Type v} {Y : Type w}
    {B : Type z} (P : Scheme (∀ i, X i) B) (T : ∀ i, Scheme Y (X i))
    (y : Y) (b : B) :
    (y,b) ∈ (composeScheme P T).graph ↔
      ∃ a : ∀ i, X i, (∀ i, (y,a i) ∈ (T i).graph) ∧ (a,b) ∈ P.graph := by
  classical
  change (y ∈ (Set.univ : Set Y) ∧
    (if h : ∃ a : ∀ i, X i, ∀ i, (T i).app y = some (a i)
      then P.app (Classical.choose h) else none) = some b) ↔ _
  simp only [Set.mem_univ, true_and]
  split
  next h =>
    constructor
    · intro hb
      exact ⟨Classical.choose h, fun i =>
        (scheme_application (T i) y _).mp (Classical.choose_spec h i),
        (scheme_application P _ b).mp hb⟩
    · rintro ⟨a,ha,hb⟩
      have eq : Classical.choose h = a := by
        funext i
        exact Option.some.inj ((Classical.choose_spec h i).symm.trans
          ((scheme_application (T i) y (a i)).mpr (ha i)))
      rw [eq]
      exact (scheme_application P a b).mpr hb
  next h =>
    constructor
    · simp
    · rintro ⟨a,ha,_⟩
      exact (h ⟨a,fun i => (scheme_application (T i) y (a i)).mpr (ha i)⟩).elim

variable {Q : Type u} {C : Q → Type v}

/- Paper: Definition 120 "Generated hierarchy" (Section 2.4). -/
def Level (S : Signature.{u,v,w} Q C) (init : ∀ q, Set (C q)) : Nat → ∀ q, Set (C q)
  | 0 => init
  | n+1 => fun q => Level S init n q ∪
      {x | ∃ (f : S.Op q) (a : ∀ i, C (S.arg f i)),
        (∀ i, a i ∈ Level S init n (S.arg f i)) ∧ S.run f a = some x}


/- Paper: Theorem 122 "Closure and structural induction" (Section 2.4). -/
theorem level_step (S : Signature.{u,v,w} Q C) (init : ∀ q, Set (C q))
    (n : Nat) (q : Q) : Level S init n q ⊆ Level S init (n+1) q :=
  fun _ h => Or.inl h

/- Paper: Theorem 122 "Closure and structural induction" (Section 2.4). -/
theorem level_mono (S : Signature.{u,v,w} Q C) (init : ∀ q, Set (C q))
    {n m : Nat} (h : n ≤ m) (q : Q) : Level S init n q ⊆ Level S init m q := by
  induction m with
  | zero => simpa [Nat.eq_zero_of_le_zero h]
  | succ m ih =>
    by_cases hnm : n ≤ m
    · exact fun _ hx => level_step S init m q (ih hnm hx)
    · have heq : n = m+1 := by omega
      subst n
      exact fun _ hx => hx

/- Paper: Definition 120 "Generated hierarchy" (Section 2.4). -/
def Generated (S : Signature.{u,v,w} Q C) (init : ∀ q, Set (C q)) (q : Q) :
    Set (C q) := {x | ∃ n, x ∈ Level S init n q}

/- Paper: Definition 120 "Generated hierarchy" (Section 2.4). -/
def ClosedFamily (S : Signature.{u,v,w} Q C) (A : ∀ q, Set (C q)) : Prop :=
  ∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)) x,
    (∀ i, a i ∈ A (S.arg f i)) → S.run f a = some x → x ∈ A q

/- Paper: Theorem 122 "Closure and structural induction" (Section 2.4). -/
theorem generated_closed (S : Signature.{u,v,w} Q C) (init : ∀ q, Set (C q)) :
    ClosedFamily S (Generated S init) := by
  classical
  intro q f a x ha hx
  let n : Fin (S.arity f) → Nat := fun i => Classical.choose (ha i)
  let m := Finset.univ.sup n
  have hn : ∀ i, a i ∈ Level S init (n i) (S.arg f i) :=
    fun i => Classical.choose_spec (ha i)
  have hm : ∀ i, a i ∈ Level S init m (S.arg f i) := by
    intro i
    apply level_mono S init (q := S.arg f i) _ (hn i)
    exact Finset.le_sup (f := n) (Finset.mem_univ i)
  exact ⟨m+1, Or.inr ⟨f,a,hm,hx⟩⟩

/- Paper: Theorem 122 "Closure and structural induction" (Section 2.4). -/
theorem generated_least (S : Signature.{u,v,w} Q C) (init A : ∀ q, Set (C q))
    (hinit : ∀ q, init q ⊆ A q) (hclosed : ClosedFamily S A) :
    ∀ q, Generated S init q ⊆ A q := by
  have hlev : ∀ n q, Level S init n q ⊆ A q := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      intro q x hx
      rcases hx with h | ⟨f,a,ha,hf⟩
      · exact ih q h
      · exact hclosed q f a x (fun i => ih _ (ha i)) hf
  intro q x hx
  rcases hx with ⟨n,hn⟩
  exact hlev n q hn

/- Paper: Theorem 122 "Closure and structural induction" (Section 2.4). -/
theorem generated_induction (S : Signature.{u,v,w} Q C) (init : ∀ q, Set (C q))
    (P : ∀ q, C q → Prop) (hinit : ∀ q x, x ∈ init q → P q x)
    (hstep : ∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)) x,
      (∀ i, P _ (a i)) → S.run f a = some x → P q x) :
    ∀ q x, x ∈ Generated S init q → P q x := by
  exact fun q x hx => generated_least S init (fun q => {x | P q x})
    (fun q x h => hinit q x h) hstep q hx

/- Paper: Lemma 112 "Joint composition of schemes" (Section 2.3). -/
theorem independent_restricted_product {I : Type u} {X : I → Type v}
    {A : I → Type w} (P : ∀ i, Scheme (X i) (A i)) (R : Set (∀ i, A i))
    (a : ∀ i, A i) :
    (a ∈ R ∧ ∃ x : ∀ i, X i, ∀ i, (x i,a i) ∈ (P i).graph) ↔
    a ∈ R ∧ ∀ i, a i ∈ (P i).instances := by
  rw [independent_substitution_product P a]

/- Paper: Theorem 122 "Closure and structural induction" (Section 2.4). -/
theorem generated_initial (S : Signature.{u,v,w} Q C)
    (init : ∀ q, Set (C q)) (q : Q) :
    init q ⊆ Generated S init q := fun _ h => ⟨0,h⟩

theorem finite_generation_level (S : Signature.{u,v,w} Q C)
    [∀ q, Finite (S.Op q)] (init : ∀ q, Set (C q))
    (hinit : ∀ q, (init q).Finite) :
    ∀ n q, (Level S init n q).Finite := by
  classical
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    intro q
    let A (f : S.Op q) := ∀ i : Fin (S.arity f),
      {x : C (S.arg f i) // x ∈ Level S init n (S.arg f i)}
    letI : ∀ f : S.Op q, Finite (A f) := by
      intro f
      letI : ∀ i : Fin (S.arity f),
          Finite {x : C (S.arg f i) // x ∈ Level S init n (S.arg f i)} :=
        fun i => ih (S.arg f i)
      dsimp [A]
      infer_instance
    let R : (Σ f : S.Op q, A f) → Option (C q) :=
      fun p => S.run p.1 (fun i => (p.2 i).val)
    haveI : Finite (Set.range R) := Set.finite_range R
    let T : Set (C q) := {x | ∃ (f : S.Op q) (a : ∀ i, C (S.arg f i)),
      (∀ i, a i ∈ Level S init n (S.arg f i)) ∧ S.run f a = some x}
    let emb : T → Set.range R := fun x => ⟨some x.val,by
      rcases x.property with ⟨f,a,ha,hf⟩
      exact ⟨⟨f,fun i => ⟨a i,ha i⟩⟩,hf⟩⟩
    have hT : T.Finite := Finite.of_injective emb (by
      intro a b h
      apply Subtype.ext
      exact Option.some.inj (congrArg Subtype.val h))
    exact (ih q).union hT

end LTIntRelease.LTInt.P01
