/- Shared formal support for the paper results.
In the paper: Sections 1.1, 1.3, 1.4.
Related paper statements: Proposition 10, Definition 24, Definition 41, Definition 43,
  Theorem 44, Proposition 48. -/
import LTIntRelease.Support.LTabs.A01.Spaces

namespace LTIntRelease.LTabs.A01
open Set Function
open scoped BigOperators
noncomputable section
universe u

section CausalAlgebra
variable {n : ℕ} {E F G : Fin n → Type*} {Θ : Type*}

def relComp (S R : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun i j => ∃ k, S i k ∧ R k j

theorem causal_id (U : Set (State E × Θ)) :
    PrefixCausalOn U (fun z => z.1) := by
  intro x y hx hy hp i h
  exact h i le_rfl

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem depends_comp (R S : Fin n → Fin n → Prop)
    (U : Set (State E × Θ)) (V : Set (State F × Θ))
    (f : State E × Θ → State F) (g : State F × Θ → State G)
    (hf : DependsOnOn R U f) (hg : DependsOnOn S V g) :
    DependsOnOn (relComp S R) (U ∩ (fun z => (f z,z.2)) ⁻¹' V)
      (fun z => g (f z,z.2)) := by
  intro x y hx hy hp i h
  apply hg (f x,x.2) (f y,y.2) hx.2 hy.2 hp i
  intro k hk
  apply hf x y hx.1 hy.1 hp k
  intro j hj
  exact h j ⟨k,hk,hj⟩

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem causal_comp (U : Set (State E × Θ)) (V : Set (State F × Θ))
    (f : State E × Θ → State F) (g : State F × Θ → State G)
    (hf : PrefixCausalOn U f) (hg : PrefixCausalOn V g) :
    PrefixCausalOn (U ∩ (fun z => (f z,z.2)) ⁻¹' V)
      (fun z => g (f z,z.2)) := by
  intro x y hx hy hp i h
  apply hg (f x,x.2) (f y,y.2) hx.2 hy.2 hp i
  intro k hk
  exact hf x y hx.1 hy.1 hp k (fun j hj => h j (hj.trans hk))

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem depends_sum [∀ i, Add (F i)]
    (R S : Fin n → Fin n → Prop) (U V : Set (State E × Θ))
    (f g : State E × Θ → State F)
    (hf : DependsOnOn R U f) (hg : DependsOnOn S V g) :
    DependsOnOn (fun i j => R i j ∨ S i j) (U ∩ V) (fun z => f z + g z) := by
  intro x y hx hy hp i h
  change f x i + g x i = f y i + g y i
  rw [hf x y hx.1 hy.1 hp i (fun j hj => h j (Or.inl hj)),
      hg x y hx.2 hy.2 hp i (fun j hj => h j (Or.inr hj))]

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem causal_add [∀ i, Add (F i)]
    (U V : Set (State E × Θ)) (f g : State E × Θ → State F)
    (hf : PrefixCausalOn U f) (hg : PrefixCausalOn V g) :
    PrefixCausalOn (U ∩ V) (fun z => f z + g z) := by
  intro x y hx hy hp i h
  change f x i + g x i = f y i + g y i
  rw [hf x y hx.1 hy.1 hp i h, hg x y hx.2 hy.2 hp i h]

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem depends_parallel (R S : Fin n → Fin n → Prop)
    (U V : Set (State E × Θ)) (f : State E × Θ → State F)
    (g : State E × Θ → State G)
    (hf : DependsOnOn R U f) (hg : DependsOnOn S V g) :
    DependsOnOn (F := fun i => F i × G i) (fun i j => R i j ∨ S i j)
      (U ∩ V) (fun z i => (f z i,g z i)) := by
  intro x y hx hy hp i h
  exact Prod.ext
    (hf x y hx.1 hy.1 hp i (fun j hj => h j (Or.inl hj)))
    (hg x y hx.2 hy.2 hp i (fun j hj => h j (Or.inr hj)))

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem causal_parallel (U V : Set (State E × Θ))
    (f : State E × Θ → State F) (g : State E × Θ → State G)
    (hf : PrefixCausalOn U f) (hg : PrefixCausalOn V g) :
    PrefixCausalOn (F := fun i => F i × G i) (U ∩ V)
      (fun z i => (f z i,g z i)) := by
  intro x y hx hy hp i h
  exact Prod.ext (hf x y hx.1 hy.1 hp i h) (hg x y hx.2 hy.2 hp i h)

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem no_path_no_dependence (R : Fin n → Fin n → Prop)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (hf : DependsOnOn R U f) (x y : State E × Θ)
    (hx : x ∈ U) (hy : y ∈ U) (hp : x.2 = y.2)
    (i j : Fin n) (hn : ¬R i j) (he : ∀ k, k ≠ j → x.1 k = y.1 k) :
    f x i = f y i := by
  apply hf x y hx hy hp i
  intro k hk
  exact he k (fun e => hn (e ▸ hk))

theorem nonlinear_distrib_counterexample :
    ((1:ℝ)+1)^2 ≠ (1:ℝ)^2+1^2 := by norm_num
end CausalAlgebra

section FamilyAlgebra
variable {E F G : ℕ → Type*} {Θ : Type*}

theorem consistent_id (cap : ℕ) :
    PrefixConsistentOn (E := E) (F := E) (Θ := Θ) cap
      (fun _ => Set.univ) (fun _ z => z.1) := by
  intro m n hm h hn z hz
  exact ⟨Set.mem_univ _,rfl⟩

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem consistent_comp (cap : ℕ)
    (U : (n : ℕ) → Set (FamilyState E n × Θ))
    (V : (n : ℕ) → Set (FamilyState F n × Θ))
    (f : (n : ℕ) → FamilyState E n × Θ → FamilyState F n)
    (g : (n : ℕ) → FamilyState F n × Θ → FamilyState G n)
    (hf : PrefixConsistentOn cap U f) (hg : PrefixConsistentOn cap V g) :
    PrefixConsistentOn cap
      (fun n => U n ∩ (fun z => (f n z,z.2)) ⁻¹' V n)
      (fun n z => g n (f n z,z.2)) := by
  intro m n hm h hn z hz
  rcases hf m n hm h hn z hz.1 with ⟨hu,hf'⟩
  rcases hg m n hm h hn (f n z,z.2) hz.2 with ⟨hv,hg'⟩
  refine ⟨⟨hu,?_⟩,?_⟩
  · change (f m (restrictPrefix h z.1,z.2),z.2) ∈ V m
    rw [← hf']
    exact hv
  · change restrictPrefix h (g n (f n z,z.2)) =
      g m (f m (restrictPrefix h z.1,z.2),z.2)
    simpa only [hf'] using hg'

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem consistent_add [∀ i, Add (F i)] (cap : ℕ)
    (U V : (n : ℕ) → Set (FamilyState E n × Θ))
    (f g : (n : ℕ) → FamilyState E n × Θ → FamilyState F n)
    (hf : PrefixConsistentOn cap U f) (hg : PrefixConsistentOn cap V g) :
    PrefixConsistentOn cap (fun n => U n ∩ V n) (fun n z => f n z + g n z) := by
  intro m n hm h hn z hz
  rcases hf m n hm h hn z hz.1 with ⟨hu,he⟩
  rcases hg m n hm h hn z hz.2 with ⟨hv,hg'⟩
  refine ⟨⟨hu,hv⟩,?_⟩
  funext i
  exact congrArg₂ (·+·) (congrFun he i) (congrFun hg' i)

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem consistent_parallel (cap : ℕ)
    (U V : (n : ℕ) → Set (FamilyState E n × Θ))
    (f : (n : ℕ) → FamilyState E n × Θ → FamilyState F n)
    (g : (n : ℕ) → FamilyState E n × Θ → FamilyState G n)
    (hf : PrefixConsistentOn cap U f) (hg : PrefixConsistentOn cap V g) :
    PrefixConsistentOn (F := fun i => F i × G i) cap
      (fun n => U n ∩ V n) (fun n z i => (f n z i,g n z i)) := by
  intro m n hm h hn z hz
  rcases hf m n hm h hn z hz.1 with ⟨hu,he⟩
  rcases hg m n hm h hn z hz.2 with ⟨hv,hg'⟩
  refine ⟨⟨hu,hv⟩,?_⟩
  funext i
  exact Prod.ext (congrFun he i) (congrFun hg' i)
end FamilyAlgebra

section Reach
variable {n : ℕ} {E : ℕ → Fin n → Type*} {Θ : Type*}

/- Paper: Proposition 48 "Decomposition of blocks over paths" (Section 1.4). -/
def reach (R : ℕ → Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
  | 0, i, j => i = j
  | l+1, i, j => ∃ k, R l i k ∧ reach R l k j

theorem causal_reach_le (R : ℕ → Fin n → Fin n → Prop)
    (hR : ∀ l i j, R l i j → j ≤ i) (L : ℕ) :
    ∀ i j, reach R L i j → j ≤ i := by
  induction L with
  | zero =>
    intro i j h
    change i = j at h
    subst j
    exact le_rfl
  | succ l ih =>
    rintro i j ⟨k,hk,hj⟩
    exact (ih k j hj).trans (hR l i k hk)

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem depends_run (R : ℕ → Fin n → Fin n → Prop)
    (f : ParamStep (fun l => State (E l)) Θ)
    (U : (l : ℕ) → Set (State (E l) × Θ))
    (hf : ∀ l, DependsOnOn (R l) (U l) (f l)) (L : ℕ) :
    DependsOnOn (reach R L) (runDomain f U L) (fun z => (runOn f L z).1) := by
  induction L with
  | zero =>
    intro x y hx hy hp i h
    exact h i rfl
  | succ l ih =>
    intro x y hx hy hp i h
    change f l (runOn f l x) i = f l (runOn f l y) i
    apply hf l _ _ hx.2 hy.2 (by simpa using hp) i
    intro k hk
    exact ih x y hx.1 hy.1 hp k (fun j hj => h j ⟨k,hk,hj⟩)
end Reach

/-- A typed chain is a finite algebraic grouping of adjacent steps.
    Each actual intermediate type remains in the constructors. -/
inductive Chain : Type u → Type u → Type (u+1)
  | nil (X : Type u) : Chain X X
  | cons {X Y Z : Type u} (f : X → Y) (tail : Chain Y Z) : Chain X Z

def Chain.run : {X Y : Type u} → Chain X Y → X → Y
  | _,_,.nil _,x => x
  | _,_,.cons f t,x => t.run (f x)

def Chain.append : {X Y Z : Type u} → Chain X Y → Chain Y Z → Chain X Z
  | _,_,_,.nil _,q => q
  | _,_,_,.cons f t,q => .cons f (t.append q)

theorem runFrom_comp {X Y Z : Type u} (p : Chain X Y) (q : Chain Y Z)
    (x : X) : (p.append q).run x = q.run (p.run x) := by
  induction p with
  | nil => rfl
  | cons f t ih => exact ih q (f x)

theorem insert_identity {X Y Z : Type u} (p : Chain X Y) (q : Chain Y Z)
    (x : X) : (p.append (.cons id q)).run x = (p.append q).run x := by
  rw [runFrom_comp,runFrom_comp]
  rfl

theorem comp_assoc_on {X Y Z W : Type*} (f : X → Y) (g : Y → Z)
    (h : Z → W) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := rfl

/-- Paired typed chain for the nonlinear telescoping identity. -/
inductive PairChain : Type u → Type u → Type (u+1)
  | nil (X : Type u) : PairChain X X
  | cons {X Y Z : Type u} (f g : X → Y) (tail : PairChain Y Z) : PairChain X Z

def PairChain.runF : {X Y : Type u} → PairChain X Y → X → Y
  | _,_,.nil _,x => x
  | _,_,.cons f _ t,x => t.runF (f x)

def PairChain.runG : {X Y : Type u} → PairChain X Y → X → Y
  | _,_,.nil _,x => x
  | _,_,.cons _ g t,x => t.runG (g x)

/-- Actual hybrid outputs, ordered from G-only to F-only. -/
def PairChain.hybrid : {X Y : Type u} → PairChain X Y → X → List Y
  | _,_,.nil _,x => [x]
  | _,_,.cons f g t,x => t.runG (g x) :: t.hybrid (f x)

/-- Each term is a difference *after* applying the common nonlinear tail. -/
def PairChain.hybridTerms : {X Y : Type u} → [AddCommGroup Y] →
    PairChain X Y → X → List Y
  | _,_,_,.nil _,_ => []
  | _,_,_,.cons f g t,x =>
      (t.runG (f x) - t.runG (g x)) :: t.hybridTerms (f x)

theorem hybrid_telescope {X Y : Type u} [AddCommGroup Y]
    (p : PairChain X Y) (x : X) :
    p.runF x - p.runG x = (p.hybridTerms x).sum := by
  -- The additive structure lives on the final type, an index of PairChain:
  -- revert it so that induction generalizes it together with the index.
  rename_i inst
  revert inst x
  induction p with
  | nil => intro _ x; simp [PairChain.runF,PairChain.runG,PairChain.hybridTerms]
  | cons f g t ih =>
    intro _ x
    simp only [PairChain.runF,PairChain.runG,PairChain.hybridTerms,List.sum_cons]
    rw [← ih (f x)]
    abel

theorem linear_hybrid_telescope {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (tail : X →L[ℝ] Y) (a b : X) :
    tail a - tail b = tail (a-b) := (map_sub tail a b).symm

theorem nonlinear_tail_example : (2:ℝ)^2-1^2 ≠ (2-1)^2 := by norm_num

section Bridges
variable {X Y : Type*}
abbrev Bridge (X Y : Type*) := X → Y

theorem leftInverse_injective (I : X → Y) (P : Y → X)
    (h : Function.LeftInverse P I) : Function.Injective I := h.injective

theorem leftInverse_surjective (I : X → Y) (P : Y → X)
    (h : Function.LeftInverse P I) : Function.Surjective P := h.surjective

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem proj_idempotent (I : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (h : Function.LeftInverse P I) :
    (I.comp P).comp (I.comp P) = I.comp P := by
  ext y
  change I (P (I (P y))) = I (P y)
  rw [h]

theorem proj_range (I : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (h : Function.LeftInverse P I) : Set.range (I.comp P) = Set.range I := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨P v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨I v,by change I (P (I v)) = I v; rw [h]⟩

theorem direct_sum_decomp (I : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (h : Function.LeftInverse P I) (y : Y) :
    ∃! x : X, ∃ z : Y, P z = 0 ∧ y = I x + z := by
  refine ⟨P y,⟨y-I (P y),?_ ,?_⟩,?_⟩
  · rw [map_sub,h,sub_self]
  · abel
  · rintro x ⟨z,hz,he⟩
    calc
      x = P (I x) := (h x).symm
      _ = P (I x + z) := by rw [map_add,hz,add_zero]
      _ = P y := by rw [← he]

theorem bridge_norm_bound (I : X →L[ℝ] Y) (x : X) :
    ‖I x‖ ≤ ‖I‖ * ‖x‖ := I.le_opNorm x

theorem scaled_bridge_not_isometry :
    ‖(2:ℝ)*(1:ℝ)‖ ≠ ‖(1:ℝ)‖ := by norm_num
end Bridges

section Diagram
variable {X Y : ℕ → Type*}

def simpleRun (f : (l : ℕ) → X l → X (l+1)) :
    (l : ℕ) → X 0 → X l
  | 0,x => x
  | l+1,x => f l (simpleRun f l x)

theorem commute_run (f : (l : ℕ) → X l → X (l+1))
    (g : (l : ℕ) → Y l → Y (l+1))
    (c : (l : ℕ) → X l → Y l) (x : X 0) (L : ℕ)
    (h : ∀ l < L, c (l+1) (f l (simpleRun f l x)) =
      g l (c l (simpleRun f l x))) :
    c L (simpleRun f L x) = simpleRun g L (c 0 x) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    change c (l+1) (f l (simpleRun f l x)) =
      g l (simpleRun g l (c 0 x))
    rw [h l (by omega), ih (fun k hk => h k (by omega))]

/- Paper: Theorem 44 "Commutativity of consistent computations" (Section 1.3). -/
theorem readout_agreement {Z : Type*}
    (f : (l : ℕ) → X l → X (l+1))
    (g : (l : ℕ) → Y l → Y (l+1))
    (c : (l : ℕ) → X l → Y l) (x : X 0) (L : ℕ)
    (h : ∀ l < L, c (l+1) (f l (simpleRun f l x)) =
      g l (c l (simpleRun f l x)))
    (rf : X L → Z) (rg : Y L → Z)
    (hr : rf (simpleRun f L x) = rg (c L (simpleRun f L x))) :
    rf (simpleRun f L x) = rg (simpleRun g L (c 0 x)) := by
  rw [hr,commute_run f g c x L h]

theorem commute_comp {A B C D E F : Type*}
    (f : A → B) (g : B → C) (u : D → E) (v : E → F)
    (ca : A → D) (cb : B → E) (cc : C → F)
    (h1 : ∀ x, cb (f x) = u (ca x)) (h2 : ∀ y, cc (g y) = v (cb y))
    (x : A) : cc (g (f x)) = v (u (ca x)) := by rw [h2,h1]

/- Paper: Definition 43 "Commutativity defect" (Section 1.3). -/
def diagramDefect {A B C D : Type*} [Sub D]
    (f : A → B) (g : C → D) (c : A → C) (c' : B → D) (x : A) : D :=
  g (c x) - c' (f x)

/- Paper: Definition 43 "Commutativity defect" (Section 1.3). -/
theorem aligned_step_defect {A B C D : Type*} [Sub D]
    (f : A → B) (g : C → D) (c : A → C) (c' : B → D)
    (x : A) (y : C) (h : y = c x) :
    g y - c' (f x) = diagramDefect f g c c' x := by subst y; rfl
end Diagram

section HybridDomains

/-- A finite typed chain with explicit admissible domains at each step.
    Functions are total Lean representations; validity restricts their use. -/
inductive DomainChain : Type u → Type u → Type (u+1)
  | nil (X : Type u) : DomainChain X X
  | cons {X Y Z : Type u} (f : X → Y) (U : Set X)
      (tail : DomainChain Y Z) : DomainChain X Z

def DomainChain.run : {X Y : Type u} → DomainChain X Y → X → Y
  | _,_,.nil _,x => x
  | _,_,.cons f _ t,x => t.run (f x)

def DomainChain.valid : {X Y : Type u} → DomainChain X Y → X → Prop
  | _,_,.nil _,_ => True
  | _,_,.cons f U t,x => x ∈ U ∧ t.valid (f x)

def DomainChain.append : {X Y Z : Type u} → DomainChain X Y →
    DomainChain Y Z → DomainChain X Z
  | _,_,_,.nil _,q => q
  | _,_,_,.cons f U t,q => .cons f U (t.append q)

theorem groupRun {X Y Z : Type u} (p : DomainChain X Y)
    (q : DomainChain Y Z) (x : X) :
    (p.append q).run x = q.run (p.run x) ∧
      ((p.append q).valid x ↔ p.valid x ∧ q.valid (p.run x)) := by
  induction p with
  | nil => simp [DomainChain.run,DomainChain.valid,DomainChain.append]
  | cons f U t ih =>
    rcases ih q (f x) with ⟨he,hv⟩
    simp only [DomainChain.append,DomainChain.run,DomainChain.valid,he,hv]
    exact ⟨trivial,and_assoc.symm⟩

theorem insert_identity_domain {X Y Z : Type u} (p : DomainChain X Y)
    (q : DomainChain Y Z) (x : X) :
    (p.append (.cons id Set.univ q)).run x = (p.append q).run x ∧
      ((p.append (.cons id Set.univ q)).valid x ↔ (p.append q).valid x) := by
  rcases groupRun p q x with ⟨he,hv⟩
  rcases groupRun p (.cons id Set.univ q) x with ⟨he',hv'⟩
  simp [he,he',hv,hv',DomainChain.run,DomainChain.valid]

def adjacentDiff {Y : Type*} [Sub Y] : List Y → List Y
  | a::b::xs => (b-a)::adjacentDiff (b::xs)
  | _ => []

theorem hybrid_head {X Y : Type u} (p : PairChain X Y) (x : X) :
    ∃ xs, p.hybrid x = p.runG x :: xs := by
  cases p with
  | nil => exact ⟨[],rfl⟩
  | cons f g t => exact ⟨t.hybrid (f x),rfl⟩

theorem hybrid_adjacent {X Y : Type u} [AddCommGroup Y]
    (p : PairChain X Y) (x : X) :
    adjacentDiff (p.hybrid x) = p.hybridTerms x := by
  -- As in hybrid_telescope: generalize the instance on the final index.
  rename_i inst
  revert inst x
  induction p with
  | nil => intro _ x; rfl
  | cons f g t ih =>
    intro _ x
    obtain ⟨xs,he⟩ := hybrid_head t (f x)
    have hi := ih (f x)
    rw [he] at hi
    simp only [PairChain.hybrid,PairChain.hybridTerms,he,adjacentDiff]
    rw [hi]

/-- Pair of chains with explicit domain obligations for *all* hybrids. -/
inductive CheckedPairChain : Type u → Type u → Type (u+1)
  | nil (X : Type u) : CheckedPairChain X X
  | cons {X Y Z : Type u} (f g : X → Y) (U V : Set X)
      (tail : CheckedPairChain Y Z) : CheckedPairChain X Z

def CheckedPairChain.erase : {X Y : Type u} → CheckedPairChain X Y → PairChain X Y
  | _,_,.nil X => .nil X
  | _,_,.cons f g _ _ t => .cons f g t.erase

def CheckedPairChain.validG : {X Y : Type u} → CheckedPairChain X Y → X → Prop
  | _,_,.nil _,_ => True
  | _,_,.cons _ g _ V t,x => x ∈ V ∧ t.validG (g x)

def CheckedPairChain.validHybrids : {X Y : Type u} → CheckedPairChain X Y → X → Prop
  | _,_,.nil _,_ => True
  | _,_,.cons f g U V t,x =>
      x ∈ U ∧ x ∈ V ∧ t.validG (g x) ∧ t.validHybrids (f x)

theorem checked_hybrid_telescope {X Y : Type u} [AddCommGroup Y]
    (p : CheckedPairChain X Y) (x : X) (_hv : p.validHybrids x) :
    p.erase.runF x - p.erase.runG x = (p.erase.hybridTerms x).sum :=
  hybrid_telescope p.erase x
end HybridDomains

section GroupFamilies
variable {n : ℕ} {E : ℕ → Fin n → Type*} {Θ : Type*}

theorem group_causal (f : ParamStep (fun l => State (E l)) Θ)
    (U : (l : ℕ) → Set (State (E l) × Θ))
    (hf : ∀ l, PrefixCausalOn (U l) (f l)) (L : ℕ) :
    PrefixCausalOn (runDomain f U L) (fun z => (runOn f L z).1) := by
  intro x y hx hy hp i hi
  exact depends_run (fun _ i j => j ≤ i) f U hf L x y hx hy hp i
    (fun j hj => hi j (causal_reach_le (fun _ i j => j ≤ i)
      (fun _ _ _ h => h) L i j hj))

theorem pointwise_bridge_causal {F : Fin n → Type*}
    (g : (i : Fin n) → E 0 i → F i) :
    PrefixCausalOn (Θ := Θ) Set.univ (fun z i => g i (z.1 i)) := by
  intro x y hx hy hp i h
  change g i (x.1 i) = g i (y.1 i)
  rw [h i le_rfl]
end GroupFamilies

section MultiLength
variable {E : ℕ → ℕ → Type*} {Θ : Type*}
variable (cap : ℕ)
variable (f : (l n : ℕ) → FamilyState (E l) n × Θ → FamilyState (E (l+1)) n)
variable (U : (l n : ℕ) → Set (FamilyState (E l) n × Θ))

theorem group_consistent
    (hf : ∀ l, PrefixConsistentOn cap (U l) (f l)) (L : ℕ) :
    PrefixConsistentOn cap (fun n => runDomain (fun l => f l n) (fun l => U l n) L)
      (fun n z => (runOn (fun l => f l n) L z).1) := by
  induction L with
  | zero => exact consistent_id cap
  | succ l ih =>
    have h := consistent_comp cap
      (fun n => runDomain (fun k => f k n) (fun k => U k n) l) (U l)
      (fun n z => (runOn (fun k => f k n) l z).1) (f l) ih (hf l)
    have hpair : ∀ n (z : FamilyState (E 0) n × Θ),
        ((runOn (fun k => f k n) l z).1,z.2) = runOn (fun k => f k n) l z :=
      fun n z => Prod.ext rfl (runOn_param (fun k => f k n) l z).symm
    simpa only [runDomain,runOn,jointStep,runOn_param,hpair] using h
end MultiLength

theorem postnorm_not_identity :
    (fun x : ℝ => x / 2) ((2:ℝ)+0) ≠ (2:ℝ) := by norm_num

theorem hidden_defect_example :
    diagramDefect (id : ℝ → ℝ)
      (fun y : ℝ × ℝ => (y.1,y.2+1)) (fun x => (x,0))
      (fun x => (x,0)) 2 = (0,1) ∧
      (fun y : ℝ × ℝ => y.1) ((2:ℝ),1) = (2:ℝ) := by
  constructor
  · norm_num [diagramDefect]
  · rfl

section FiniteCausalStack
variable {n : ℕ} {E : ℕ → Fin n → Type*} {Θ : Type*}

theorem depends_run_finite (R : ℕ → Fin n → Fin n → Prop)
    (f : ParamStep (fun l => State (E l)) Θ)
    (U : (l : ℕ) → Set (State (E l) × Θ)) (L : ℕ)
    (hf : ∀ l < L, DependsOnOn (R l) (U l) (f l)) :
    DependsOnOn (reach R L) (runDomain f U L) (fun z => (runOn f L z).1) := by
  induction L with
  | zero =>
    intro x y hx hy hp i h
    exact h i rfl
  | succ l ih =>
    intro x y hx hy hp i h
    change f l (runOn f l x) i = f l (runOn f l y) i
    apply hf l (by omega) _ _ hx.2 hy.2 (by simpa using hp) i
    intro k hk
    exact ih (fun a ha => hf a (by omega)) x y hx.1 hy.1 hp k
      (fun j hj => h j ⟨k,hk,hj⟩)

theorem group_causal_finite (f : ParamStep (fun l => State (E l)) Θ)
    (U : (l : ℕ) → Set (State (E l) × Θ)) (L : ℕ)
    (hf : ∀ l < L, PrefixCausalOn (U l) (f l)) :
    PrefixCausalOn (runDomain f U L) (fun z => (runOn f L z).1) := by
  intro x y hx hy hp i hi
  exact depends_run_finite (fun _ i j => j ≤ i) f U L hf x y hx hy hp i
    (fun j hj => hi j (causal_reach_le (fun _ i j => j ≤ i)
      (fun _ _ _ h => h) L i j hj))
end FiniteCausalStack

section FiniteLengthStack
variable {E : ℕ → ℕ → Type*} {Θ : Type*}

theorem group_consistent_finite (cap : ℕ)
    (f : (l n : ℕ) → FamilyState (E l) n × Θ → FamilyState (E (l+1)) n)
    (U : (l n : ℕ) → Set (FamilyState (E l) n × Θ)) (L : ℕ)
    (hf : ∀ l < L, PrefixConsistentOn cap (U l) (f l)) :
    PrefixConsistentOn cap (fun n => runDomain (fun l => f l n) (fun l => U l n) L)
      (fun n z => (runOn (fun l => f l n) L z).1) := by
  induction L with
  | zero => exact consistent_id cap
  | succ l ih =>
    have h := consistent_comp cap
      (fun n => runDomain (fun k => f k n) (fun k => U k n) l) (U l)
      (fun n z => (runOn (fun k => f k n) l z).1) (f l)
      (ih (fun k hk => hf k (by omega))) (hf l (by omega))
    have hpair : ∀ n (z : FamilyState (E 0) n × Θ),
        ((runOn (fun k => f k n) l z).1,z.2) = runOn (fun k => f k n) l z :=
      fun n z => Prod.ext rfl (runOn_param (fun k => f k n) l z).symm
    simpa only [runDomain,runOn,jointStep,runOn_param,hpair] using h
end FiniteLengthStack

section CausalInterfaces
variable {n : ℕ} {E F G : Fin n → Type*}

/- Paper: Definition 24 "Two-sided causal change of coordinates" (Section 1.3);
   Definition 41 "Causal map" (Section 1.3). -/
/-- A raw typed map becomes an admissible causal bridge on a specified domain. -/
def CausalBridgeOn (U : Set (State E)) (C : State E → State F) : Prop :=
  ∀ x y, x ∈ U → y ∈ U → ∀ i, (∀ j ≤ i, x j=y j) → C x i=C y i

theorem causalBridge_iff_prefix (U : Set (State E)) (C : State E → State F) :
    CausalBridgeOn U C ↔ PrefixCausalOn (Θ:=Unit) (fun z => z.1 ∈ U)
      (fun z => C z.1) := by
  constructor
  · intro h x y hx hy hp i he
    exact h x.1 y.1 hx hy i he
  · intro h x y hx hy i he
    exact h (x,()) (y,()) hx hy rfl i he

theorem causalBridge_pointwise (C : (i : Fin n) → E i → F i) :
    CausalBridgeOn Set.univ (fun x i => C i (x i)) := by
  intro x y hx hy i he
  change C i (x i) = C i (y i)
  rw [he i le_rfl]

theorem causalBridge_comp (U : Set (State E)) (V : Set (State F))
    (C : State E → State F) (D : State F → State G)
    (hC : CausalBridgeOn U C) (hD : CausalBridgeOn V D) :
    CausalBridgeOn (U ∩ C ⁻¹' V) (D ∘ C) := by
  intro x y hx hy i he
  apply hD (C x) (C y) hx.2 hy.2 i
  intro k hk
  exact hC x y hx.1 hy.1 k (fun j hj => he j (hj.trans hk))

/- Paper: Theorem 44 "Commutativity of consistent computations" (Section 1.3). -/
theorem diagramDefect_zero_iff {A B C D : Type*} [AddCommGroup D]
    (f : A → B) (g : C → D) (c : A → C) (c' : B → D) (x : A) :
    diagramDefect f g c c' x = 0 ↔ c' (f x)=g (c x) := by
  rw [diagramDefect,sub_eq_zero,eq_comm]

/- Paper: Theorem 44 "Commutativity of consistent computations" (Section 1.3). -/
theorem commute_run_of_zero_defect {X Y : ℕ → Type*}
    [∀ l, AddCommGroup (Y l)]
    (f : (l : ℕ) → X l → X (l+1))
    (g : (l : ℕ) → Y l → Y (l+1))
    (c : (l : ℕ) → X l → Y l) (x : X 0) (L : ℕ)
    (h : ∀ l < L, diagramDefect (f l) (g l) (c l) (c (l+1)) (simpleRun f l x)=0) :
    c L (simpleRun f L x)=simpleRun g L (c 0 x) :=
  commute_run f g c x L (fun l hl =>
    (diagramDefect_zero_iff (f l) (g l) (c l) (c (l+1)) _).mp (h l hl))
end CausalInterfaces

section BridgeUnique
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem direct_sum_unique_pair (I : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (h : Function.LeftInverse P I) (y : Y) :
    ∃! q : X × Y, P q.2 = 0 ∧ y = I q.1 + q.2 := by
  refine ⟨(P y,y-I (P y)),⟨?_,?_⟩,?_⟩
  · change P (y-I (P y)) = 0
    rw [map_sub,h,sub_self]
  · change y = I (P y)+(y-I (P y))
    abel
  · rintro ⟨x,z⟩ ⟨hz,hy⟩
    change P z = 0 at hz
    change y = I x+z at hy
    have hx : x=P y := by
      rw [hy,map_add,h,hz,add_zero]
    apply Prod.ext
    · exact hx
    · change z=y-I (P y)
      rw [← hx,hy]
      abel

theorem bridge_range_ker_trivial (I : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (h : Function.LeftInverse P I) (y : Y)
    (hr : y ∈ Set.range I) (hk : P y=0) : y=0 := by
  obtain ⟨x,rfl⟩ := hr
  rw [h] at hk
  rw [hk,map_zero]
end BridgeUnique

end
end LTIntRelease.LTabs.A01
