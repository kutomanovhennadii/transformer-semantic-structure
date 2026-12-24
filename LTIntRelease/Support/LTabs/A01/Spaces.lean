/- Shared formal support for the paper results.
In the paper: Sections 1.1, 1.4.
Related paper statements: Definition 1, Definition 6, Proposition 10, Definition 45, Theorem 47. -/
import Mathlib

namespace LTIntRelease.LTabs.A01
open Set Function
open scoped BigOperators Topology
noncomputable section

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
abbrev State {n : ℕ} (E : Fin n → Type*) := (i : Fin n) → E i
/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1);
   Definition 6 "Dependence and causality" (Section 1.1). -/
abbrev FamilyState (E : ℕ → Type*) (n : ℕ) := (i : Fin n) → E i.val

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
/-- Discrete architecture metadata; no theorem is assumed in this record.
    Scheme carries the fixed positional maps, local interfaces and wiring. -/
structure Profile (Scheme : Type*) where
  vocabSize : ℕ
  cap : ℕ
  depth : ℕ
  headCount : ℕ → ℕ
  channelCount : ℕ → ℕ
  width : ℕ → ℕ → ℕ
  mask : ℕ → ℕ → ℕ → ℕ → Prop
  scheme : Scheme

section Coordinates
variable {n : ℕ} {E F G : Fin n → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

/- Paper: Definition 45 "Partial derivatives" (Section 1.4). -/
def coord (i : Fin n) : State E →L[ℝ] E i :=
  ContinuousLinearMap.proj i

/- Paper: Definition 45 "Partial derivatives" (Section 1.4). -/
def injectCoord (i : Fin n) : E i →L[ℝ] State E :=
  ContinuousLinearMap.single ℝ E i

/- Paper: Definition 45 "Partial derivatives" (Section 1.4). -/
def block (T : State E →L[ℝ] State F) (i j : Fin n) : E j →L[ℝ] F i :=
  (coord i).comp (T.comp (injectCoord j))

@[simp] theorem coord_inject_same (i : Fin n) (v : E i) :
    coord i (injectCoord i v) = v := by
  simp [coord, injectCoord]

theorem coord_inject_other (i j : Fin n) (h : i ≠ j) (v : E j) :
    coord i (injectCoord j v) = 0 := by
  simp [coord, injectCoord, h, Ne.symm h]

theorem sum_inject_coord (x : State E) :
    (∑ j : Fin n, injectCoord j (x j)) = x := by
  classical
  funext i
  simp [injectCoord, Finset.sum_apply]

@[simp] theorem block_apply (T : State E →L[ℝ] State F)
    (i j : Fin n) (v : E j) :
    block T i j v = T (injectCoord j v) i := rfl

theorem block_apply_sum (T : State E →L[ℝ] State F) (x : State E)
    (i : Fin n) : T x i = ∑ j : Fin n, block T i j (x j) := by
  calc
    T x i = T (∑ j : Fin n, injectCoord j (x j)) i := by
      rw [sum_inject_coord]
    _ = ∑ j : Fin n, block T i j (x j) := by
      simp [map_sum, Finset.sum_apply]

theorem block_comp (S : State F →L[ℝ] State G)
    (T : State E →L[ℝ] State F) (i j : Fin n) (v : E j) :
    block (S.comp T) i j v = ∑ k : Fin n, block S i k (block T k j v) := by
  change S (T (injectCoord j v)) i = _
  rw [block_apply_sum S]
  rfl

theorem block_ext (S T : State E →L[ℝ] State F)
    (h : ∀ i j, block S i j = block T i j) : S = T := by
  ext x i
  rw [block_apply_sum S, block_apply_sum T]
  simp only [h]
end Coordinates

section Sequences
variable {E : ℕ → Type*} {a b c m n k : ℕ}

/- Paper: Definition 6 "Dependence and causality" (Section 1.1). -/
def restrictPrefix (h : m ≤ n) (x : FamilyState E n) :
    FamilyState E m := fun i => x (Fin.castLE h i)

def suffix (m : ℕ) (x : FamilyState E (m+n)) :
    (j : Fin n) → E (m+j.val) := fun j => x (Fin.natAdd m j)

def concat (x : FamilyState E m) (y : (j : Fin n) → E (m+j.val)) :
    FamilyState E (m+n) :=
  @Fin.addCases m n (fun i => E i.val) x y

@[simp] theorem restrict_self (x : FamilyState E n) :
    restrictPrefix (le_refl n) x = x := rfl

theorem restrict_trans (hab : a ≤ b) (hbc : b ≤ c) (x : FamilyState E c) :
    restrictPrefix hab (restrictPrefix hbc x) =
      restrictPrefix (hab.trans hbc) x := rfl

@[simp] theorem concat_left (x : FamilyState E m)
    (y : (j : Fin n) → E (m+j.val)) (i : Fin m) :
    concat x y (Fin.castAdd n i) = x i := by
  simp [concat]

@[simp] theorem concat_right (x : FamilyState E m)
    (y : (j : Fin n) → E (m+j.val)) (j : Fin n) :
    concat x y (Fin.natAdd m j) = y j := by
  simp [concat]

theorem split_concat (x : FamilyState E m) (y : (j : Fin n) → E (m+j.val)) :
    restrictPrefix (Nat.le_add_right m n) (concat x y) = x ∧
      suffix m (concat x y) = y := by
  constructor
  · funext i
    exact concat_left x y i
  · funext j
    exact concat_right x y j

theorem concat_split (x : FamilyState E (m+n)) :
    concat (restrictPrefix (Nat.le_add_right m n) x) (suffix m x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact concat_left _ _ j
  · simp [suffix]

/-- Position-aware fold. The counter is part of the state, not reset in v. -/
def wordFold {Z A : Type*} (step : ℕ → Z → A → Z)
    (s : ℕ × Z) (w : List A) : ℕ × Z :=
  w.foldl (fun z a => (z.1+1, step z.1 z.2 a)) s

theorem wordFold_append {Z A : Type*} (step : ℕ → Z → A → Z)
    (s : ℕ × Z) (u v : List A) :
    wordFold step s (u++v) = wordFold step (wordFold step s u) v := by
  simp [wordFold, List.foldl_append]
end Sequences

section Domains
variable {X : ℕ → Type*} {Θ : Type*}

abbrev ParamStep (X : ℕ → Type*) (Θ : Type*) :=
  (l : ℕ) → X l × Θ → X (l+1)

def jointStep (f : ParamStep X Θ) (l : ℕ) (z : X l × Θ) : X (l+1) × Θ :=
  (f l z, z.2)

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
def runOn (f : ParamStep X Θ) : (l : ℕ) → X 0 × Θ → X l × Θ
  | 0, z => z
  | l+1, z => jointStep f l (runOn f l z)

def runDomain (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) :
    ℕ → Set (X 0 × Θ)
  | 0 => Set.univ
  | l+1 => runDomain f U l ∩ runOn f l ⁻¹' U l

@[simp] theorem runOn_param (f : ParamStep X Θ) (l : ℕ) (z : X 0 × Θ) :
    (runOn f l z).2 = z.2 := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
theorem admissibleComp (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (z : X 0 × Θ) (L : ℕ) :
    z ∈ runDomain f U L ↔ ∀ l < L, runOn f l z ∈ U l := by
  induction L with
  | zero => simp [runDomain]
  | succ L ih =>
    simp only [runDomain, mem_inter_iff, mem_preimage, ih]
    constructor
    · rintro ⟨h, hL⟩ l hl
      by_cases he : l = L
      · subst he; exact hL
      · exact h l (by omega)
    · intro h
      exact ⟨fun l hl => h l (by omega), h L (by omega)⟩

variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

theorem contDiffOn_jointStep (f : ParamStep X Θ)
    (U : (l : ℕ) → Set (X l × Θ)) (l : ℕ)
    (hf : ContDiffOn ℝ 1 (f l) (U l)) :
    ContDiffOn ℝ 1 (jointStep f l) (U l) := by
  exact hf.prodMk contDiff_snd.contDiffOn

theorem contDiffOn_run (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (hf : ∀ l, ContDiffOn ℝ 1 (f l) (U l)) (L : ℕ) :
    ContDiffOn ℝ 1 (runOn f L) (runDomain f U L) := by
  induction L with
  | zero => exact contDiff_id.contDiffOn
  | succ L ih => exact (contDiffOn_jointStep f U L (hf L)).comp_inter ih

theorem continuousOn_run (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (hf : ∀ l, ContinuousOn (f l) (U l)) (L : ℕ) :
    ContinuousOn (runOn f L) (runDomain f U L) := by
  induction L with
  | zero => exact continuous_id.continuousOn
  | succ L ih =>
    have hj : ContinuousOn (jointStep f L) (U L) :=
      (hf L).prodMk continuous_snd.continuousOn
    exact hj.comp (ih.mono inter_subset_left) inter_subset_right

theorem isOpen_runDomain (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (ho : ∀ l, IsOpen (U l)) (hf : ∀ l, ContinuousOn (f l) (U l)) (L : ℕ) :
    IsOpen (runDomain f U L) := by
  induction L with
  | zero => exact isOpen_univ
  | succ L ih => exact (continuousOn_run f U hf L).isOpen_inter_preimage ih (ho L)
end Domains

section Causality
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}

/- Paper: Definition 6 "Dependence and causality" (Section 1.1). -/
def DependsOnOn (R : Fin n → Fin n → Prop) (U : Set (State E × Θ))
    (f : State E × Θ → State F) : Prop :=
  ∀ x y, x ∈ U → y ∈ U → x.2 = y.2 →
    ∀ i, (∀ j, R i j → x.1 j = y.1 j) → f x i = f y i

def PrefixCausalOn (U : Set (State E × Θ)) (f : State E × Θ → State F) : Prop :=
  DependsOnOn (fun i j => j ≤ i) U f

def selectInput (R : Fin n → Fin n → Prop) (i : Fin n) (z : State E × Θ) :
    ((j : {j : Fin n // R i j}) → E j.val) × Θ :=
  (fun j => z.1 j.val, z.2)

def ConstOnFibers {X Z Y : Type*} (U : Set X) (p : X → Z) (f : X → Y) : Prop :=
  ∀ x y, x ∈ U → y ∈ U → p x = p y → f x = f y

theorem factor_image {X Z Y : Type*} (U : Set X) (p : X → Z) (f : X → Y) :
    ConstOnFibers U p f ↔
      ∃ g : (p '' U : Set Z) → Y,
        ∀ x (hx : x ∈ U), g ⟨p x, ⟨x,hx,rfl⟩⟩ = f x := by
  classical
  constructor
  · intro h
    refine ⟨fun z => f (Classical.choose z.property), ?_⟩
    intro x hx
    exact h _ x (Classical.choose_spec (show p x ∈ p '' U from ⟨x,hx,rfl⟩)).1 hx
      (Classical.choose_spec (show p x ∈ p '' U from ⟨x,hx,rfl⟩)).2
  · rintro ⟨g,hg⟩ x y hx hy h
    rw [← hg x hx, ← hg y hy]
    congr 1
    exact Subtype.ext h

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem depends_iff_factor (R : Fin n → Fin n → Prop) (U : Set (State E × Θ))
    (f : State E × Θ → State F) :
    DependsOnOn R U f ↔
      ∀ i, ∃ g : (selectInput R i '' U) → F i,
        ∀ x (hx : x ∈ U), g ⟨selectInput R i x, ⟨x,hx,rfl⟩⟩ = f x i := by
  constructor
  · intro h i
    apply (factor_image U (selectInput R i) (fun x => f x i)).mp
    intro x y hx hy he
    have hp := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    exact h x y hx hy hs i
      (fun j hj => congrFun hp ⟨j,hj⟩)
  · intro h x y hx hy hθ i hj
    have hfac := (factor_image U (selectInput R i) (fun x => f x i)).mpr (h i)
    apply hfac x y hx hy
    exact Prod.ext (funext fun j => hj j.val j.property) hθ

theorem dense_iff_prefix (U : Set (State E × Θ)) (f : State E × Θ → State F) :
    PrefixCausalOn U f ↔ ∀ x y, x ∈ U → y ∈ U → x.2 = y.2 →
      ∀ i : Fin n, (∀ j ≤ i, x.1 j = y.1 j) →
        ∀ k ≤ i, f x k = f y k := by
  constructor
  · intro h x y hx hy hθ i hi k hk
    exact h x y hx hy hθ k (fun j hj => hi j (hj.trans hk))
  · intro h x y hx hy hθ i hi
    exact h x y hx hy hθ i hi i le_rfl
end Causality

section Families
variable {E F : ℕ → Type*} {Θ : Type*}

/- Paper: Definition 6 "Dependence and causality" (Section 1.1). -/
def PrefixConsistentOn (cap : ℕ)
    (U : (n : ℕ) → Set (FamilyState E n × Θ))
    (f : (n : ℕ) → FamilyState E n × Θ → FamilyState F n) : Prop :=
  ∀ m n (hm : 0 < m) (h : m ≤ n), n ≤ cap → ∀ z ∈ U n,
    (restrictPrefix h z.1,z.2) ∈ U m ∧
    restrictPrefix h (f n z) = f m (restrictPrefix h z.1,z.2)

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem consistent_implies_causal (cap : ℕ)
    (U : (n : ℕ) → Set (FamilyState E n × Θ))
    (f : (n : ℕ) → FamilyState E n × Θ → FamilyState F n)
    (hf : PrefixConsistentOn cap U f) (n : ℕ) (hn : n ≤ cap) :
    PrefixCausalOn (U n) (f n) := by
  intro x y hx hy hθ i hi
  let m := i.val+1
  have hm : m ≤ n := i.isLt
  let j : Fin m := ⟨i.val, Nat.lt_succ_self _⟩
  have hcast : Fin.castLE hm j = i := Fin.ext rfl
  have hxy : restrictPrefix hm x.1 = restrictPrefix hm y.1 := by
    funext k
    exact hi (Fin.castLE hm k) (by change k.val ≤ i.val; have := k.isLt; omega)
  have h1 := congrFun (hf m n (Nat.succ_pos _) hm hn x hx).2 j
  have h2 := congrFun (hf m n (Nat.succ_pos _) hm hn y hy).2 j
  rw [show (restrictPrefix hm x.1,x.2) = (restrictPrefix hm y.1,y.2) from Prod.ext hxy hθ] at h1
  simpa only [restrictPrefix, hcast] using h1.trans h2.symm
end Families

section Reassociate
variable {E : ℕ → Type*} {m n k a b : ℕ}

def reindexLength (h : a = b) (x : FamilyState E a) : FamilyState E b :=
  h ▸ x

@[simp] theorem reindexLength_apply (h : a = b) (x : FamilyState E a)
    (i : Fin b) : reindexLength h x i = x (Fin.cast h.symm i) := by
  subst b
  rfl

/-- Reassociation transports the dependent type of the final slice. -/
theorem concat_assoc (x : FamilyState E m)
    (y : (i : Fin n) → E (m+i.val))
    (z : (i : Fin k) → E ((m+n)+i.val)) :
    reindexLength (Nat.add_assoc m n k) (concat (concat x y) z) =
      concat x (concat (E := fun q => E (m+q)) y
        (fun j => cast (congrArg E (Nat.add_assoc m n j.val)) (z j))) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · -- Fin.cast (Nat.add_assoc m n k).symm (Fin.castAdd (n+k) j) and
    -- Fin.castAdd k (Fin.castAdd n j) are definitionally equal.
    simp only [reindexLength_apply,concat_left]
    exact (concat_left (concat x y) z (Fin.castAdd n j)).trans (concat_left x y j)
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · -- Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.castAdd k a)) and
      -- Fin.castAdd k (Fin.natAdd m a) are definitionally equal.
      simp only [reindexLength_apply,concat_left,concat_right]
      exact (concat_left (concat x y) z (Fin.natAdd m a)).trans (concat_right x y a)
    · have he : Fin.cast (Nat.add_assoc m n k).symm
          (Fin.natAdd m (Fin.natAdd n b)) =
          Fin.natAdd (m+n) b := Fin.ext (Nat.add_assoc m n b.val).symm
      simp only [reindexLength_apply,concat_right]
      -- Transport along he matches the explicit cast of the final slice.
      apply eq_of_heq
      refine HEq.trans ?_ (cast_heq _ _).symm
      have key : ∀ p q : Fin (m+n+k), p = q →
          HEq (concat (concat x y) z p) (concat (concat x y) z q) := by
        intro p q hpq
        subst hpq
        rfl
      exact (key _ _ he).trans (heq_of_eq (concat_right (concat x y) z b))
end Reassociate

section CounterFamily
def lengthScale (n : ℕ) (z : FamilyState (fun _ => ℝ) n × Unit) :
    FamilyState (fun _ => ℝ) n := fun i => (n:ℝ)*z.1 i

theorem lengthScale_causal (n : ℕ) :
    PrefixCausalOn Set.univ (lengthScale n) := by
  intro x y hx hy hp i h
  simp [lengthScale,h i le_rfl]

/- Paper: Proposition 10 "Causal composition" (Section 1.1). -/
theorem causal_not_consistent :
    ¬ PrefixConsistentOn 2 (fun _ => Set.univ) lengthScale := by
  intro h
  have hh := (h 1 2 (by omega) (by omega) (by omega)
    ((fun _ => (1:ℝ)),()) (Set.mem_univ _)).2
  have h0 := congrFun hh (0 : Fin 1)
  norm_num [lengthScale,restrictPrefix] at h0
end CounterFamily

section FixedProfile
variable {Scheme : Type*} {E : ℕ → ℕ → Type*} {Θ : Type*}

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
/-- The same parameter space is used at every length and step. Discrete
    metadata is not differentiated. The scheme retains named interfaces. -/
structure ParamFamily (Scheme : Type*) (E : ℕ → ℕ → Type*) (Θ : Type*) where
  profile : Profile Scheme
  steps : (l n : ℕ) → FamilyState (E l) n × Θ → FamilyState (E (l+1)) n
  domains : (l n : ℕ) → Set (FamilyState (E l) n × Θ)

abbrev Profile.Token (σ : Profile Scheme) := Fin σ.vocabSize

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
def ParamFamily.admissible (P : ParamFamily Scheme E Θ) (n : ℕ)
    (x : FamilyState (E 0) n) (θ : Θ) : Prop :=
  0 < n ∧ n ≤ P.profile.cap ∧
    (x,θ) ∈ runDomain (fun l => P.steps l n) (fun l => P.domains l n) P.profile.depth

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
def ParamFamily.eval (P : ParamFamily Scheme E Θ) (n : ℕ)
    (x : FamilyState (E 0) n) (θ : Θ) : FamilyState (E P.profile.depth) n :=
  (runOn (fun l => P.steps l n) P.profile.depth (x,θ)).1

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
structure FixedInstance (P : ParamFamily Scheme E Θ) where
  parameter : Θ

def FixedInstance.eval {P : ParamFamily Scheme E Θ} (M : FixedInstance P)
    (n : ℕ) (x : FamilyState (E 0) n) := P.eval n x M.parameter

/- Paper: Definition 1 "Architecture profile and instance" (Section 1.1). -/
theorem fixed_instance_parameters {P : ParamFamily Scheme E Θ} (M : FixedInstance P)
    (n l : ℕ) (x : FamilyState (E 0) n) :
    (runOn (fun k => P.steps k n) l (x,M.parameter)).2 = M.parameter :=
  runOn_param _ _ _
end FixedProfile

section FiniteDepth
variable {X : ℕ → Type*} {Θ : Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Only the steps actually used by this finite computation require C¹. -/
theorem contDiffOn_run_finite (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (L : ℕ) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l)) :
    ContDiffOn ℝ 1 (runOn f L) (runDomain f U L) := by
  induction L with
  | zero => exact contDiff_id.contDiffOn
  | succ l ih =>
    exact (contDiffOn_jointStep f U l (hf l (by omega))).comp_inter
      (ih (fun k hk => hf k (by omega)))

theorem continuousOn_run_finite (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (L : ℕ) (hf : ∀ l < L, ContinuousOn (f l) (U l)) :
    ContinuousOn (runOn f L) (runDomain f U L) := by
  induction L with
  | zero => exact continuous_id.continuousOn
  | succ l ih =>
    have hj : ContinuousOn (jointStep f l) (U l) :=
      (hf l (by omega)).prodMk continuous_snd.continuousOn
    exact hj.comp ((ih (fun k hk => hf k (by omega))).mono inter_subset_left) inter_subset_right

theorem isOpen_runDomain_finite (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ))
    (L : ℕ) (ho : ∀ l < L, IsOpen (U l))
    (hf : ∀ l < L, ContinuousOn (f l) (U l)) :
    IsOpen (runDomain f U L) := by
  induction L with
  | zero => exact isOpen_univ
  | succ l ih =>
    exact (continuousOn_run_finite f U l (fun k hk => hf k (by omega))).isOpen_inter_preimage
      (ih (fun k hk => ho k (by omega)) (fun k hk => hf k (by omega))) (ho l (by omega))
end FiniteDepth

end
end LTIntRelease.LTabs.A01
