/- Definitions of Section 8.10 of the paper. The statements are in `Section10.lean`. -/
import LTIntRelease.Chapter05.Section07
import LTIntRelease.Chapter06.Section08
import LTIntRelease.Chapter08.Section03
import LTIntRelease.Chapter08.Section09
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Ch6 Support Filter Topology MeasureTheory
noncomputable section
universe u v w

/-! ### Proposition 782. Direct contract for a mosaic -/

section Mosaic
variable {X : Type u} [Fintype X] [DecidableEq X] {Block : Type u} [Fintype Block]
  {V : Block → Type v} [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)]
  {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `J^h`: the representation assembled from the blocks `J_e(x_e^J(h))`; `src h e` is the natural
source `x_e^J(h)`. The residual `R^h` is `Assembly.residual` with the sources `x_e^R(h)`. -/
def mosaicRecord (A : Assembly X Block) (src : A.Idx → Block → X)
    (T : JointState X C (PiLp 2 V) W) (h : A.Idx) : PiLp 2 V :=
  (WithLp.equiv 2 _).symm (fun e => T.J (src h e) e)

/-- The deviation of the actual full response of the mosaic `h` from the response of its natural
support `y(h)`. -/
def mosaicDeviation (A : Assembly X Block) (src : A.Idx → Block → X)
    (T : JointState X C (PiLp 2 V) W) (h : A.Idx) : ℝ :=
  T.ctxNorm (T.G (mosaicRecord A src T h) (A.residual T h) - T.Y (A.donor h))

/-- The pairwise contract of the full action on the actual full pairs of the mosaics, with the
constants `LJ`, `LR` and the jumps `j_h`. -/
structure MosaicContract (A : Assembly X Block) (src : A.Idx → Block → X)
    (T : JointState X C (PiLp 2 V) W) (LJ LR : ℝ) (j : A.Idx → ℝ) : Prop where
  LJ_nonneg : 0 ≤ LJ
  LR_nonneg : 0 ≤ LR
  jump_nonneg : ∀ h, 0 ≤ j h
  contract : ∀ h, mosaicDeviation A src T h ≤
    LJ * ‖mosaicRecord A src T h - T.J (A.donor h)‖ +
      LR * ‖A.residual T h - T.R (A.donor h)‖ + j h

/-- `M_J = (Σ_h μ_h ‖J^h - J(y(h))‖²)^{1/2}`. -/
def recordDeviation (A : Assembly X Block) (src : A.Idx → Block → X)
    (T : JointState X C (PiLp 2 V) W) : ℝ :=
  Real.sqrt (∑ h, A.weight h * ‖mosaicRecord A src T h - T.J (A.donor h)‖ ^ 2)

end Mosaic

/-- Softmax gives a law with positive probabilities. -/
theorem softmax_isLaw {A : Type u} [Fintype A] [Nonempty A] (l : A → ℝ) :
    IsLaw (softmax l) ∧ ∀ a, 0 < softmax l a := by
  have hs : 0 < ∑ b, Real.exp (l b) := sum_pos (fun b _ => Real.exp_pos _) univ_nonempty
  refine ⟨⟨fun a => (div_pos (Real.exp_pos _) hs).le, ?_⟩, fun a => div_pos (Real.exp_pos _) hs⟩
  unfold softmax
  rw [← sum_div, div_self hs.ne']

/-! ### Theorem 783. General quantitative bound of the functional error -/

/-- The Euclidean norm of a finite vector. -/
def euclidNorm {B : Type u} [Fintype B] (v : B → ℝ) : ℝ := Real.sqrt (∑ a, v a ^ 2)

/-- `‖q - p‖`: the Euclidean distance of two laws. -/
def lawDist {B : Type u} [Fintype B] (q p : B → ℝ) : ℝ := euclidNorm (fun a => q a - p a)

/-- A group of actually executed comparable probabilistic observations with natural supports. The
supports are chosen before the predictions are examined, and their total weights are at most `c`
times the natural weights. -/
structure ComparableGroup where
  /-- the natural rows, their weights, target laws and natural responses. -/
  Natural : Type u
  [naturalFintype : Fintype Natural]
  [naturalDecidable : DecidableEq Natural]
  Outcome : Natural → Type u
  [outcomeFintype : ∀ n, Fintype (Outcome n)]
  w : Natural → ℝ
  w_nonneg : ∀ n, 0 ≤ w n
  P : ∀ n, Outcome n → ℝ
  Q : ∀ n, Outcome n → ℝ
  law_P : ∀ n, IsLaw (P n)
  law_Q : ∀ n, IsLaw (Q n)
  dominated : ∀ n, Dominated (P n) (Q n)
  /-- the executed observations, their weights `ω_h`, supports `n(h)`, responses and targets. -/
  Hist : Type u
  [histFintype : Fintype Hist]
  ω : Hist → ℝ
  ω_nonneg : ∀ h, 0 ≤ ω h
  support : Hist → Natural
  q : ∀ h, Outcome (support h) → ℝ
  p : ∀ h, Outcome (support h) → ℝ
  law_q : ∀ h, IsLaw (q h)
  law_p : ∀ h, IsLaw (p h)
  c : ℝ
  c_nonneg : 0 ≤ c
  cover : ∀ n, ∑ h ∈ univ.filter (fun h => support h = n), ω h ≤ c * w n

attribute [instance] ComparableGroup.naturalFintype ComparableGroup.naturalDecidable
  ComparableGroup.outcomeFintype ComparableGroup.histFintype

namespace ComparableGroup
variable (Γ : ComparableGroup.{u})

/-- `L_N`: the natural excess of risk of the group. -/
def risk : ℝ := ∑ n, Γ.w n * finiteKL (Γ.P n) (Γ.Q n)

/-- `D^raw = Σ_h ω_h ‖q_h - p_h‖²`. -/
def rawDefect : ℝ := ∑ h, Γ.ω h * lawDist (Γ.q h) (Γ.p h) ^ 2

/-- `D_N`: the squared error of the natural responses. -/
def naturalDefect : ℝ := ∑ n, Γ.w n * lawDist (Γ.Q n) (Γ.P n) ^ 2

/-- `‖q_h - q_{n(h)}‖`: the difference of the full responses. -/
def responseGap (h : Γ.Hist) : ℝ := lawDist (Γ.q h) (Γ.Q (Γ.support h))

/-- `s_h = ‖p_h - p_{n(h)}‖`: the difference of the independent targets. -/
def targetGap (h : Γ.Hist) : ℝ := lawDist (Γ.p h) (Γ.P (Γ.support h))

/-- A naturally covered group: the mixed complete states coincide with natural states with the
same target. -/
def NaturallyCovered : Prop :=
  ∀ h, Γ.q h = Γ.Q (Γ.support h) ∧ Γ.p h = Γ.P (Γ.support h)

end ComparableGroup

/-! ### Proposition 784. Summary bound by groups of the catalog -/

/-- A contrastively covered group: the trials of a common affine reading (Theorems 524, 525) with
the same target law as their natural supports, whose total weights are at most `c` times the
natural weights. -/
def contrastGroup (T : AffineTables.{u}) (c : ℝ) (hc : 0 ≤ c)
    (hcover : ∀ x, ∑ h ∈ univ.filter (fun h => T.base h = x), T.μ h ≤ c * T.w x) :
    ComparableGroup.{u} where
  Natural := T.Row
  Outcome _ := T.A
  w := T.w
  w_nonneg x := (T.w_pos x).le
  P := T.p
  Q x := softmax (T.logits (T.a x))
  law_P x := ⟨T.p_nonneg x, T.p_sum x⟩
  law_Q _ := (softmax_isLaw _).1
  dominated _ a h := absurd h ((softmax_isLaw _).2 a).ne'
  Hist := T.Hist
  ω := T.μ
  ω_nonneg := T.μ_nonneg
  support := T.base
  q h := softmax (T.logits (T.aH h))
  p h := T.p (T.base h)
  law_q _ := (softmax_isLaw _).1
  law_p h := ⟨T.p_nonneg _, T.p_sum _⟩
  c := c
  c_nonneg := hc
  cover := hcover

/-- Comparisons of actual full responses with the natural responses of donors. `I` is the set of
the trials with the weights `weight` and the donors `donor`, `act h` is the actual full response
of the trial `h` over the contexts, `P y` is the target of the donor `y`. All responses are
probabilistic laws. -/
structure ResponseComparisons {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Type u} [Fintype A]
    (T : JointState X C V (EuclideanSpace ℝ A)) (I : Type u) [Fintype I] (weight : I → ℝ)
    (donor : I → X) where
  weight_nonneg : ∀ h, 0 ≤ weight h
  act : I → C → EuclideanSpace ℝ A
  act_law : ∀ h c, IsLaw (fun a => act h c a)
  P : X → C → A → ℝ
  P_law : ∀ x c, IsLaw (P x c)
  Y_law : ∀ x c, IsLaw (fun a => T.Y x c a)
  dominated : ∀ x c, Dominated (P x c) (fun a => T.Y x c a)
  c : ℝ
  c_nonneg : 0 ≤ c
  cover : ∀ x, ∑ h ∈ univ.filter (fun h => donor h = x), weight h ≤ c * T.μ x

/-- The covering of the donors gives the covering of the pairs of a donor and a context. -/
theorem response_cover {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C]
    {I : Type u} [Fintype I] (weight : I → ℝ) (donor : I → X) (μ : X → ℝ) (ν : C → ℝ) (c : ℝ)
    (hν : ∀ c', 0 ≤ ν c')
    (h : ∀ x, ∑ h ∈ univ.filter (fun h => donor h = x), weight h ≤ c * μ x) (n : X × C) :
    open Classical in
    ∑ k ∈ univ.filter (fun k : I × C => (donor k.1, k.2) = n), weight k.1 * ν k.2 ≤
      c * (μ n.1 * ν n.2) := by
  classical
  obtain ⟨x, c'⟩ := n
  have h1 : ∑ k ∈ univ.filter (fun k : I × C => (donor k.1, k.2) = (x, c')),
      weight k.1 * ν k.2 = (∑ i ∈ univ.filter (fun i => donor i = x), weight i) * ν c' := by
    rw [sum_filter, Fintype.sum_prod_type, sum_mul, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : donor i = x
    · simp [hi, Prod.ext_iff]
    · simp [hi, Prod.ext_iff]
  rw [h1]
  calc _ ≤ c * μ x * ν c' := mul_le_mul_of_nonneg_right (h x) (hν c')
    _ = c * (μ x * ν c') := by ring

open Classical in
/-- The group of the comparisons of the full responses: one row for each trial and context. -/
def ResponseComparisons.group {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Type u} [Fintype A]
    {T : JointState X C V (EuclideanSpace ℝ A)} {I : Type u} [Fintype I] {weight : I → ℝ}
    {donor : I → X} (M : ResponseComparisons T I weight donor) : ComparableGroup.{u} where
  Natural := X × C
  Outcome _ := A
  w n := T.μ n.1 * T.ν n.2
  w_nonneg n := mul_nonneg (T.μ_pos _).le (T.ν_pos _).le
  P n := M.P n.1 n.2
  Q n := fun a => T.Y n.1 n.2 a
  law_P n := M.P_law _ _
  law_Q n := M.Y_law _ _
  dominated n := M.dominated _ _
  Hist := I × C
  ω k := weight k.1 * T.ν k.2
  ω_nonneg k := mul_nonneg (M.weight_nonneg _) (T.ν_pos _).le
  support k := (donor k.1, k.2)
  q k := fun a => M.act k.1 k.2 a
  p k := M.P (donor k.1) k.2
  law_q k := M.act_law _ _
  law_p k := M.P_law _ _
  c := M.c
  c_nonneg := M.c_nonneg
  cover := response_cover weight donor T.μ T.ν M.c (fun c' => (T.ν_pos c').le) M.cover

/-- A group `i ∈ E` with a price: the actual comparisons `G(J(y), R(x))` of the consistent donors
under the measure of pairs `λ`; the price covers the whole actual composition. -/
structure PriceGroup where
  X : Type u
  [xFintype : Fintype X]
  [xDecidable : DecidableEq X]
  C : Type u
  [cFintype : Fintype C]
  V : Type v
  [vNormed : NormedAddCommGroup V]
  [vInner : InnerProductSpace ℝ V]
  A : Type u
  [aFintype : Fintype A]
  T : JointPrice X C V (EuclideanSpace ℝ A)
  lam : X → X → ℝ
  M : ResponseComparisons T.toJointState (X × X) (fun k => lam k.1 k.2) Prod.snd
  act_eq : ∀ k : X × X, M.act k = T.G (T.J k.2) (T.R k.1)
  pairwise : ∀ x y, 0 < lam x y →
    T.ctxNorm (T.G (T.J y) (T.R x) - T.G (T.J y) (T.R y)) ≤ T.LR * ‖T.R x - T.R y‖

attribute [instance] PriceGroup.xFintype PriceGroup.xDecidable PriceGroup.cFintype
  PriceGroup.vNormed PriceGroup.vInner PriceGroup.aFintype

/-- `√κ_i (K_i^exec - a_i) / (1 - α_i)`. -/
def PriceGroup.priceTerm (G : PriceGroup.{u, v}) : ℝ :=
  Real.sqrt (spectralConstant G.T.H G.lam) / (1 - G.T.H.α) * (G.T.cost - G.T.a)

/-- A group `i ∈ P` with physical coverage (Remark 728). The natural rows `x` carry the joint label
`cls x`, the formed group `a x` and the remainder `r x`; the common reader `F` returns the
complete probabilistic signature over at most `k` natural contexts with weights at least
`w_min`. In the trial `h` the group is taken from the natural row `d h` and the remainder from the
support `n h` of the same class; `E h` bounds the additional remainder of the actual response. -/
structure PhysicalGroup where
  X : Type u
  [xFintype : Fintype X]
  [xDecidable : DecidableEq X]
  Ctx : Type u
  [ctxFintype : Fintype Ctx]
  [ctxDecidable : DecidableEq Ctx]
  Out : Type u
  [outFintype : Fintype Out]
  Cls : Type u
  cls : X → Cls
  w : X → Ctx → ℝ
  k : ℕ
  card_le : Fintype.card Ctx ≤ k
  wmin : ℝ
  wmin_pos : 0 < wmin
  w_ge : ∀ x c, wmin ≤ w x c
  P : Cls → Ctx → Out → ℝ
  P_law : ∀ s c, IsLaw (P s c)
  Va : Type v
  [vaNormed : NormedAddCommGroup Va]
  Vr : Type v
  [vrNormed : NormedAddCommGroup Vr]
  a : X → Va
  r : X → Vr
  F : Va → Vr → EuclideanSpace ℝ (Ctx × Out)
  Q_law : ∀ x c, IsLaw (fun o => F (a x) (r x) (c, o))
  dominated : ∀ x c, Dominated (P (cls x) c) (fun o => F (a x) (r x) (c, o))
  /-- the inverse separation and the upper sensitivities on the allowed comparisons. -/
  allowed : X → X → Prop
  γ : ℝ
  γ_pos : 0 < γ
  La : ℝ
  La_nonneg : 0 ≤ La
  Lr : ℝ
  Lr_nonneg : 0 ≤ Lr
  δ : ℝ
  separation : ∀ x x', allowed x x' → γ * ‖a x - a x'‖ ≤ ‖F (a x) (r x) - F (a x') (r x)‖
  sensitivity_a : ∀ x x', allowed x x' → ∀ y, (y = x ∨ y = x') →
    ‖F (a x) (r y) - F (a x') (r y)‖ ≤ La * ‖a x - a x'‖
  sensitivity_r : ∀ x x', allowed x x' →
    ‖F (a x') (r x) - F (a x') (r x')‖ ≤ Lr * ‖r x - r x'‖
  remainder : ∀ x x', allowed x x' → ‖r x - r x'‖ ≤ δ
  /-- the trials. -/
  I : Type u
  [iFintype : Fintype I]
  weight : I → ℝ
  weight_nonneg : ∀ h, 0 ≤ weight h
  d : I → X
  n : I → X
  allowed_trial : ∀ h, allowed (d h) (n h)
  same_class : ∀ h, cls (d h) = cls (n h)
  act : I → EuclideanSpace ℝ (Ctx × Out)
  act_law : ∀ h c, IsLaw (fun o => act h (c, o))
  E : I → ℝ
  act_bound : ∀ h, ‖act h - F (a (d h)) (r (n h))‖ ≤ E h
  c : ℝ
  c_nonneg : 0 ≤ c
  cover : ∀ x c', ∑ h ∈ univ.filter (fun h => n h = x), weight h ≤ c * w x c'

attribute [instance] PhysicalGroup.xFintype PhysicalGroup.xDecidable PhysicalGroup.ctxFintype
  PhysicalGroup.ctxDecidable PhysicalGroup.outFintype PhysicalGroup.vaNormed
  PhysicalGroup.vrNormed PhysicalGroup.iFintype

namespace PhysicalGroup
variable (G : PhysicalGroup.{u, v})

/-- `P_s` as a vector: the complete signature of the class `s`. -/
def signature (s : G.Cls) : EuclideanSpace ℝ (G.Ctx × G.Out) :=
  (WithLp.equiv 2 _).symm (fun k => G.P s k.1 k.2)

/-- `L_Z`: the expected risk on the sample. -/
def sampleRisk : ℝ := ∑ x, ∑ c, G.w x c *
  finiteKL (G.P (G.cls x) c) (fun o => G.F (G.a x) (G.r x) (c, o))

/-- `B₀ = √(2k/w_min)`. -/
def B₀ : ℝ := Real.sqrt (2 * G.k / G.wmin)

/-- The bound `(2 B₀ √L_Z + L^r δ)/γ` of the distance of the formed groups of one class. -/
def groupRadius : ℝ := (2 * G.B₀ * Real.sqrt G.sampleRisk + G.Lr * G.δ) / G.γ

/-- The additional remainder `E_i` of the group. -/
def remainderTerm : ℝ :=
  Real.sqrt (∑ h, G.weight h * (G.La * G.groupRadius + G.E h) ^ 2)

open Classical in
/-- The rows of the physically covered group: one row for each trial and context. -/
def group : ComparableGroup.{u} where
  Natural := G.X × G.Ctx
  Outcome _ := G.Out
  w k := G.w k.1 k.2
  w_nonneg k := G.wmin_pos.le.trans (G.w_ge _ _)
  P k := G.P (G.cls k.1) k.2
  Q k := fun o => G.F (G.a k.1) (G.r k.1) (k.2, o)
  law_P k := G.P_law _ _
  law_Q k := G.Q_law _ _
  dominated k := G.dominated _ _
  Hist := G.I × G.Ctx
  ω k := G.weight k.1
  ω_nonneg k := G.weight_nonneg _
  support k := (G.n k.1, k.2)
  q k := fun o => G.act k.1 (k.2, o)
  p k := G.P (G.cls (G.n k.1)) k.2
  law_q k := G.act_law _ _
  law_p k := G.P_law _ _
  c := G.c
  c_nonneg := G.c_nonneg
  cover := by
    rintro ⟨x, c'⟩
    have h1 : ∑ k ∈ univ.filter (fun k : G.I × G.Ctx => (G.n k.1, k.2) = (x, c')),
        G.weight k.1 = ∑ i ∈ univ.filter (fun i => G.n i = x), G.weight i := by
      rw [sum_filter, Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : G.n i = x
      · simp [hi, Prod.ext_iff]
      · simp [hi, Prod.ext_iff]
    rw [h1]
    exact G.cover x c'

end PhysicalGroup

/-! ### Lemma 785. Chain estimate of the total variation -/

/-- The law of the texts of length `k` generated by the continuation kernel `p`. The symbols `S`
include the end of the text and the failure status, which are continued by themselves. -/
def generatedLaw {S : Type u} (p : List S → S → ℝ) : ∀ k, (Fin k → S) → ℝ
  | 0, _ => 1
  | k + 1, x => generatedLaw p k (Fin.init x) * p (List.ofFn (Fin.init x)) (x (Fin.last k))

/-- Splitting a text of length `n + 1` into its prefix of length `n` and its last symbol. -/
def chainSnocEquiv (S : Type u) (n : ℕ) : (Fin n → S) × S ≃ (Fin (n + 1) → S) where
  toFun x := Fin.snoc (α := fun _ => S) x.1 x.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv x := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv y := by simp [Fin.snoc_init_self]

/-! ### Theorem 787. Exact discrete functional factor at a nonzero error -/

/-- The observable quadratic error of a row. -/
def FunctionalStatus.quadratic {B : Type u} [Fintype B] : FunctionalStatus B → ℝ
  | .compared q p _ _ => ∑ a, (q a - p a) ^ 2
  | _ => 0

/-- The actual response of a compared row. -/
def FunctionalStatus.response {B : Type u} [Fintype B] : FunctionalStatus B → B → ℝ
  | .compared q _ _ _ => q
  | _ => 0

/-- The status shows that the row is absent or uncertified. -/
def FunctionalStatus.Uncertified {B : Type u} [Fintype B] (s : FunctionalStatus B) : Prop :=
  s = .failed ∨ s = .unverified

/-- An upper estimate of the functional defect. The rows of a history with an absent or an
unchecked mandatory link are accounted for once, with the weight `μ_h` of the history (the rule of
Remark 786). Each of the other rows either belongs to one of the disjoint groups with a proved
bound of the quadratic error or is accounted for with its whole weight. -/
structure UpperEstimate {C : TrialCatalog.{u}} (F : FunctionalReading C) where
  /-- the histories with a mandatory link whose presence has not been checked. -/
  linkUnknown : Set C.History
  Group : Type u
  [groupFintype : Fintype Group]
  [groupDecidable : DecidableEq Group]
  group : C.Index → Option Group
  /-- a failed or an unverified row does not belong to a group. -/
  verified : ∀ i g, group i = some g → ¬ (F.status i).Uncertified
  bound : Group → ℝ
  proved : ∀ g, ∑ i ∈ univ.filter (fun i => group i = some g),
    C.weight i * (F.status i).quadratic ≤ bound g

attribute [instance] UpperEstimate.groupFintype UpperEstimate.groupDecidable

namespace UpperEstimate
variable {C : TrialCatalog.{u}} {F : FunctionalReading C} (B : UpperEstimate F)

/-- The histories accounted for as a whole. -/
def whole : Set C.History := F.linkAbsent ∪ B.linkUnknown

open Classical in
/-- `ℰ`: the sum of the normalized upper bounds. The quadratic bound of a group is divided by two
and truncated by the full mass of the group. -/
def value : ℝ :=
  ∑ h ∈ univ.filter (fun h => h ∈ B.whole), C.μ h +
    ∑ g, min (B.bound g / 2)
      (∑ i ∈ univ.filter (fun i => i.1 ∉ B.whole ∧ B.group i = some g), C.weight i) +
    ∑ i ∈ univ.filter (fun i => i.1 ∉ B.whole ∧ B.group i = none), C.weight i

end UpperEstimate

/-- `d_B(P,Q)`: the normalized distance of two tables of laws on a block of rows. -/
def blockDist {C : TrialCatalog.{u}} (F : FunctionalReading C) (rows : Finset C.Index)
    (P Q : ∀ i, F.Outcome i → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ rows, C.weight i / (∑ k ∈ rows, C.weight k) *
    ((∑ a, (P i a - Q i a) ^ 2) / 2))

/-- The sufficient blocks of observations and the mandatory rows. `sig b s` is the independently
specified signature of the discrete class `s` on the block `b`, `truth b` is the correct class.
`check i` is the status check that certifies the mandatory row `i`; without a separate check
`check i = i`. `γ` bounds the pairwise distances of the signatures from below and `wmin` bounds from
below the masses of the blocks and the weights of the checks. -/
structure SufficientBlocks {C : TrialCatalog.{u}} (F : FunctionalReading C) where
  Block : Type u
  rows : Block → Finset C.Index
  Cls : Block → Type u
  sig : ∀ b, Cls b → ∀ i, F.Outcome i → ℝ
  truth : ∀ b, Cls b
  target : ∀ b, ∀ i ∈ rows b, ∀ q p hq hp, F.status i = .compared q p hq hp → p = sig b (truth b) i
  observation : ∀ b, ∀ i ∈ rows b, F.status i ≠ .correctUndefined
  mandatory : Finset C.Index
  rows_mandatory : ∀ b, rows b ⊆ mandatory
  check : C.Index → C.Index
  check_history : ∀ i ∈ mandatory, (check i).1 = i.1
  certifies : ∀ i ∈ mandatory, (F.status i).Uncertified → (F.status (check i)).Uncertified
  γ : ℝ
  γ_pos : 0 < γ
  separated : ∀ b s s', s ≠ s' → γ ≤ blockDist F (rows b) (sig b s) (sig b s')
  wmin : ℝ
  wmin_pos : 0 < wmin
  block_mass : ∀ b, wmin ≤ ∑ i ∈ rows b, C.weight i
  check_mass : ∀ i ∈ mandatory, wmin ≤ C.weight (check i)

namespace SufficientBlocks
variable {C : TrialCatalog.{u}} {F : FunctionalReading C} (B : SufficientBlocks F)

/-- The distance of the actual responses on the block `b` to the signature of the class `s`. -/
def distTo (b : B.Block) (s : B.Cls b) : ℝ :=
  blockDist F (B.rows b) (fun i => (F.status i).response) (B.sig b s)

/-- The class `s` is identified by the actual responses on the block `b`: its signature is closer
than half the minimal gap. -/
def Identifies (b : B.Block) (s : B.Cls b) : Prop := B.distTo b s < B.γ / 2

end SufficientBlocks

/-- The conditions of item 3 of Theorem 787. The states of `S` are labeled by the classes that the
sufficient blocks identify. -/
structure CatalogSufficient {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (B : SufficientBlocks F) (S : ActionSystem.{v, w}) : Prop where
  /-- the causal conditions: the signature is determined by the observations in the declared
  contexts, the label is recovered from the signature, and the observations agree with it. -/
  signature_contextual : ∀ i (z z' : S.State i), ActionSystem.ContextEquivalent z z' →
    S.signature i z = S.signature i z'
  recovered : ∀ i (z z' : S.State i), S.signature i z = S.signature i z' →
    S.target i z = S.target i z'
  observed : ∀ i (z : S.State i), S.obsAct i z = S.obsExt i (S.target i z)
  /-- correct definiteness. -/
  definite : ∀ {i j} (g : S.Gen i j) z o, S.act g z o →
    (o = none ↔ S.ext g (S.target i z) = none)
  /-- each normal execution has a sufficient block whose correct class is the value of the external
  operation; the label of the reached state is the class that the block identifies. -/
  sufficient : ∀ {i j} (g : S.Gen i j) z z', S.act g z (some z') →
    ∃ (b : B.Block) (ι : S.Cls j → B.Cls b), Function.Injective ι ∧
      (∀ s', S.ext g (S.target i z) = some s' → B.truth b = ι s') ∧
      ∀ s, B.Identifies b s → s = ι (S.target j z')
  /-- an actual lift from each representative. -/
  lift : ∀ {i j} (g : S.Gen i j) z, ∃ o, S.act g z o

end
end LTIntRelease.LTInt.Ch8
