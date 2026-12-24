/- Chapter 7, Section 7.2 of the paper: "Actual reading and the invariant carrier". The statements in the order of the
paper. -/
import LTIntRelease.Chapter06.Section06
import LTIntRelease.Chapter06.Section08
import LTIntRelease.Chapter07.Core.SemanticInterface
import LTIntRelease.Chapter07.Section02.Lemmas
import LTIntRelease.Chapter07.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset
open Ch4 (eqRel IsCarrier factorAlgebra)
noncomputable section
universe u v w z

/-! ### Lemma 685. Replay on the complete marked boundary -/

/-- Lemma 685 (Replay on the complete marked boundary).

The original trace is the computation with the arguments `u₀`, natural for `M₀ = ∅` and modified by the values `w₀` at
the ports `M₀` otherwise. The replay writes the values of this trace onto the ports `M` of the boundary; its arguments
are `u`. The set `S` consists of the ports whose computation passes through the boundary: such a port is marked, or it
is not modified and is either an initial port with the same argument or an event all of whose inputs belong to `S`.
The answer, including the answers to dependent queries, is read from the ports of `S`. -/
theorem replay_on_the_complete_marked_boundary {n : ℕ} {V : Fin n → Type v} (G : Ch6.EventGraph n V)
    (M M₀ : Finset (Fin n)) (w₀ u₀ u : ∀ k, V k) (S : Set (Fin n))
    (hS : ∀ k ∈ S, k ∈ M ∨ k ∉ M₀ ∧
      (k ∈ G.initial ∧ u k = u₀ k ∨ k ∉ G.initial ∧ ∀ j ∈ G.parents k, j ∈ S)) :
    (∀ k ∈ S, runWith G M (runWith G M₀ w₀ u₀) u k = runWith G M₀ w₀ u₀ k) ∧
    ∀ k, runWith G ∅ w₀ u₀ k = G.eval u₀ k := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · induction k using port_induction with
    | h k ih =>
      intro hk
      by_cases hM : k ∈ M
      · exact runWith_marked G M _ u hM
      · obtain h | ⟨h0, ⟨hi, hu⟩ | ⟨hi, hp⟩⟩ := hS k hk
        · exact absurd h hM
        · rw [runWith_initial G M _ u hM hi, runWith_initial G M₀ _ u₀ h0 hi, hu]
        · rw [runWith_event G M _ u hM hi, runWith_event G M₀ _ u₀ h0 hi]
          exact G.op_local k _ _ fun j hj => ih j (G.parents_lt k j hj) (hp j hj)
  · induction k using port_induction with
    | h k ih =>
      have h0 : k ∉ (∅ : Finset (Fin n)) := not_mem_empty k
      by_cases hi : k ∈ G.initial
      · rw [runWith_initial G ∅ _ u₀ h0 hi, G.eval_initial u₀ hi]
      · rw [runWith_event G ∅ _ u₀ h0 hi, G.eval_event u₀ hi]
        exact G.op_local k _ _ fun j hj => ih j (G.parents_lt k j hj)

/-! ### Proposition 690. Transfer of a donor record -/

open Classical in
/-- Proposition 690 (Transfer of a donor record).

Item 1 has the conditions of Corollary 627 (`cn = √(n - 1)`). In items 2--6 `T` is the price of Definition 650, `x` is
the recipient, `y` the donor, `T.swapError x y` the deviation from the natural answer of the donor. In item 4 `f y` is
the target of the external class of the donor. Item 5 for `α > 0` has the conditions of Theorem 661. -/
theorem transfer_of_a_donor_record {X C I : Type u} [Fintype X] [Fintype C] [Fintype I]
    {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : Ch6.PortPrice X C I K W) :
    -- 1. the class means
    (∀ {S₀ : Type u} [Fintype S₀] {D : Ch6.Contrasts X C S₀} {n : ℕ} {V : Fin n → Type v}
      [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)] {G : Ch6.EventGraph n V}
      (B : Ch6.EarlyBoundary D G) (O : Finset (Fin n)) (f : S₀ → C → PiLp 2 (fun k : O => V k)) {κ cn ε : ℝ},
      D.FormedFromValue (B.groupResponse O) κ → cn = Real.sqrt ((Fintype.card S₀ : ℝ) - 1) →
      ε = D.tnorm (D.natural (B.groupResponse O) - D.target f) →
      D.swapError (B.groupResponse O) f ≤ Real.sqrt (κ ^ 2 + (cn * κ + ε) ^ 2)) ∧
    -- 2. and 3. a fixed compatible pair
    (∀ x y, T.Compatible x y →
      T.swapError x y ≤ ∑ i, T.LR i * ‖T.R i x - T.R i y‖ ∧
      T.swapError x y ≤ Real.sqrt ((T.μ x)⁻¹ + (T.μ y)⁻¹) * T.B) ∧
    -- 4. independent rows of the full admissible product
    ((∀ x y, T.Compatible x y) →
      Real.sqrt (∑ x, ∑ y, T.μ x * T.μ y * T.swapError x y ^ 2) ≤ Real.sqrt 2 * T.B ∧
      ∀ f : X → C → W,
        Real.sqrt (∑ x, ∑ y, T.μ x * T.μ y * T.ctxNorm (T.G (T.records y) (T.residuals x) - f y) ^ 2) ≤
          Real.sqrt 2 * T.B + Real.sqrt (∑ y, T.μ y * T.ctxNorm (T.Y y - f y) ^ 2)) ∧
    -- 5. the participation
    ((∀ {O : Type w} [Fintype O] (T' : Ch6.PortPrice X C I K (EuclideanSpace ℝ O)), T'.Independent → 0 < T'.a →
        ∀ (P : Ch6.CostProblem.{z}) (θ : P.Config), P.AttainsMinimum θ → P.cost θ = T'.cost →
        ∀ table : P.Functions → X → C → EuclideanSpace ℝ O, table (P.preserved θ) = T'.Y →
        ∀ (T₀ : C → O → ℝ) (A : C → Matrix O (Fin T'.r) ℝ), ∑ c, T'.ν c • A c = 0 →
        (∀ x c o, table (P.preserved θ) x c o = T₀ c o + (A c).mulVec (fun j => T'.H.h j x) o) →
        ∀ (record : P.Config → X → Fin T'.r → ℝ) (reader : P.Config → Matrix (C × O) (Fin T'.r) ℝ),
        0 < T'.H.α →
        (∃ τ : ℝ, 0 < τ ∧ τ ^ 2 * T'.r < T'.a ^ 2 * ((T'.H.α)⁻¹ ^ 2 - 1) ∧
          ∃ φ, P.Competitor θ φ ∧
            (∀ x, record φ x = (Ch6.recordMatrix (Ch6.assembled T'.ν A) τ).mulVec (fun j => T'.H.h j x)) ∧
            reader φ = Ch6.recordReader (Ch6.assembled T'.ν A) τ ∧
            P.cost φ ≤ Real.sqrt (∑ x, T'.μ x * ∑ j, record φ x j ^ 2)) →
        0 < T'.participation) ∧
      (T.Independent → 0 < T.a → T.H.α = 0 → T.participation = T.a)) ∧
    -- 6. exactness at the cost minimum
    ∀ (P : Ch6.CostProblem.{z}) (θ : P.Config), T.Independent → P.AttainsMinimum θ → P.cost θ = T.cost →
      (∀ η : ℝ, 0 < η → ∃ φ, P.Competitor θ φ ∧ P.cost φ ≤ T.a + η) →
      T.a ≤ T.b + T.H.α * T.B ∧ T.cost = T.b + T.B ∧ T.H.α < 1 ∧ T.B = 0 ∧ T.cost = T.a ∧
        ∀ x y, T.Compatible x y → T.G (T.records y) (T.residuals x) = T.Y y := by
  refine ⟨?_, fun x y h => ?_, fun h => ?_, ⟨?_, fun hT ha hα => ?_⟩, fun P θ hT hθ hc hcomp => ?_⟩
  · intro S₀ _ D n V _ _ G B O f κ cn ε hκ hc hε
    exact (Ch6.formation_from_value B O f rfl hκ hc hε).1.2.2.2
  · have h1 := (Ch6.natural_donor_comparison T).1 x y h
    exact ⟨h1.1, h1.1.trans h1.2⟩
  · have h1 := (Ch6.natural_donor_comparison T).2.1 h
    refine ⟨h1, fun f => ?_⟩
    have hμ : ∀ p : X × X, 0 ≤ T.μ p.1 * T.μ p.2 := fun p => mul_nonneg (T.μ_pos _).le (T.μ_pos _).le
    have hsum : ∀ F : X → X → ℝ, ∑ p : X × X, T.μ p.1 * T.μ p.2 * F p.1 p.2 ^ 2 =
        ∑ x, ∑ y, T.μ x * T.μ y * F x y ^ 2 := fun F =>
      Fintype.sum_prod_type fun p : X × X => T.μ p.1 * T.μ p.2 * F p.1 p.2 ^ 2
    have h2 := weighted_triangle (univ : Finset (X × X)) (fun p => T.μ p.1 * T.μ p.2)
      (fun p => T.ctxNorm (T.G (T.records p.2) (T.residuals p.1) - f p.2)) (fun p => T.swapError p.1 p.2)
      (fun p => T.ctxNorm (T.Y p.2 - f p.2)) (fun p _ => hμ p) fun p _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (Ch6.price_ctxNorm_triangle T.toPortState _ (T.Y p.2) _) 2) (hμ p)
    rw [hsum fun x y => T.ctxNorm (T.G (T.records y) (T.residuals x) - f y), hsum fun x y => T.swapError x y,
      hsum fun _ y => T.ctxNorm (T.Y y - f y)] at h2
    have h3 : ∑ x, ∑ y, T.μ x * T.μ y * T.ctxNorm (T.Y y - f y) ^ 2 =
        ∑ y, T.μ y * T.ctxNorm (T.Y y - f y) ^ 2 := by
      have h4 : ∀ x, ∑ y, T.μ x * T.μ y * T.ctxNorm (T.Y y - f y) ^ 2 =
          T.μ x * ∑ y, T.μ y * T.ctxNorm (T.Y y - f y) ^ 2 := fun x => by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => mul_assoc _ _ _
      rw [sum_congr rfl fun x _ => h4 x, ← sum_mul, T.μ_sum, one_mul]
    rw [h3] at h2
    exact h2.trans (add_le_add_right h1 _)
  · intro O _ T' hT ha P θ hθ hc table ht T₀ A hA hY record reader hα hinst
    exact (Ch6.sufficient_reserve T' hT ha P θ hθ hc table ht T₀ A hA hY record reader).2.1 hα hinst
  · have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
    have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
    have h1 := (Ch6.price_estimates T hT).1
    rw [hα, zero_mul] at h1
    have h0 : Ch6.tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) = 0 := le_antisymm h1 (Real.sqrt_nonneg _)
    have h2 := Ch6.price_participation_neg T.toPortState ha
    rw [h0, sub_zero] at h2
    refine le_antisymm ?_ h2
    have h3 := Ch6.price_tableInner_le T.μ T.ν hμ hν ((-1 : ℝ) • T.H.Q T.ν T.Y) (T.H.Q T.ν T.Yneg)
    rw [h0, mul_zero, Ch6.price_tableInner_smul_left] at h3
    have h4 : Ch6.tableInner T.μ T.ν (T.H.Q T.ν T.Y) (T.H.Q T.ν T.Y) = T.a ^ 2 :=
      Ch6.price_tableInner_self T.μ T.ν hμ hν _
    unfold Ch6.PortState.participation
    rw [Ch6.price_tableInner_smul_left, Ch6.price_tableInner_sub_right, h4, ← div_eq_inv_mul, div_le_iff₀ ha]
    nlinarith
  · obtain ⟨h1, h2, h3⟩ := Ch6.exact_substitution_at_minimum T hT P θ hθ hc hcomp
    exact ⟨(Ch6.price_estimates T hT).2, rfl, (Ch6.alpha_lt_one T.H).2, h2, h1, h3⟩

/-! ### Proposition 692. Correspondence of classes and actual responses -/

/-- Proposition 692 (Correspondence of classes and actual responses).

In items 1 and 2 `R` is the reading at the complete boundary, `Y = G(R)` the column of responses, `P` the external
signature and `unit x` the external semantic unit of `x`; exactness is `Y = P`. In item 3 `T k` is a bijective change
of coordinates of the port `k`; the computations may be natural or modified. In item 4 `t` runs over the declared
compatible tuples, `cls t` is the tuple of classes of the arguments, and the informational sufficiency of the input is
`πin (z t) = cls t`. In item 5 `D_H` is `recordMap H Z`. In item 6 the removal replaces the state `Z_i(x)` of every
port by `z₀ + R_i(x)`. -/
theorem correspondence_of_classes_and_responses {D : Type u} {Reading Sig Un : Type*} (R : D → Reading)
    (G : Reading → Sig) (Y : D → Sig) (hY : ∀ x, Y x = G (R x)) (P : D → Sig) (unit : D → Un)
    (hunit : ∀ x y, unit x = unit y ↔ P x = P y) :
    -- 1. the distinctions of `P` are preserved in `R`
    ((∀ x, Y x = P x) → eqRel R ≤ eqRel P) ∧
    -- 2. the classes of responses and the covered units
    ((∀ x, Y x = P x) → ∃! β : Set.range Y ≃ Set.range unit, ∀ x, (β ⟨Y x, x, rfl⟩ : Un) = unit x) ∧
    -- 3. a consistent change of coordinates
    (∀ {n : ℕ} {V V' : Fin n → Type v} (N : Ch6.EventGraph n V) (T : ∀ k, V k ≃ V' k) (M : Finset (Fin n))
      (w u w' u' : ∀ k, V k),
      (∀ k, runWith (changeCoordinates N T) M (fun k => T k (w k)) (fun k => T k (u k)) k =
        T k (runWith N M w u k)) ∧
      ∀ O : Set (Fin n), (∀ k ∈ O, runWith (changeCoordinates N T) M (fun k => T k (w k)) (fun k => T k (u k)) k =
          runWith (changeCoordinates N T) M (fun k => T k (w' k)) (fun k => T k (u' k)) k) ↔
        ∀ k ∈ O, runWith N M w u k = runWith N M w' u' k) ∧
    -- 4. the behavioral realization of a partial constructor
    (∀ {Tup In Out Arg Cls Ctx Val : Type*} (z : Tup → In) (F : In → Option Out) (cls : Tup → Arg) (πin : In → Arg)
      (f : Arg → Option Cls) (respM : Ctx → Out → Val) (obs : Ctx → Cls → Val), (∀ t, πin (z t) = cls t) →
      (∀ c c', (∀ d, obs d c = obs d c') → c = c') →
      (Realizes z F πin f respM obs ↔ (∀ t, (F (z t)).isSome ↔ (f (cls t)).isSome) ∧
        ∀ t o c, F (z t) = some o → f (cls t) = some c → ∀ d, respM d o = obs d c)) ∧
    -- 5. the distinctions of `h` in the projection of the record
    (∀ {X S₀ : Type u} [Fintype X] {μ : X → ℝ} {S : X → S₀} {r : ℕ} (H : Ch6.SemanticSpace μ S r) {V : Type v}
      [AddCommGroup V] [Module ℝ V] (Z : X → V),
      (∀ x y, H.proj Z x - H.proj Z y = recordMap H Z fun j => H.h j x - H.h j y) ∧
      ((∀ x y, H.proj Z x = H.proj Z y → ∀ j, H.h j x = H.h j y) ↔
        ∀ x y, recordMap H Z (fun j => H.h j x - H.h j y) = 0 → (fun j => H.h j x - H.h j y) = 0)) ∧
    -- 6. a positive removal contrast
    ∀ {X C I : Type u} [Fintype X] [Fintype C] [Fintype I] {K : I → Type v} [∀ i, NormedAddCommGroup (K i)]
      [∀ i, InnerProductSpace ℝ (K i)] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (T : Ch6.PortState X C I K W), 0 < T.participation → ∃ x i, T.Z i x ≠ T.z₀ i + T.R i x := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    show P a = P b
    rw [← h, ← h, hY, hY, show R a = R b from hab]
  · exact Ch4.coincide_unique Y unit fun a b => by rw [h, h, hunit]
  · intro n V V' N T M w u w' u'
    refine ⟨runWith_changeCoordinates N M w u T, fun O => forall₂_congr fun k _ => ?_⟩
    rw [runWith_changeCoordinates, runWith_changeCoordinates]
    exact (T k).injective.eq_iff
  · intro Tup In Out Arg Cls Ctx Val z F cls πin f respM obs hin hsep
    constructor
    · rintro ⟨πout, h1, h2, h3⟩
      refine ⟨fun t => ?_, fun t o c ho hc d => ?_⟩
      · rw [← hin]
        rcases hF : F (z t) with _ | o
        · rw [h3 t hF]
          exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩
        · rw [h2 t o hF]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
      · have h4 := h2 t o ho
        rw [hin, hc] at h4
        rw [Option.some.inj h4]
        exact h1 ⟨o, t, ho⟩ d
    · rintro ⟨h1, h2⟩
      have h3 : ∀ o : {o // ∃ t, F (z t) = some o}, ∃ c, ∀ d, respM d o.1 = obs d c := by
        rintro ⟨o, t, ho⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((h1 t).1 (by rw [ho]; rfl))
        exact ⟨c, h2 t o c ho hc⟩
      choose πout hπ using h3
      refine ⟨πout, hπ, fun t o ho => ?_, fun t hF => ?_⟩
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((h1 t).1 (by rw [ho]; rfl))
        rw [hin, hc]
        exact congrArg some (hsep _ _ fun d => (h2 t o c ho hc d).symm.trans (hπ ⟨o, t, ho⟩ d))
      · rw [hin]
        refine Option.not_isSome_iff_eq_none.1 fun h4 => ?_
        have h5 := (h1 t).2 h4
        rw [hF] at h5
        exact Bool.false_ne_true h5
  · intro X S₀ _ μ S r H V _ _ Z
    have h1 : ∀ x y, H.proj Z x - H.proj Z y = recordMap H Z fun j => H.h j x - H.h j y := fun x y => by
      rw [recordMap_apply]
      show ∑ j, H.h j x • ∑ y, (μ y * H.h j y) • Z y - ∑ j, H.h j y • ∑ y, (μ y * H.h j y) • Z y = _
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    refine ⟨h1, forall₂_congr fun x y => ?_⟩
    rw [← h1, sub_eq_zero]
    refine imp_congr Iff.rfl ⟨fun h => funext fun j => sub_eq_zero.2 (h j), fun h j => sub_eq_zero.1 (congrFun h j)⟩
  · intro X C I _ _ _ K _ _ W _ _ T hj
    refine Classical.byContradiction fun hno => ?_
    push_neg at hno
    have hJ : ∀ x, T.records x = 0 := fun x => funext fun i => by
      show T.J i x = 0
      have h1 : T.Z i x = T.z₀ i + (T.Z i x - T.z₀ i - T.J i x) := hno x i
      calc T.J i x = T.Z i x - (T.z₀ i + (T.Z i x - T.z₀ i - T.J i x)) := by abel
        _ = 0 := sub_eq_zero.2 h1
    have hYn : T.Y = T.Yneg := funext fun x => congrArg (fun j => T.G j (T.residuals x)) (hJ x)
    have h0 : T.participation = 0 := by
      unfold Ch6.PortState.participation
      rw [hYn, sub_self]
      refine sum_eq_zero fun x _ => sum_eq_zero fun c _ => ?_
      show _ * inner (𝕜 := ℝ) _ (0 : W) = 0
      rw [inner_zero_right, mul_zero]
    exact hj.ne' h0

/-! ### Lemma 694. Invariant part of a finite table -/

/-- Lemma 694 (Invariant part of a finite table). `V` is the space of features with the basis columns of `B`,
`diffMatrix X` is `C_X`, and `𝒜(X)` is `factorAlgebra X`. In item 4 the functions of the class `V` are taken with
respect to the least equivalence that contains the three relations. -/
theorem invariant_part_of_a_finite_table {D : Type u} [Fintype D] [DecidableEq D] {Reading : Type v} {Sig : Type w}
    (R : D → Reading) (P : D → Sig) {p : ℕ} (V : Submodule ℝ (D → ℝ)) (B : Matrix D (Fin p) ℝ)
    (hB : Ch4.IsBasisMatrix V B) :
    -- 1. the invariant part
    (V ⊓ Subalgebra.toSubmodule (factorAlgebra R ⊓ factorAlgebra P) = Submodule.map (Matrix.mulVecLin B)
      (LinearMap.ker (Matrix.mulVecLin (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B)))) ∧
    -- 2. its dimension
    (Module.finrank ℝ ↥(V ⊓ Subalgebra.toSubmodule (factorAlgebra R ⊓ factorAlgebra P)) =
      p - (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B).rank) ∧
    -- 3. the condition on `C_R` is superfluous
    (eqRel R ≤ eqRel P → ∀ c, (diffMatrix P * B).mulVec c = 0 → (diffMatrix R * B).mulVec c = 0) ∧
    -- 4. a complete structural classifier
    ∀ {Q : Type*} (I : D → Q) (f : D → ℝ),
      (f ∈ V ∧ f ∈ factorAlgebra I ∧ f ∈ factorAlgebra R ∧ f ∈ factorAlgebra P) ↔
        f ∈ V ∧ ∀ a b, (eqRel I ⊔ eqRel R ⊔ eqRel P).r a b → f a = f b := by
  have hV : ∀ x, x ∈ V ↔ ∃ c, B.mulVec c = x := by
    intro x
    rw [← hB.2, ← Matrix.range_mulVecLin, LinearMap.mem_range]
    rfl
  have h1 : V ⊓ Subalgebra.toSubmodule (factorAlgebra R ⊓ factorAlgebra P) = Submodule.map (Matrix.mulVecLin B)
      (LinearMap.ker (Matrix.mulVecLin (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B))) := by
    ext x
    constructor
    · rintro ⟨hx, hA⟩
      obtain ⟨c, rfl⟩ := (hV x).1 hx
      exact ⟨c, (stacked_zero_iff R P B c).2 ⟨hA.1, hA.2⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have h2 := (stacked_zero_iff R P B c).1 hc
      exact ⟨(hV _).2 ⟨c, rfl⟩, h2.1, h2.2⟩
  refine ⟨h1, ?_, fun h c hc => ?_, fun I f => and_congr_right fun _ => ⟨?_, fun h => ?_⟩⟩
  · rw [h1]
    have hinj : Function.Injective (Matrix.mulVecLin B) := Matrix.mulVec_injective_iff.2 hB.1
    rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
    have h := LinearMap.finrank_range_add_finrank_ker
      (Matrix.mulVecLin (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B))
    rw [Module.finrank_fin_fun] at h
    have hr : (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B).rank = Module.finrank ℝ
        (LinearMap.range (Matrix.mulVecLin (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B))) := rfl
    omega
  · rw [diffMatrix_zero_iff] at hc ⊢
    exact fun a b hab => hc a b (h hab)
  · rintro ⟨hI, hR, hP⟩ a b hab
    have hle : eqRel I ⊔ eqRel R ⊔ eqRel P ≤ eqRel f :=
      sup_le (sup_le (fun {a b} h => hI a b h) fun {a b} h => hR a b h) fun {a b} h => hP a b h
    exact hle hab
  · have hI : eqRel I ≤ eqRel I ⊔ eqRel R ⊔ eqRel P := le_sup_left.trans le_sup_left
    have hR : eqRel R ≤ eqRel I ⊔ eqRel R ⊔ eqRel P := le_sup_right.trans le_sup_left
    have hP : eqRel P ≤ eqRel I ⊔ eqRel R ⊔ eqRel P := le_sup_right
    exact ⟨fun a b hab => h a b (hI hab), fun a b hab => h a b (hR hab), fun a b hab => h a b (hP hab)⟩

/-! ### Proposition 695. Sufficiency and informational roles -/

/-- Proposition 695 (Sufficiency and informational roles). `Δ_P` is `targetPairs P` and `Δ_i` is `separates P (I i)`.
In item 2 the intermediate factors up to renaming are their equality relations. The four roles of item 4 are
`HasRole I P i`; the finiteness and the sufficiency of the catalog are not needed for them. -/
theorem sufficiency_and_informational_roles {D : Type u} {Reading : Type v} {Sig : Type w} (R : D → Reading)
    (P : D → Sig) :
    -- 1. the interval of relations and of algebras
    (∀ {Q : Type z} (I : D → Q), (IsCarrier R P I ↔ eqRel R ≤ eqRel I ∧ eqRel I ≤ eqRel P) ∧
      (eqRel R ≤ eqRel I ∧ eqRel I ≤ eqRel P ↔
        factorAlgebra P ≤ factorAlgebra I ∧ factorAlgebra I ≤ factorAlgebra R)) ∧
    -- 2. the number of intermediate factors
    (∀ [Fintype D] [DecidableEq Sig], eqRel R ≤ eqRel P →
      Nat.card {E : Setoid D // eqRel R ≤ E ∧ E ≤ eqRel P} =
        ∏ s : Set.range P, Ch4.bell (Set.ncard (R '' (P ⁻¹' {s.1})))) ∧
    ∀ {ι : Type z} {Y : ι → Type v} (I : ∀ i, D → Y i),
      -- 3. sufficient tuples
      (∀ J : Set ι, Ch4.SufficientCoalition I P J ↔ ⋃ i ∈ J, separates P (I i) = Ch4.targetPairs P) ∧
      -- 4. the roles
      ((∃ a b, P a ≠ P b) → ∀ i, ∃! ρ : Role, HasRole I P i ρ) := by
  refine ⟨fun {Q} I => ?_, ?_, fun I => ⟨sufficient_iff_union I P, ?_⟩⟩
  · have h1 := (Ch4.sufficient_carriers.{u, z, v, w, z, z} I R P).1.1 Q I
    have h2 := (Ch4.sufficient_carriers.{u, z, v, w, z, z} I R P).1.2.1 Q I
    exact ⟨h1, h1.symm.trans h2⟩
  · intro _ _ h
    exact Ch4.count_between R P h
  · rintro ⟨a, b, hab⟩ i
    have hP : (Ch4.targetPairs P).Nonempty := ⟨(a, b), hab⟩
    by_cases h1 : separates P (I i) = ∅
    · refine ⟨.empty, h1, ?_⟩
      rintro (_ | _ | _ | _) h
      · exact absurd ((show separates P (I i) = Ch4.targetPairs P from h).symm.trans h1) hP.ne_empty
      · obtain ⟨J, hJ, hi, _⟩ := h
        exact absurd h1 (nonempty_of_minimal I P hJ hi).ne_empty
      · exact absurd h1 (Set.Nonempty.ne_empty h.1)
      · rfl
    by_cases h2 : separates P (I i) = Ch4.targetPairs P
    · refine ⟨.selfSufficient, h2, ?_⟩
      rintro (_ | _ | _ | _) h
      · rfl
      · obtain ⟨J, hJ, hi, hn⟩ := h
        exact absurd h2 (not_self_of_minimal I P hJ hi hn)
      · exact absurd (Set.mem_singleton i) (h.2 {i} (singleton_minimal I P hP h2))
      · exact absurd h h1
    by_cases h3 : ∃ J, Ch4.MinimalCoalition I P J ∧ i ∈ J
    · obtain ⟨J, hJ, hi⟩ := h3
      have hn : J.Nontrivial := by
        refine Set.not_subsingleton_iff.1 fun hs => h2 ?_
        rw [hs.eq_singleton_of_mem hi] at hJ
        exact (singleton_sufficient_iff I P i).1 hJ.1
      refine ⟨.participant, ⟨J, hJ, hi, hn⟩, ?_⟩
      rintro (_ | _ | _ | _) h
      · exact absurd h h2
      · rfl
      · exact absurd hi (h.2 J hJ)
      · exact absurd h h1
    · refine ⟨.redundant, ⟨Set.nonempty_iff_ne_empty.2 h1, fun J hJ hi => h3 ⟨J, hJ, hi⟩⟩, ?_⟩
      rintro (_ | _ | _ | _) h
      · exact absurd h h2
      · obtain ⟨J, hJ, hi, _⟩ := h
        exact absurd ⟨J, hJ, hi⟩ h3
      · rfl
      · exact absurd h h1

/-! ### Corollary 697. Uniqueness of a traced record -/

/-- Corollary 697 (Uniqueness of a traced record). `F c` is the actual reader of the common recipient `c`, whose value
`none` means that the substitution is not admissible; `target x c` is the independently specified correct answer. -/
theorem uniqueness_of_a_traced_record {X Sig Rec C Ans : Type*} (P : X → Sig) (J : X → Rec) (F : C → Rec → Option Ans)
    (target : X → C → Ans) (admissible : X → C → Prop) (hinv : ∀ x y, P x = P y → J x = J y)
    (hsep : ∀ x y, P x ≠ P y → ∃ c, admissible x c ∧ admissible y c ∧ target x c ≠ target y c)
    (hactual : ∀ x c, admissible x c → F c (J x) = some (target x c)) (x y : X) : P x = P y ↔ J x = J y :=
  P06.record_identifies_iff P J F target admissible hinv hsep hactual x y

/-! ### Proposition 700. Directed joint causal contrast -/

open Classical in
/-- Proposition 700 (Directed joint causal contrast). `Ps`, `Pt` are the signatures of the two donors, `Qs`, `Qt` the
responses of the recipient after the replacements. In item 3 `ω` runs over the required comparisons with the
probabilities `p`. The participation of item 2 is `⟨d, d^lang⟩ > 0`. -/
theorem directed_joint_causal_contrast {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (Ps Pt Qs Qt : E) (es et : ℝ), ‖Qs - Ps‖ ≤ es → ‖Qt - Pt‖ ≤ et → 0 < ‖Pt - Ps‖ →
      -- 1. the inequalities
      (‖(Qt - Qs) - (Pt - Ps)‖ ≤ et + es ∧ ‖Pt - Ps‖ - et - es ≤ ‖Qt - Qs‖ ∧
        ‖Pt - Ps‖ * (‖Pt - Ps‖ - et - es) ≤ inner (𝕜 := ℝ) (Qt - Qs) (Pt - Ps)) ∧
      -- 2. the direction
      (et + es < ‖Pt - Ps‖ → 0 < inner (𝕜 := ℝ) (Qt - Qs) (Pt - Ps))) ∧
    -- 3. a measure of required comparisons
    ∀ {Ω : Type v} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
      ∀ (Ps Pt Qs Qt : Ω → E) (es et : Ω → ℝ), (∀ ω, ‖Qs ω - Ps ω‖ ≤ es ω) → (∀ ω, ‖Qt ω - Pt ω‖ ≤ et ω) →
        (∀ ω, 0 < ‖Pt ω - Ps ω‖) → ∀ τ : ℝ, 0 < τ →
        ∑ ω ∈ univ.filter (fun ω => inner (𝕜 := ℝ) (Qt ω - Qs ω) (Pt ω - Ps ω) ≤ 0), p ω ≤
          ∑ ω ∈ univ.filter (fun ω => ‖Pt ω - Ps ω‖ < τ), p ω +
            (∑ ω, p ω * ‖(Qt ω - Qs ω) - (Pt ω - Ps ω)‖ ^ 2) / τ ^ 2 ∧
        ∑ ω, p ω * ‖(Qt ω - Qs ω) - (Pt ω - Ps ω)‖ ^ 2 ≤ 2 * ∑ ω, p ω * (es ω ^ 2 + et ω ^ 2) := by
  have h1 : ∀ (Ps Pt Qs Qt : E) (es et : ℝ), ‖Qs - Ps‖ ≤ es → ‖Qt - Pt‖ ≤ et →
      ‖(Qt - Qs) - (Pt - Ps)‖ ≤ et + es := fun Ps Pt Qs Qt es et hs ht => by
    have e : (Qt - Qs) - (Pt - Ps) = (Qt - Pt) - (Qs - Ps) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add ht hs)
  constructor
  · intro Ps Pt Qs Qt es et hs ht hγ
    have h2 := h1 Ps Pt Qs Qt es et hs ht
    obtain ⟨d, hd⟩ : ∃ d, d = Qt - Qs := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = Pt - Ps := ⟨_, rfl⟩
    rw [← hd, ← hl] at h2 ⊢
    rw [← hl] at hγ
    have h3 : ‖l‖ * (‖l‖ - et - es) ≤ inner (𝕜 := ℝ) d l := by
      have h4 : inner (𝕜 := ℝ) d l = inner (𝕜 := ℝ) (d - l) l + ‖l‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_add_cancel]
      have h5 := (abs_le.1 (abs_real_inner_le_norm (d - l) l)).1
      have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg l)
      rw [h4]
      nlinarith
    refine ⟨⟨h2, ?_, h3⟩, fun h => ?_⟩
    · have h4 := norm_sub_norm_le l d
      rw [norm_sub_rev] at h4
      linarith
    · exact (mul_pos hγ (by linarith)).trans_le h3
  · intro Ω _ p hp _ Ps Pt Qs Qt es et hs ht _ τ hτ
    constructor
    · rw [sum_filter, sum_filter, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun ω _ => ?_
      have h2 : 0 ≤ p ω * ‖(Qt ω - Qs ω) - (Pt ω - Ps ω)‖ ^ 2 / τ ^ 2 :=
        div_nonneg (mul_nonneg (hp ω) (sq_nonneg _)) (sq_nonneg _)
      by_cases ha : inner (𝕜 := ℝ) (Qt ω - Qs ω) (Pt ω - Ps ω) ≤ 0
      · rw [if_pos ha]
        by_cases hb : ‖Pt ω - Ps ω‖ < τ
        · rw [if_pos hb]
          linarith
        · rw [if_neg hb, zero_add, le_div_iff₀ (pow_pos hτ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (hp ω)
          have h3 : ‖(Qt ω - Qs ω) - (Pt ω - Ps ω)‖ ^ 2 = ‖Qt ω - Qs ω‖ ^ 2 -
              2 * inner (𝕜 := ℝ) (Qt ω - Qs ω) (Pt ω - Ps ω) + ‖Pt ω - Ps ω‖ ^ 2 := norm_sub_sq_real _ _
          have h4 := pow_le_pow_left₀ hτ.le (not_lt.1 hb) 2
          have h5 := sq_nonneg ‖Qt ω - Qs ω‖
          rw [h3]
          linarith
      · rw [if_neg ha]
        refine add_nonneg ?_ h2
        split_ifs
        · exact hp ω
        · exact le_rfl
    · rw [mul_sum]
      refine sum_le_sum fun ω _ => ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1 _ _ _ _ _ _ (hs ω) (ht ω)) 2
      have h3 : (et ω + es ω) ^ 2 ≤ 2 * (es ω ^ 2 + et ω ^ 2) := by nlinarith [sq_nonneg (et ω - es ω)]
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (hp ω)
      linarith

/-! ### Proposition 701. Comparison of the mixed and the natural law -/

/-- Proposition 701 (Comparison of the mixed and the natural law). `PM z` and `PN z₀` are the target signatures at the
mixed state and at the natural support; on the pairs of positive mass they are one independently specified
signature. -/
theorem comparison_of_mixed_and_natural_law {ZM : Type u} {ZN : Type v} [Fintype ZM] [Fintype ZN] {E : Type w}
    [NormedAddCommGroup E] (νM : ZM → ℝ) (νN νN' : ZN → ℝ) {c : ℝ} (hdom : ∀ s, νN' s ≤ c * νN s)
    (κ : P05.FiniteCoupling νM νN') (QM PM : ZM → E) (QN PN : ZN → E)
    (hP : ∀ s t, 0 < κ.mass s t → PM s = PN t) (B : ZM → ZN → ℝ)
    (hB : ∀ s t, 0 < κ.mass s t → ‖QM s - QN t‖ ≤ B s t) :
    Real.sqrt (∑ s, νM s * ‖QM s - PM s‖ ^ 2) ≤
      Real.sqrt (c * ∑ t, νN t * ‖QN t - PN t‖ ^ 2) + Real.sqrt (∑ s, ∑ t, κ.mass s t * B s t ^ 2) := by
  have h1 := weighted_triangle (univ : Finset (ZM × ZN)) (fun q => κ.mass q.1 q.2) (fun q => ‖QM q.1 - PM q.1‖)
    (fun q => ‖QN q.2 - PN q.2‖) (fun q => B q.1 q.2) (fun q _ => κ.nonneg _ _) fun q _ => by
      rcases (κ.nonneg q.1 q.2).eq_or_lt with h | h
      · show κ.mass q.1 q.2 * _ ≤ κ.mass q.1 q.2 * _
        rw [← h, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h.le
        have e : QM q.1 - PM q.1 = (QN q.2 - PN q.2) + (QM q.1 - QN q.2) := by
          rw [hP _ _ h]
          abel
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add_left (hB _ _ h) _)
  have hsum : ∀ F : ZM → ZN → ℝ, ∑ q : ZM × ZN, κ.mass q.1 q.2 * F q.1 q.2 ^ 2 =
      ∑ s, ∑ t, κ.mass s t * F s t ^ 2 := fun F =>
    Fintype.sum_prod_type fun q : ZM × ZN => κ.mass q.1 q.2 * F q.1 q.2 ^ 2
  rw [hsum fun s _ => ‖QM s - PM s‖, hsum fun _ t => ‖QN t - PN t‖, hsum B] at h1
  have h2 : ∑ s, ∑ t, κ.mass s t * ‖QM s - PM s‖ ^ 2 = ∑ s, νM s * ‖QM s - PM s‖ ^ 2 :=
    sum_congr rfl fun s _ => by rw [← sum_mul, κ.left]
  have h3 : ∑ s, ∑ t, κ.mass s t * ‖QN t - PN t‖ ^ 2 ≤ c * ∑ t, νN t * ‖QN t - PN t‖ ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_mul, κ.right, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom t) (sq_nonneg _)
  rw [h2] at h1
  exact h1.trans (add_le_add_right (Real.sqrt_le_sqrt h3) _)

end
end LTIntRelease.LTInt.Ch7
