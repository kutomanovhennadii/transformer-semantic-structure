/- Lemmas for Section 3.6 (Chapter 3): the proofs of Theorem 293, Proposition 294, Corollary 295,
Theorem 296 and Corollary 297. -/
import Mathlib
import LTIntRelease.Chapter03.Section06.Definitions
import LTIntRelease.Chapter03.Section02
import LTIntRelease.Chapter04.Core.RelativeCompletion

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section
universe u v w

/-! ### The remainders as images of the fibre spaces -/

section Remainders
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] {Y : Type w}

theorem observationAlgebra_toSubmodule (obs : Ω → Y) :
    (observationAlgebra obs).toSubmodule = P03.fiberSpace obs :=
  Submodule.ext fun _ => Iff.rfl

theorem distinctionAlgebra_toSubmodule (X : Representation Ω E) (i : ℕ) :
    (X.distinctionAlgebra i).toSubmodule = P03.fiberSpace (X.prefixMap i) := by
  rw [distinctionAlgebra_eq_fiberAlgebra]
  exact Submodule.ext fun _ => Iff.rfl

theorem observationAlgebra_le (X : Representation Ω E) (i : ℕ) (obs : Ω → Y)
    (h : X.ObservationFactors i obs) :
    (observationAlgebra obs).toSubmodule ≤ (X.distinctionAlgebra i).toSubmodule := by
  rw [observationAlgebra_toSubmodule, distinctionAlgebra_toSubmodule]
  exact (P03.fiber_le_iff obs (X.prefixMap i)).2 h

theorem fullRemainder_eq (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) :
    X.fullRemainder i obs = (P03.fiberSpace (X.prefixMap i)).map (P03.fiberSpace obs).mkQ := by
  unfold Representation.fullRemainder
  rw [distinctionAlgebra_toSubmodule]
  rfl

theorem map_sup_mkQ {H : Type*} [AddCommGroup H] [Module ℝ H] (B U : Submodule ℝ H) :
    (U ⊔ B).map B.mkQ = U.map B.mkQ := by
  rw [Submodule.map_sup, (P03.quotientImage_zero_iff B B).2 le_rfl, sup_bot_eq]

theorem affineRemainder_eq [∀ j, FiniteDimensional ℝ (E j)] (X : Representation Ω E) (i : ℕ)
    (obs : Ω → Y) :
    X.affineRemainder i obs = (P03.affineSpace (X.flat i)).map (P03.fiberSpace obs).mkQ := by
  unfold Representation.affineRemainder
  rw [affineReadings_eq_flat]
  exact map_sup_mkQ _ _

theorem affineRemainder_eq' (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) :
    X.affineRemainder i obs = (X.affineReadings i).map (P03.fiberSpace obs).mkQ :=
  map_sup_mkQ (observationAlgebra obs).toSubmodule _

theorem fullRemainder_eq_iff (X X' : Representation Ω E) (i : ℕ) (obs : Ω → Y)
    (hX : X.ObservationFactors i obs) (hX' : X'.ObservationFactors i obs) :
    X.fullRemainder i obs = X'.fullRemainder i obs ↔
      X.distinctionAlgebra i = X'.distinctionAlgebra i := by
  unfold Representation.fullRemainder
  rw [P03.quotientImage_complete _ _ _ (observationAlgebra_le X i obs hX)
    (observationAlgebra_le X' i obs hX')]
  exact ⟨fun h => Subalgebra.toSubmodule.injective h, fun h => congrArg _ h⟩

end Remainders

/-! ### Theorem 293 -/

section Theorem293
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
  {Y : Type w}

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem item1_293 (obs : ℕ → Ω → Y) (X X' : Representation Ω E)
    (hX : ∀ i : Fin n, X.ObservationFactors (i.val + 1) (obs (i.val + 1)))
    (hX' : ∀ i : Fin n, X'.ObservationFactors (i.val + 1) (obs (i.val + 1))) :
    (reachedBijections Ω E).Equivalent X X' ↔
      ∀ i : Fin n, X.fullRemainder (i.val + 1) (obs (i.val + 1)) =
        X'.fullRemainder (i.val + 1) (obs (i.val + 1)) := by
  have h := (reached_bijections_complete (Ω := Ω) (E := E)).2.2
  constructor
  · intro heq i
    have := congrFun (h.1 X X' heq) i
    exact (fullRemainder_eq_iff X X' _ _ (hX i) (hX' i)).2 this
  · intro hd
    exact h.2 X X' (funext fun i => (fullRemainder_eq_iff X X' _ _ (hX i) (hX' i)).1 (hd i))

theorem item2_293 (obs : ℕ → Ω → Y) (X X' : Representation Ω E)
    (h : (affineRecodings Ω E).Equivalent X X') (i : Fin n) :
    X.affineRemainder (i.val + 1) (obs (i.val + 1)) =
      X'.affineRemainder (i.val + 1) (obs (i.val + 1)) := by
  have hf := congrFun ((flags_complete (Ω := Ω) (E := E)).2.1 X X' h) i
  simp only at hf
  unfold Representation.affineRemainder
  rw [hf]

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem finrank_fullRemainder [Finite Ω] (X : Representation Ω E) (i : ℕ) (obs : Ω → Y)
    (h : X.ObservationFactors i obs) :
    (Module.finrank ℝ (X.fullRemainder i obs) : ℤ) =
      Nat.card (X.reached i) - Nat.card (Set.range obs) := by
  classical
  have hle : P03.fiberSpace obs ≤ P03.fiberSpace (X.prefixMap i) :=
    (P03.fiber_le_iff obs (X.prefixMap i)).2 h
  have hcard : Nat.card (Set.range obs) ≤ Nat.card (X.reached i) := by
    have := Submodule.finrank_mono hle
    rwa [P03.fiberSpace_finrank, P03.fiberSpace_finrank] at this
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · have h0 : Nat.card (Set.range (X.prefixMap i)) = 0 := by
      simp [Set.range_eq_empty]
    have h1 : Nat.card (Set.range obs) = 0 := by
      simp [Set.range_eq_empty]
    have hle0 : Module.finrank ℝ ↥(X.fullRemainder i obs) ≤ 0 := by
      rw [fullRemainder_eq]
      exact (Submodule.finrank_map_le _ _).trans (by rw [P03.fiberSpace_finrank, h0])
    have hz : Module.finrank ℝ ↥(X.fullRemainder i obs) = 0 := Nat.le_zero.mp hle0
    have h2 : Nat.card (X.reached i) = 0 := h0
    rw [hz, h2, h1]
    simp
  · let r : PrefixState E i → Y := fun s =>
      if hs : ∃ ω, X.prefixMap i ω = s then obs hs.choose else obs ω₀
    have hy : ∀ a, obs a = r (X.prefixMap i a) := by
      intro a
      have hs : ∃ ω, X.prefixMap i ω = X.prefixMap i a := ⟨a, rfl⟩
      simp only [r, dif_pos hs]
      exact h a hs.choose hs.choose_spec.symm
    have e : Module.finrank ℝ ↥(X.fullRemainder i obs) =
        Nat.card (Set.range (X.prefixMap i)) - Nat.card (Set.range obs) := by
      rw [fullRemainder_eq]
      exact P03.relativeResidual_finrank (X.prefixMap i) obs r hy
    rw [e]
    have h2 : Nat.card (Set.range obs) ≤ Nat.card (Set.range (X.prefixMap i)) := hcard
    rw [Nat.cast_sub h2]
    rfl

theorem finrank_affineRemainder [Finite Ω] (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) :
    (Module.finrank ℝ (X.affineRemainder i obs) : ℤ) =
      Module.finrank ℝ (X.affineReadings i) -
        Module.finrank ℝ ↥(X.affineReadings i ⊓ (observationAlgebra obs).toSubmodule) := by
  have e : Module.finrank ℝ ↥(X.affineRemainder i obs) =
      Module.finrank ℝ (P03.affineSpace (X.flat i)) -
        Module.finrank ℝ ↥(P03.affineSpace (X.flat i) ⊓ P03.fiberSpace obs) := by
    rw [affineRemainder_eq]
    exact P03.affineResidual_finrank (X.flat i) obs
  rw [e, ← affineReadings_eq_flat, observationAlgebra_toSubmodule]
  have : Module.finrank ℝ ↥(X.affineReadings i ⊓ P03.fiberSpace obs) ≤
      Module.finrank ℝ (X.affineReadings i) := Submodule.finrank_mono inf_le_left
  rw [Nat.cast_sub this]

theorem item5_293 [Finite Ω] (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) :
    (X.affineRemainder i obs ≠ ⊥ ↔ X.fullRemainder i obs ≠ ⊥) ∧
      (X.fullRemainder i obs ≠ ⊥ ↔
        ∃ ω ω', obs ω = obs ω' ∧ X.prefixMap i ω ≠ X.prefixMap i ω') := by
  constructor
  · rw [affineRemainder_eq, fullRemainder_eq, ne_eq, ne_eq, P03.relative_zero_iff,
      fiberSpace_flat]
  · rw [fullRemainder_eq, ne_eq, P03.quotientImage_zero_iff, P03.fiber_le_iff]
    push_neg
    rfl

/-! #### The counterexample of item 2: the affine remainder is not a complete invariant -/

/-- The table `x(ω) = ω` of three texts with one position of one real coordinate. -/
def exX : Representation (Fin 3) (fun _ : Fin 1 => ℝ) where
  state _ ω := (ω.val : ℝ)

/-- The table `x(ω) = ω²` of the same texts. -/
def exX' : Representation (Fin 3) (fun _ : Fin 1 => ℝ) where
  state _ ω := (ω.val : ℝ) ^ 2

theorem affineRemainder_id {E : Fin n → Type v} [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]
    (X : Representation (Fin 3) E) (i : ℕ) :
    X.affineRemainder i (id : Fin 3 → Fin 3) = ⊥ := by
  unfold Representation.affineRemainder
  rw [P03.quotientImage_zero_iff]
  refine sup_le ?_ le_rfl
  intro f _ a b hab
  exact congrArg f hab

/-- The function `ω ↦ ω` on three texts belongs to the affine readings of `exX`. -/
theorem exX_mem : (fun ω : Fin 3 => (ω.val : ℝ)) ∈ exX.affineReadings 1 := by
  refine Submodule.subset_span (Or.inr (Submodule.subset_span ⟨?_, ?_⟩))
  · exact (LinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin 1 // j.val < 1} => ℝ)
      ⟨⟨0, by decide⟩, by decide⟩)
  · funext ω
    rfl

/-- The functional `f ↦ f 2 - 4 f 1 + 3 f 0` vanishes on the affine readings of `exX'`. -/
theorem exX'_le : exX'.affineReadings 1 ≤ LinearMap.ker
    ({ toFun := fun f : Fin 3 → ℝ => f 2 - 4 * f 1 + 3 * f 0
       map_add' := fun f g => by simp only [Pi.add_apply]; ring
       map_smul' := fun c f => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
      (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
  apply Submodule.span_le.2
  rintro f (hf | hf)
  · rw [Set.mem_singleton_iff] at hf
    subst hf
    show ((1 : Fin 3 → ℝ) 2 - 4 * (1 : Fin 3 → ℝ) 1 + 3 * (1 : Fin 3 → ℝ) 0) = 0
    simp
    norm_num
  · have hL : exX'.linearReadings 1 ≤ LinearMap.ker
        ({ toFun := fun f : Fin 3 → ℝ => f 2 - 4 * f 1 + 3 * f 0
           map_add' := fun f g => by simp only [Pi.add_apply]; ring
           map_smul' := fun c f => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
          (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
      apply Submodule.span_le.2
      rintro g ⟨φ, rfl⟩
      have h2 : exX'.prefixMap 1 2 = (4 : ℝ) • exX'.prefixMap 1 1 := by
        funext j
        show ((2 : Fin 3).val : ℝ) ^ 2 = 4 * ((1 : Fin 3).val : ℝ) ^ 2
        norm_num [Fin.val]
      have h0 : exX'.prefixMap 1 0 = 0 := by
        funext j
        show ((0 : Fin 3).val : ℝ) ^ 2 = 0
        norm_num [Fin.val]
      show φ (exX'.prefixMap 1 2) - 4 * φ (exX'.prefixMap 1 1) + 3 * φ (exX'.prefixMap 1 0) = 0
      rw [h2, h0, map_smul, map_zero]
      simp
    exact hL hf

theorem counterexample_293 :
    ∃ (X X' : Representation (Fin 3) (fun _ : Fin 1 => ℝ)) (o : ℕ → Fin 3 → Fin 3),
      (∀ i : Fin 1, X.ObservationFactors (i.val + 1) (o (i.val + 1))) ∧
      (∀ i : Fin 1, X'.ObservationFactors (i.val + 1) (o (i.val + 1))) ∧
      (∀ i : Fin 1, X.affineRemainder (i.val + 1) (o (i.val + 1)) =
        X'.affineRemainder (i.val + 1) (o (i.val + 1))) ∧
      ¬ (affineRecodings (Fin 3) (fun _ : Fin 1 => ℝ)).Equivalent X X' := by
  refine ⟨exX, exX', fun _ ω => ω, fun i ω ω' h => ?_, fun i ω ω' h => ?_, fun i => ?_, ?_⟩
  · -- the observation is the identity: it factors through every state
    have : exX.prefixMap (i.val + 1) ω = exX.prefixMap (i.val + 1) ω' := h
    have h1 : ((ω.val : ℝ)) = (ω'.val : ℝ) := congrFun this ⟨⟨0, by omega⟩, by simp [Fin.val_zero]⟩
    exact Fin.ext (by exact_mod_cast h1)
  · have : exX'.prefixMap (i.val + 1) ω = exX'.prefixMap (i.val + 1) ω' := h
    have h1 : ((ω.val : ℝ)) ^ 2 = (ω'.val : ℝ) ^ 2 :=
      congrFun this ⟨⟨0, by omega⟩, by simp [Fin.val_zero]⟩
    have h2 : (ω.val : ℝ) = ω'.val := by
      have := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h1)
      rwa [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at this
    exact Fin.ext (by exact_mod_cast h2)
  · exact (affineRemainder_id exX _).trans (affineRemainder_id exX' _).symm
  · intro h
    have hf := congrFun ((flags_complete (Ω := Fin 3) (E := fun _ : Fin 1 => ℝ)).2.1 exX exX' h)
      ⟨0, by decide⟩
    have hm : (fun ω : Fin 3 => (ω.val : ℝ)) ∈ exX'.affineReadings 1 := by
      have := exX_mem
      simp only [Fin.val_zero, zero_add] at hf ⊢
      rw [← hf]
      exact this
    have := exX'_le hm
    change ((fun ω : Fin 3 => (ω.val : ℝ)) 2 - 4 * (fun ω : Fin 3 => (ω.val : ℝ)) 1 +
      3 * (fun ω : Fin 3 => (ω.val : ℝ)) 0) = 0 at this
    norm_num [Fin.val] at this

end Theorem293

/-! ### Proposition 294 -/

section Proposition294
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] {Y : Type w}

theorem ker_contrast (obs : Ω → Y) (o : Ω → Ω) (ho : IsClassSupport obs o) :
    LinearMap.ker (P03R.contrastL o) = (observationAlgebra obs).toSubmodule := by
  rw [observationAlgebra_toSubmodule]
  ext f
  rw [LinearMap.mem_ker]
  exact P03R.contrastL_eq_zero_iff obs o ho.1 ho.2 f

/-- A linear map `Δ` with kernel `B` induces an isomorphism of the image of a subspace `W` in the
quotient `H / B` onto the image of `W` under `Δ`. -/
theorem quotient_map_equiv {H T : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup T]
    [Module ℝ T] (Δ : H →ₗ[ℝ] T) (B : Submodule ℝ H) (hker : LinearMap.ker Δ = B)
    (W : Submodule ℝ H) :
    ∃ e : W.map B.mkQ ≃ₗ[ℝ] W.map Δ,
      ∀ (f : H) (q : W.map B.mkQ), f ∈ W → (q : H ⧸ B) = B.mkQ f → (e q : T) = Δ f := by
  let g : (H ⧸ B) →ₗ[ℝ] T := B.liftQ Δ hker.ge
  have hg : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot B Δ hker.ge hker.le)
  have hmap : (W.map B.mkQ).map g = W.map Δ := by
    rw [← Submodule.map_comp]
    rfl
  refine ⟨(Submodule.equivMapOfInjective g hg (W.map B.mkQ)).trans (LinearEquiv.ofEq _ _ hmap), ?_⟩
  intro f q _ hq
  simp only [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply]
  rw [hq]
  rfl

theorem map_sup_ker {H T : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup T] [Module ℝ T]
    (Δ : H →ₗ[ℝ] T) (U : Submodule ℝ H) : (U ⊔ LinearMap.ker Δ).map Δ = U.map Δ := by
  rw [Submodule.map_sup]
  have : (LinearMap.ker Δ).map Δ = ⊥ :=
    eq_bot_iff.2 (by rintro _ ⟨b, hb, rfl⟩; exact (Submodule.mem_bot ℝ).2 hb)
  rw [this, sup_bot_eq]

theorem affineReadings_eq_sup (X : Representation Ω E) (i : ℕ) :
    X.affineReadings i = Submodule.span ℝ {(1 : Ω → ℝ)} ⊔ X.linearReadings i := by
  unfold Representation.affineReadings
  rw [Submodule.span_union, Submodule.span_eq]

theorem affine_map_contrast (X : Representation Ω E) (i : ℕ) (o : Ω → Ω) :
    (X.affineReadings i).map (P03R.contrastL o) = (X.linearReadings i).map (P03R.contrastL o) := by
  rw [affineReadings_eq_sup, Submodule.map_sup]
  have : (Submodule.span ℝ {(1 : Ω → ℝ)}).map (P03R.contrastL o) = ⊥ := by
    rw [Submodule.map_span, Set.image_singleton]
    have h1 : P03R.contrastL o 1 = 0 := P03R.contrastL_const o 1
    rw [h1]
    simp
  rw [this, bot_sup_eq]

theorem contrast_item2 (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) (o : Ω → Ω)
    (ho : IsClassSupport obs o) :
    ∃ e : X.fullRemainder i obs ≃ₗ[ℝ]
        ↥((X.distinctionAlgebra i).toSubmodule.map (P03R.contrastL o)),
      ∀ (f : Ω → ℝ) (q : X.fullRemainder i obs), f ∈ X.distinctionAlgebra i →
        (q : (Ω → ℝ) ⧸ (observationAlgebra obs).toSubmodule) =
          (observationAlgebra obs).toSubmodule.mkQ f →
        (e q : Ω → ℝ) = P03R.contrastL o f :=
  quotient_map_equiv (P03R.contrastL o) _ (ker_contrast obs o ho) (X.distinctionAlgebra i).toSubmodule

theorem contrast_item3 (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) (o : Ω → Ω)
    (ho : IsClassSupport obs o) :
    ∃ e : X.affineRemainder i obs ≃ₗ[ℝ] ↥((X.affineReadings i).map (P03R.contrastL o)),
      ∀ (f : Ω → ℝ) (q : X.affineRemainder i obs),
        f ∈ X.affineReadings i ⊔ (observationAlgebra obs).toSubmodule →
        (q : (Ω → ℝ) ⧸ (observationAlgebra obs).toSubmodule) =
          (observationAlgebra obs).toSubmodule.mkQ f →
        (e q : Ω → ℝ) = P03R.contrastL o f := by
  obtain ⟨e, he⟩ := quotient_map_equiv (P03R.contrastL o) _ (ker_contrast obs o ho)
    (X.affineReadings i ⊔ (observationAlgebra obs).toSubmodule)
  have hm : (X.affineReadings i ⊔ (observationAlgebra obs).toSubmodule).map (P03R.contrastL o) =
      (X.affineReadings i).map (P03R.contrastL o) := by
    rw [← ker_contrast obs o ho]
    exact map_sup_ker _ _
  exact ⟨e.trans (LinearEquiv.ofEq _ _ hm), fun f q hf hq => by
    simpa using he f q hf hq⟩

/-- The identity expressing the contrast of a coordinate reading by the contrast matrix. -/
theorem contrast_coordinate [Fintype Ω] {ι : Type*} [Fintype ι] (X : Representation Ω E) (i : ℕ)
    (b : Basis ι ℝ (PrefixState E i)) (o : Ω → Ω) (φ : Module.Dual ℝ (PrefixState E i)) (ω : Ω) :
    P03R.contrastL o (P03.coefficientTable (X.prefixMap i) φ) ω =
      ∑ r, X.contrastMatrix i b o r ω * φ (b r) := by
  have h1 : P03R.contrastL o (P03.coefficientTable (X.prefixMap i) φ) ω =
      φ (X.prefixMap i ω - X.prefixMap i (o ω)) := by
    rw [map_sub]
    rfl
  rw [h1]
  conv_lhs => rw [← b.sum_repr (X.prefixMap i ω - X.prefixMap i (o ω))]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem rank_contrast [Fintype Ω] {ι : Type} [Fintype ι] (X : Representation Ω E) (i : ℕ)
    (b : Basis ι ℝ (PrefixState E i)) (o : Ω → Ω) :
    Module.finrank ℝ ↥((X.linearReadings i).map (P03R.contrastL o)) =
      (X.contrastMatrix i b o).rank := by
  have hrange : (X.linearReadings i).map (P03R.contrastL o) =
      LinearMap.range (X.contrastMatrix i b o).transpose.mulVecLin := by
    rw [linearReadings_eq_range, ← LinearMap.range_comp]
    ext h
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨fun r => φ (b r), ?_⟩
      funext ω
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        LinearMap.comp_apply]
      exact (contrast_coordinate X i b o φ ω).symm
    · rintro ⟨w, rfl⟩
      refine ⟨b.constr ℝ w, ?_⟩
      funext ω
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        LinearMap.comp_apply]
      rw [contrast_coordinate X i b o]
      simp only [Basis.constr_basis]
  rw [hrange]
  rw [← Matrix.rank_transpose]
  rfl

end Proposition294

/-! ### Corollary 297, item 1 -/

section Corollary297One
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)] {Y : Type w}

theorem finrank_affineRemainder_le (X : Representation Ω E) (i : ℕ) (obs : Ω → Y) :
    Module.finrank ℝ (X.affineRemainder i obs) ≤
      ∑ j : {j : Fin n // j.val < i}, Module.finrank ℝ (E j.1) := by
  classical
  have hone : Submodule.span ℝ {(1 : Ω → ℝ)} ≤ P03.fiberSpace obs :=
    Submodule.span_le.2 (by
      rintro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      intro a b _
      rfl)
  have hM : (X.affineReadings i).map (P03.fiberSpace obs).mkQ =
      (X.linearReadings i).map (P03.fiberSpace obs).mkQ := by
    rw [affineReadings_eq_sup, Submodule.map_sup,
      (P03.quotientImage_zero_iff _ _).2 hone, bot_sup_eq]
  rw [affineRemainder_eq', hM, linearReadings_eq_range, ← LinearMap.range_comp]
  calc Module.finrank ℝ ↥(LinearMap.range ((P03.fiberSpace obs).mkQ.comp
          (P03.coefficientTable (X.prefixMap i))))
      ≤ Module.finrank ℝ (Module.Dual ℝ (PrefixState E i)) := LinearMap.finrank_range_le _
    _ = Module.finrank ℝ (PrefixState E i) := Subspace.dual_finrank_eq
    _ = _ := finrank_prefixState i

end Corollary297One

end

end LTIntRelease.LTInt.Ch3
