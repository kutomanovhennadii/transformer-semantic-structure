/- Auxiliary lemmas for the proofs of Section 4.1 of the paper. They are not statements of the paper;
the statements are in `Section01.lean`. -/
import LTIntRelease.Chapter04.Section01.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z

variable {D : Type u}

/-! ### Observations, accessibility, factor algebras -/

theorem rangeMk_surjective {Y : Type v} (f : D → Y) :
    Function.Surjective (fun d => (⟨f d, d, rfl⟩ : Set.range f)) := by
  rintro ⟨_, d, rfl⟩
  exact ⟨d, rfl⟩

theorem accessibleThrough_iff {Y : Type v} {Z : Type w} (f : D → Y) (h : D → Z) :
    AccessibleThrough f h ↔ ∀ a b, f a = f b → h a = h b := by
  classical
  constructor
  · rintro ⟨j, hj⟩ a b hab
    rw [← hj a, ← hj b]
    exact congrArg j (Subtype.ext hab)
  · intro H
    refine ⟨fun z => h (Classical.choose z.2), fun d => ?_⟩
    exact H _ _ (Classical.choose_spec (⟨f d, d, rfl⟩ : Set.range f).2)

theorem mem_factorAlgebra_iff {Y : Type v} (f : D → Y) (h : D → ℝ) :
    h ∈ factorAlgebra f ↔ ∀ a b, f a = f b → h a = h b := Iff.rfl

theorem eqRel_le_iff {Y : Type v} {Z : Type w} (f : D → Y) (g : D → Z) :
    eqRel f ≤ eqRel g ↔ ∀ a b, f a = f b → g a = g b := Iff.rfl

/-! ### The common factor -/

theorem commonMap_eq_iff {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) (a b : D) :
    commonMap I R a = commonMap I R b ↔ (commonSetoid I R).r a b :=
  P03.operationalCommon_fibers I R a b

theorem commonMap_surjective {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    Function.Surjective (commonMap I R) :=
  P03.operationalCommon_surjective I R

theorem eqRel_le_commonSetoid_left {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    eqRel I ≤ commonSetoid I R :=
  le_sup_left

theorem eqRel_le_commonSetoid_right {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    eqRel R ≤ commonSetoid I R :=
  le_sup_right

theorem isCommonFactor_iff {X : Type v} {Y : Type w} {Z : Type z} (I : D → X) (R : D → Y)
    (H : D → Z) :
    IsCommonFactor I R H ↔ ∀ a b, commonMap I R a = commonMap I R b → H a = H b := by
  exact (and_congr (accessibleThrough_iff I H) (accessibleThrough_iff R H)).trans
    (P03.operationalCommon_kernel_iff I R H).symm

/-- Unique surjective factorization through a surjective map. -/
theorem exists_unique_surjective_factor {S : Type v} {Z : Type w} (p : D → S) (g : D → Z)
    (hp : Function.Surjective p) (hg : Function.Surjective g)
    (h : ∀ a b, p a = p b → g a = g b) :
    ∃! u : S → Z, Function.Surjective u ∧ ∀ d, u (p d) = g d := by
  obtain ⟨u, hu, huniq⟩ := (P03.velocity_factors_iff p g hp).1 h
  refine ⟨u, ⟨?_, hu⟩, fun v hv => huniq v hv.2⟩
  intro z
  obtain ⟨d, rfl⟩ := hg z
  exact ⟨p d, hu d⟩

/-- Observations with the same fibers differ by a unique bijection of the attained images. -/
theorem coincide_unique {X : Type v} {Y : Type w} (H : D → X) (H' : D → Y)
    (h : ∀ a b, H a = H b ↔ H' a = H' b) :
    ∃! β : Set.range H ≃ Set.range H', ∀ d, (β ⟨H d, d, rfl⟩ : Y) = H' d := by
  obtain ⟨β, hβ⟩ := (P03.rangeEquiv_iff H H').1 h
  refine ⟨β, fun d => congrArg Subtype.val (hβ d), fun β' hβ' => ?_⟩
  refine Equiv.ext fun x => ?_
  obtain ⟨_, d, rfl⟩ := x
  exact Subtype.ext ((hβ' d).trans (congrArg Subtype.val (hβ d)).symm)

/-- The natural surjection `K(I,R) → K(I,R')` induced by an inclusion of relations. -/
def commonFactorMap {X : Type v} {Y : Type w} {Y' : Type z} (I : D → X) (R : D → Y)
    (R' : D → Y') (h : commonSetoid I R ≤ commonSetoid I R') :
    CommonFactor I R → CommonFactor I R' :=
  Quotient.lift (commonMap I R') (fun a b hab => (commonMap_eq_iff I R' a b).2 (h hab))

theorem commonFactorMap_commonMap {X : Type v} {Y : Type w} {Y' : Type z} (I : D → X)
    (R : D → Y) (R' : D → Y') (h : commonSetoid I R ≤ commonSetoid I R') (d : D) :
    commonFactorMap I R R' h (commonMap I R d) = commonMap I R' d :=
  rfl

theorem commonFactorMap_surjective {X : Type v} {Y : Type w} {Y' : Type z} (I : D → X)
    (R : D → Y) (R' : D → Y') (h : commonSetoid I R ≤ commonSetoid I R') :
    Function.Surjective (commonFactorMap I R R' h) := by
  intro q
  obtain ⟨d, rfl⟩ := commonMap_surjective I R' q
  exact ⟨commonMap I R d, rfl⟩

/-! ### The bipartite graph of probes -/

theorem probeGraph_adj {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) (d : D) :
    (probeGraph I R).Adj (Sum.inl ⟨I d, d, rfl⟩) (Sum.inr ⟨R d, d, rfl⟩) := by
  rw [probeGraph, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨d, rfl, rfl⟩⟩

/-- The classes of the common factor are the connected components of the graph of probes. -/
theorem exists_equiv_components {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    ∃ φ : CommonFactor I R ≃ (probeGraph I R).ConnectedComponent,
      ∀ d, φ (commonMap I R d) =
        (probeGraph I R).connectedComponentMk (Sum.inl ⟨I d, d, rfl⟩) := by
  classical
  let cls : Set.range I ⊕ Set.range R → CommonFactor I R :=
    Sum.elim (fun x => commonMap I R (Classical.choose x.2))
      (fun y => commonMap I R (Classical.choose y.2))
  have hl : ∀ d, cls (Sum.inl ⟨I d, d, rfl⟩) = commonMap I R d := fun d =>
    (commonMap_eq_iff I R _ _).2 (eqRel_le_commonSetoid_left I R
      (Classical.choose_spec (⟨I d, d, rfl⟩ : Set.range I).2))
  have hr : ∀ d, cls (Sum.inr ⟨R d, d, rfl⟩) = commonMap I R d := fun d =>
    (commonMap_eq_iff I R _ _).2 (eqRel_le_commonSetoid_right I R
      (Classical.choose_spec (⟨R d, d, rfl⟩ : Set.range R).2))
  have hadj : ∀ u v, (probeGraph I R).Adj u v → cls u = cls v := by
    intro u v huv
    rw [probeGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨_, ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩⟩
    · rw [hl d, hr d]
    · rw [hr d, hl d]
  have hreach : ∀ u v, (probeGraph I R).Reachable u v → cls u = cls v := by
    intro u v h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  let S : Setoid D :=
    ⟨fun a b => (probeGraph I R).Reachable (Sum.inl ⟨I a, a, rfl⟩) (Sum.inl ⟨I b, b, rfl⟩),
      ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  have hS : commonSetoid I R ≤ S := by
    refine sup_le ?_ ?_
    · intro a b h
      have e : (Sum.inl ⟨I a, a, rfl⟩ : Set.range I ⊕ Set.range R) = Sum.inl ⟨I b, b, rfl⟩ :=
        congrArg Sum.inl (Subtype.ext h)
      show (probeGraph I R).Reachable (Sum.inl ⟨I a, a, rfl⟩) (Sum.inl ⟨I b, b, rfl⟩)
      rw [e]
    · intro a b h
      have e : (Sum.inr ⟨R a, a, rfl⟩ : Set.range I ⊕ Set.range R) = Sum.inr ⟨R b, b, rfl⟩ :=
        congrArg Sum.inr (Subtype.ext h)
      have h1 := (probeGraph_adj I R a).reachable
      have h2 := (probeGraph_adj I R b).reachable.symm
      rw [e] at h1
      exact h1.trans h2
  let φ : CommonFactor I R → (probeGraph I R).ConnectedComponent :=
    Quotient.lift (fun d => (probeGraph I R).connectedComponentMk (Sum.inl ⟨I d, d, rfl⟩))
      (fun a b hab => SimpleGraph.ConnectedComponent.eq.2 (hS hab))
  have hφ : ∀ d, φ (commonMap I R d) =
      (probeGraph I R).connectedComponentMk (Sum.inl ⟨I d, d, rfl⟩) := fun d => rfl
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := commonMap_surjective I R x
    obtain ⟨b, rfl⟩ := commonMap_surjective I R y
    rw [hφ, hφ] at hxy
    have := hreach _ _ (SimpleGraph.ConnectedComponent.eq.1 hxy)
    rwa [hl, hl] at this
  have hsurj : Function.Surjective φ := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    rcases v with ⟨_, d, rfl⟩ | ⟨_, d, rfl⟩
    · exact ⟨commonMap I R d, hφ d⟩
    · exact ⟨commonMap I R d, (hφ d).trans
        (SimpleGraph.ConnectedComponent.eq.2 (probeGraph_adj I R d).reachable)⟩
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

/-- The dimension of `𝒜(k)` is the number of classes of `K(I,R)`. -/
theorem finrank_factorAlgebra_commonMap [Finite D] {X : Type v} {Y : Type w} (I : D → X)
    (R : D → Y) :
    Module.finrank ℝ (factorAlgebra (commonMap I R)) = Nat.card (CommonFactor I R) := by
  have h1 : Subalgebra.toSubmodule (factorAlgebra (commonMap I R)) =
      P03.fiberSpace I ⊓ P03.fiberSpace R := P03.operationalCommon_space I R
  rw [← Subalgebra.finrank_toSubmodule, h1]
  exact P03.operationalCommon_finrank I R

/-! ### Selection in a class of candidates -/

theorem contrastMatrix_mulVec [Fintype D] [DecidableEq D] (ρ : D → D) (x : D → ℝ)
    (d : {d : D // d ≠ ρ d}) :
    (contrastMatrix ρ).mulVec x d = x d.1 - x (ρ d.1) := by
  simp [Matrix.mulVec, dotProduct, contrastMatrix, sub_mul, Finset.sum_sub_distrib]

theorem mem_fiberSpace_iff_root {Y : Type v} (R : D → Y) (ρ : D → D) (hρ : IsRootChoice R ρ)
    (x : D → ℝ) : x ∈ P03.fiberSpace R ↔ ∀ d, x d = x (ρ d) := by
  constructor
  · intro hx d
    exact hx d (ρ d) (hρ.1 d).symm
  · intro hx a b hab
    rw [hx a, hx b, hρ.2 a b hab]

theorem selectedClass_eq_map [Fintype D] [DecidableEq D] {Y : Type v} (R : D → Y) {p : ℕ}
    (V : Submodule ℝ (D → ℝ)) (B : Matrix D (Fin p) ℝ) (hB : IsBasisMatrix V B) (ρ : D → D)
    (hρ : IsRootChoice R ρ) :
    selectedClass V R = Submodule.map (Matrix.mulVecLin B)
      (LinearMap.ker (Matrix.mulVecLin (contrastMatrix ρ * B))) := by
  have hV : ∀ x, x ∈ V ↔ ∃ c, B.mulVec c = x := by
    intro x
    rw [← hB.2, ← Matrix.range_mulVecLin, LinearMap.mem_range]
    rfl
  ext x
  constructor
  · rintro ⟨hxV, hxA⟩
    obtain ⟨c, rfl⟩ := (hV x).1 hxV
    refine ⟨c, ?_, rfl⟩
    change (contrastMatrix ρ * B).mulVec c = 0
    rw [← Matrix.mulVec_mulVec]
    funext d
    have h := (mem_fiberSpace_iff_root R ρ hρ _).1 hxA d.1
    rw [contrastMatrix_mulVec, h, sub_self]
    rfl
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(hV _).2 ⟨c, rfl⟩, ?_⟩
    have hc' : (contrastMatrix ρ * B).mulVec c = 0 := hc
    rw [← Matrix.mulVec_mulVec] at hc'
    refine (mem_fiberSpace_iff_root R ρ hρ _).2 (fun d => ?_)
    by_cases h : d = ρ d
    · exact congrArg (B.mulVec c) h
    · have := congrFun hc' ⟨d, h⟩
      rw [contrastMatrix_mulVec] at this
      exact sub_eq_zero.1 this

theorem finrank_selectedClass [Fintype D] [DecidableEq D] {Y : Type v} (R : D → Y) {p : ℕ}
    (V : Submodule ℝ (D → ℝ)) (B : Matrix D (Fin p) ℝ) (hB : IsBasisMatrix V B) (ρ : D → D)
    (hρ : IsRootChoice R ρ) :
    Module.finrank ℝ (selectedClass V R) = p - (contrastMatrix ρ * B).rank := by
  rw [selectedClass_eq_map R V B hB ρ hρ]
  have hinj : Function.Injective (Matrix.mulVecLin B) := Matrix.mulVec_injective_iff.2 hB.1
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (contrastMatrix ρ * B))
  rw [Module.finrank_fin_fun] at h
  have hr : (contrastMatrix ρ * B).rank =
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (contrastMatrix ρ * B))) := rfl
  omega

/-! ### Transport along a compatible bijection of labels -/

theorem transport_iff {D' : Type z} {X : Type v} {X' : Type w} (H : D → X) (H' : D' → X')
    (a : D ≃ D') (i : Set.range H ≃ Set.range H')
    (h : ∀ d, (i ⟨H d, d, rfl⟩ : X') = H' (a d)) (x y : D) :
    H x = H y ↔ H' (a x) = H' (a y) := by
  constructor
  · intro hxy
    rw [← h x, ← h y]
    exact congrArg (fun t : Set.range H => (i t : X')) (Subtype.ext hxy)
  · intro hxy
    rw [← h x, ← h y] at hxy
    exact congrArg Subtype.val (i.injective (Subtype.ext hxy))

theorem commonSetoid_le_comap {D' : Type z} {X : Type v} {Y : Type w} {X' : Type v}
    {Y' : Type w} (I : D → X) (R : D → Y) (I' : D' → X') (R' : D' → Y') (e : D → D')
    (hI : ∀ a b, I a = I b → I' (e a) = I' (e b)) (hR : ∀ a b, R a = R b → R' (e a) = R' (e b)) :
    ∀ a b, (commonSetoid I R).r a b → (commonSetoid I' R').r (e a) (e b) := by
  have h : commonSetoid I R ≤ Setoid.comap e (commonSetoid I' R') :=
    sup_le (fun a b h => eqRel_le_commonSetoid_left I' R' (hI a b h))
      (fun a b h => eqRel_le_commonSetoid_right I' R' (hR a b h))
  exact fun a b hab => h hab

/-- The functions on `D'` that are constant on the fibers of `R'` are those whose composite with
`a` is constant on the fibers of `R`. -/
theorem map_funLeft_factor {D' : Type z} {Y : Type v} {Y' : Type w} (R : D → Y) (R' : D' → Y')
    (a : D ≃ D') (r : Set.range R ≃ Set.range R')
    (hR : ∀ d, (r ⟨R d, d, rfl⟩ : Y') = R' (a d)) :
    Submodule.map (LinearMap.funLeft ℝ ℝ a.symm) (Subalgebra.toSubmodule (factorAlgebra R)) =
      Subalgebra.toSubmodule (factorAlgebra R') := by
  ext h'
  constructor
  · rintro ⟨h, hh, rfl⟩ x' y' hxy
    have hxy' : R (a.symm x') = R (a.symm y') :=
      (transport_iff R R' a r hR _ _).2 (by simpa using hxy)
    exact hh _ _ hxy'
  · intro hh'
    refine ⟨h' ∘ a, ?_, ?_⟩
    · intro x y hxy
      exact hh' _ _ ((transport_iff R R' a r hR x y).1 hxy)
    · funext x'
      simp

end
end LTIntRelease.LTInt.Ch4
