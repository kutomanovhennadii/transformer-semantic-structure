/- Auxiliary lemmas for the proofs of Section 4.2 of the paper. They are not statements of the paper;
the statements are in `Section02.lean`. -/
import LTIntRelease.Chapter04.Section01
import LTIntRelease.Chapter04.Section02.Definitions
import LTIntRelease.Chapter04.Core.OperationalExtension

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z q q'

variable {D : Type u}

/-! ### Joint observations -/

theorem iInf_rel_iff {ι : Type z} (s : ι → Setoid D) (a b : D) :
    (⨅ i, s i).r a b ↔ ∀ i, (s i).r a b := by
  constructor
  · intro h i
    exact iInf_le s i h
  · intro h
    have hle : (⟨fun a b => ∀ i, (s i).r a b,
        ⟨fun a i => (s i).refl' a, fun h i => (s i).symm' (h i),
          fun h1 h2 i => (s i).trans' (h1 i) (h2 i)⟩⟩ : Setoid D) ≤ ⨅ i, s i :=
      le_iInf fun i a b h => h i
    exact hle h

/-! ### Carriers in terms of equality relations -/

theorem isCarrier_iff {Y : Type v} {T : Type w} {Z : Type q} (R : D → Y) (P : D → T) (J : D → Z) :
    IsCarrier R P J ↔ eqRel R ≤ eqRel J ∧ eqRel J ≤ eqRel P :=
  and_congr ((accessibleThrough_iff R J).trans (eqRel_le_iff R J).symm)
    ((accessibleThrough_iff J P).trans (eqRel_le_iff J P).symm)

theorem isInvariantCarrier_iff {X : Type v} {Y : Type w} {T : Type q} {Z : Type q'} (I : D → X)
    (R : D → Y) (P : D → T) (J : D → Z) :
    IsInvariantCarrier I R P J ↔
      (eqRel R ≤ eqRel J ∧ eqRel J ≤ eqRel P) ∧ eqRel I ≤ eqRel J :=
  and_congr (isCarrier_iff R P J) ((accessibleThrough_iff I J).trans (eqRel_le_iff I J).symm)

/-! ### Counting the equivalence relations between two kernels -/

/-- The number of equivalence relations on `Q` inside the kernel of `g` is the number of families
of equivalence relations on the fibers of `g`. -/
theorem card_setoid_le_ker {Q : Type u} {S : Type v} (g : Q → S) :
    Nat.card {F : Setoid Q // F ≤ Setoid.ker g} =
      Nat.card (∀ s : S, Setoid {x : Q // g x = s}) := by
  let Ψ : {F : Setoid Q // F ≤ Setoid.ker g} → ∀ s : S, Setoid {x : Q // g x = s} :=
    fun F s => Setoid.comap Subtype.val F.1
  refine Nat.card_congr (Equiv.ofBijective Ψ ⟨?_, ?_⟩)
  · rintro ⟨F, hF⟩ ⟨F', hF'⟩ h
    refine Subtype.ext (Setoid.ext fun x y => ?_)
    have key : ∀ (hg : g x = g y), F.r x y ↔ F'.r x y := fun hg =>
      Iff.of_eq (congrArg (fun G : Setoid {t // g t = g x} => G.r ⟨x, rfl⟩ ⟨y, hg.symm⟩)
        (congrFun h (g x)))
    constructor
    · intro hxy
      exact (key (hF hxy)).1 hxy
    · intro hxy
      exact (key (hF' hxy)).2 hxy
  · intro G
    let F : Setoid Q :=
      ⟨fun x y => ∃ (s : S) (hx : g x = s) (hy : g y = s), (G s).r ⟨x, hx⟩ ⟨y, hy⟩,
        ⟨fun x => ⟨g x, rfl, rfl, (G (g x)).refl' _⟩,
          fun ⟨s, hx, hy, h⟩ => ⟨s, hy, hx, (G s).symm' h⟩,
          fun ⟨s, hx, hy, h1⟩ ⟨s', hy', hz, h2⟩ => by
            obtain rfl : s = s' := hy.symm.trans hy'
            exact ⟨s, hx, hz, (G s).trans' h1 h2⟩⟩⟩
    have hle : F ≤ Setoid.ker g := fun x y ⟨s, hx, hy, _⟩ => hx.trans hy.symm
    refine ⟨⟨F, hle⟩, funext fun s => Setoid.ext ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    constructor
    · rintro ⟨s', hx', hy', h⟩
      obtain rfl : s' = s := hx'.symm.trans hx
      exact h
    · intro h
      exact ⟨s, hx, hy, h⟩

/-- Equivalence relations between the kernel of a surjection `ρ` and the kernel of `g ∘ ρ` are the
same as equivalence relations on the target inside the kernel of `g`. -/
theorem card_between {D' : Type u} {Q : Type v} {T : Type w} (ρ : D' → Q)
    (hρ : Function.Surjective ρ) (g : Q → T) :
    Nat.card {E : Setoid D' // Setoid.ker ρ ≤ E ∧ E ≤ Setoid.ker (g ∘ ρ)} =
      Nat.card {F : Setoid Q // F ≤ Setoid.ker g} := by
  let Φ : {F : Setoid Q // F ≤ Setoid.ker g} →
      {E : Setoid D' // Setoid.ker ρ ≤ E ∧ E ≤ Setoid.ker (g ∘ ρ)} :=
    fun F => ⟨Setoid.comap ρ F.1,
      fun x y h => by
        show F.1.r (ρ x) (ρ y)
        rw [show ρ x = ρ y from h],
      fun x y h => F.2 h⟩
  refine (Nat.card_congr (Equiv.ofBijective Φ ⟨?_, ?_⟩)).symm
  · rintro ⟨F, hF⟩ ⟨F', hF'⟩ h
    refine Subtype.ext (Setoid.ext fun a b => ?_)
    obtain ⟨x, rfl⟩ := hρ a
    obtain ⟨y, rfl⟩ := hρ b
    exact Iff.of_eq (congrArg (fun E : {E : Setoid D' // _} => E.1.r x y) h)
  · rintro ⟨E, h1, h2⟩
    have hrefl : ∀ a : Q, ∃ x y, ρ x = a ∧ ρ y = a ∧ E.r x y := fun a => by
      obtain ⟨x, hx⟩ := hρ a
      exact ⟨x, x, hx, hx, E.refl' x⟩
    let F : Setoid Q :=
      ⟨fun a b => ∃ x y, ρ x = a ∧ ρ y = b ∧ E.r x y,
        ⟨hrefl, fun ⟨x, y, hx, hy, h⟩ => ⟨y, x, hy, hx, E.symm' h⟩,
          fun ⟨x, y, hx, hy, h⟩ ⟨y', z, hy', hz, h'⟩ =>
            ⟨x, z, hx, hz, E.trans' (E.trans' h (h1 (hy.trans hy'.symm))) h'⟩⟩⟩
    have hle : F ≤ Setoid.ker g := fun a b ⟨x, y, hx, hy, h⟩ => by
      rw [← hx, ← hy]
      exact h2 h
    refine ⟨⟨F, hle⟩, Subtype.ext (Setoid.ext fun x y => ?_)⟩
    constructor
    · rintro ⟨x', y', hx', hy', h⟩
      exact E.trans' (E.trans' (E.symm' (h1 hx')) h) (h1 hy')
    · intro h
      exact ⟨x, y, rfl, rfl, h⟩

/-- The number of partitions of a finite set of `n` elements is `Bell(n)`. -/
theorem card_setoid_eq_bell (α : Type u) [Finite α] : Nat.card (Setoid α) = bell (Nat.card α) := by
  let e : α ≃ Fin (Nat.card α) := Finite.equivFin α
  refine Nat.card_congr
    ⟨fun s => Setoid.comap e.symm s, fun s => Setoid.comap e s, fun s => ?_, fun s => ?_⟩
  · refine Setoid.ext fun x y => ?_
    show s.r (e.symm (e x)) (e.symm (e y)) ↔ s.r x y
    simp
  · refine Setoid.ext fun x y => ?_
    show s.r (e (e.symm x)) (e (e.symm y)) ↔ s.r x y
    simp

/-- The map from the attained images of `R` to the attained images of `P` induced by `P`. -/
def quotFiberMap {Y : Type v} {T : Type w} (R : D → Y) (P : D → T) : Set.range R → Set.range P :=
  fun q => ⟨P (Classical.choose q.2), Classical.choose q.2, rfl⟩

theorem quotFiberMap_mk {Y : Type v} {T : Type w} (R : D → Y) (P : D → T) (h : eqRel R ≤ eqRel P)
    (d : D) : quotFiberMap R P ⟨R d, d, rfl⟩ = ⟨P d, d, rfl⟩ :=
  Subtype.ext (h (Classical.choose_spec (⟨R d, d, rfl⟩ : Set.range R).2))

theorem card_fiber {Y : Type v} {T : Type w} (R : D → Y) (P : D → T) (h : eqRel R ≤ eqRel P)
    (s : Set.range P) :
    Nat.card {q : Set.range R // quotFiberMap R P q = s} = Set.ncard (R '' (P ⁻¹' {s.1})) := by
  rw [← Set.Nat.card_coe_set_eq]
  have hmem : ∀ q : {q : Set.range R // quotFiberMap R P q = s},
      q.1.1 ∈ R '' (P ⁻¹' {s.1}) := by
    rintro ⟨⟨_, d, rfl⟩, hq⟩
    refine ⟨d, ?_, rfl⟩
    have h1 := congrArg Subtype.val hq
    rw [quotFiberMap_mk R P h d] at h1
    exact h1
  refine Nat.card_congr
    (Equiv.ofBijective (fun q => (⟨q.1.1, hmem q⟩ : ↥(R '' (P ⁻¹' {s.1})))) ⟨?_, ?_⟩)
  · intro q q' hqq
    exact Subtype.ext (Subtype.ext
      (congrArg (fun t : ↥(R '' (P ⁻¹' {s.1})) => t.1) hqq))
  · rintro ⟨_, d, hd, rfl⟩
    refine ⟨⟨⟨R d, d, rfl⟩, ?_⟩, rfl⟩
    rw [quotFiberMap_mk R P h d]
    exact Subtype.ext (by simpa using hd)

/-- The number of equivalence relations between `E_R` and `E_P` on a finite `D`. -/
theorem count_between [Finite D] {Y : Type v} {T : Type w} (R : D → Y) (P : D → T)
    [Fintype (Set.range P)] (h : eqRel R ≤ eqRel P) :
    Nat.card {E : Setoid D // eqRel R ≤ E ∧ E ≤ eqRel P} =
      ∏ s : Set.range P, bell (Set.ncard (R '' (P ⁻¹' {s.1}))) := by
  let ρ : D → Set.range R := fun d => ⟨R d, d, rfl⟩
  have e1 : Setoid.ker ρ = eqRel R :=
    Setoid.ext fun x y => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have e2 : Setoid.ker (quotFiberMap R P ∘ ρ) = eqRel P := Setoid.ext fun x y => by
    show quotFiberMap R P ⟨R x, x, rfl⟩ = quotFiberMap R P ⟨R y, y, rfl⟩ ↔ P x = P y
    rw [quotFiberMap_mk R P h, quotFiberMap_mk R P h]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  calc Nat.card {E : Setoid D // eqRel R ≤ E ∧ E ≤ eqRel P}
      = Nat.card {E : Setoid D // Setoid.ker ρ ≤ E ∧ E ≤ Setoid.ker (quotFiberMap R P ∘ ρ)} := by
        rw [e1, e2]
    _ = Nat.card {F : Setoid (Set.range R) // F ≤ Setoid.ker (quotFiberMap R P)} :=
        card_between ρ (rangeMk_surjective R) _
    _ = Nat.card (∀ s : Set.range P, Setoid {x : Set.range R // quotFiberMap R P x = s}) :=
        card_setoid_le_ker _
    _ = ∏ s : Set.range P, Nat.card (Setoid {x : Set.range R // quotFiberMap R P x = s}) :=
        Nat.card_pi
    _ = _ := Finset.prod_congr rfl fun s _ => by
        rw [card_setoid_eq_bell, card_fiber R P h s]

/-! ### Orbit factors -/

theorem orbitRel_iff {G : Type z} {E : Type q} [Group G] [MulAction G E] (a b : E) :
    (MulAction.orbitRel G E).r a b ↔ ∃ g : G, g • a = b := by
  refine MulAction.orbitRel_apply.trans (MulAction.mem_orbit_iff.trans ?_)
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- If the classes of `K(I,R)` are the orbits of `p`, then `K(I,R)` is the orbit factor. -/
theorem commonFactor_equiv_orbit {G : Type z} {E : Type q} [Group G] [MulAction G E] {X : Type v}
    {Y : Type w} (I : D → X) (R : D → Y) (p : D → E) (hp : Function.Surjective p)
    (h : ∀ a b, (commonSetoid I R).r a b ↔ ∃ g : G, g • p a = p b) :
    ∃ φ : CommonFactor I R ≃ MulAction.orbitRel.Quotient G E,
      ∀ d, φ (commonMap I R d) = Quotient.mk (MulAction.orbitRel G E) (p d) := by
  let φ0 : CommonFactor I R → MulAction.orbitRel.Quotient G E :=
    Quotient.lift (fun d => Quotient.mk (MulAction.orbitRel G E) (p d))
      (fun a b hab => Quotient.sound ((orbitRel_iff _ _).2 ((h a b).1 hab)))
  have hinj : Function.Injective φ0 := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := commonMap_surjective I R x
    obtain ⟨b, rfl⟩ := commonMap_surjective I R y
    exact (commonMap_eq_iff I R a b).2 ((h a b).2 ((orbitRel_iff _ _).1 (Quotient.exact hxy)))
  have hsurj : Function.Surjective φ0 := by
    intro c
    induction c using Quotient.inductionOn with
    | h e =>
      obtain ⟨d, rfl⟩ := hp e
      exact ⟨commonMap I R d, rfl⟩
  exact ⟨Equiv.ofBijective φ0 ⟨hinj, hsurj⟩, fun d => rfl⟩

theorem commonSetoid_iff_exists {G : Type z} [Group G] [MulAction G D] {X : Type v} {Y : Type w}
    (I : D → X) (R : D → Y) (hI : ∀ a b, I a = I b ↔ ∃ g : G, g • a = b)
    (hcond : ∀ (g : G) (d d' : D), R d = R d' → R (g • d) = R (g • d')) (a b : D) :
    (commonSetoid I R).r a b ↔ ∃ g : G, R (g • a) = R b := by
  let S : Setoid D :=
    ⟨fun a b => ∃ g : G, R (g • a) = R b,
      ⟨fun x => ⟨1, by rw [one_smul]⟩,
        fun ⟨g, h⟩ => ⟨g⁻¹, by
          have h' := hcond g⁻¹ _ _ h
          rw [inv_smul_smul] at h'
          exact h'.symm⟩,
        fun ⟨g, h1⟩ ⟨h, h2⟩ => ⟨h * g, by
          rw [mul_smul]
          exact (hcond h _ _ h1).trans h2⟩⟩⟩
  constructor
  · intro hab
    have hle : commonSetoid I R ≤ S := by
      refine sup_le ?_ ?_
      · intro x y hxy
        obtain ⟨g, rfl⟩ := (hI x y).1 hxy
        exact ⟨g, rfl⟩
      · intro x y hxy
        exact ⟨1, by rw [one_smul]; exact hxy⟩
    exact hle hab
  · rintro ⟨g, h⟩
    exact (commonSetoid I R).trans' (eqRel_le_commonSetoid_left I R ((hI a (g • a)).2 ⟨g, rfl⟩))
      (eqRel_le_commonSetoid_right I R h)

/-- The action of `G` on the attained image `R(D)` given by `g · R(d) = R(g d)`. -/
def inducedSMul (G : Type z) [Group G] [MulAction G D] {Y : Type v} (R : D → Y) :
    SMul G (Set.range R) :=
  ⟨fun g x => ⟨R (g • Classical.choose x.2), g • Classical.choose x.2, rfl⟩⟩

theorem inducedSMul_mk (G : Type z) [Group G] [MulAction G D] {Y : Type v} (R : D → Y)
    (hcond : ∀ (g : G) (d d' : D), R d = R d' → R (g • d) = R (g • d')) (g : G) (d : D) :
    (inducedSMul G R).smul g (⟨R d, d, rfl⟩ : Set.range R) = ⟨R (g • d), g • d, rfl⟩ :=
  Subtype.ext (hcond g _ _ (Classical.choose_spec (⟨R d, d, rfl⟩ : Set.range R).2))

def inducedMulAction (G : Type z) [Group G] [MulAction G D] {Y : Type v} (R : D → Y)
    (hcond : ∀ (g : G) (d d' : D), R d = R d' → R (g • d) = R (g • d')) :
    MulAction G (Set.range R) where
  toSMul := inducedSMul G R
  one_smul := by
    rintro ⟨_, d, rfl⟩
    show (inducedSMul G R).smul 1 (⟨R d, d, rfl⟩ : Set.range R) = _
    rw [inducedSMul_mk G R hcond]
    exact Subtype.ext (by simp)
  mul_smul := by
    rintro g h ⟨_, d, rfl⟩
    show (inducedSMul G R).smul (g * h) (⟨R d, d, rfl⟩ : Set.range R) =
      (inducedSMul G R).smul g ((inducedSMul G R).smul h (⟨R d, d, rfl⟩ : Set.range R))
    rw [inducedSMul_mk G R hcond, inducedSMul_mk G R hcond, inducedSMul_mk G R hcond]
    exact Subtype.ext (by simp [mul_smul])

/-! ### Affine action and affine reading -/

theorem smul_sub_smul {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (hg : ∀ g x, g • x = L g x + b g) (g : G) (x y : D) :
    g • x - g • y = L g (x - y) := by
  rw [hg g x, hg g y, map_sub]
  abel

theorem L_mul {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (hg : ∀ g x, g • x = L g x + b g) (g h : G) (x : D) :
    L (g * h) x = L g (L h x) := by
  calc L (g * h) x = (g * h) • x - (g * h) • 0 := by rw [smul_sub_smul L b hg, sub_zero]
    _ = g • (h • x) - g • (h • 0) := by rw [mul_smul, mul_smul]
    _ = L g (h • x - h • 0) := smul_sub_smul L b hg g _ _
    _ = L g (L h x) := by rw [smul_sub_smul L b hg, sub_zero]

theorem L_one {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (hg : ∀ g x, g • x = L g x + b g) (x : D) :
    L 1 x = x := by
  calc L 1 x = (1 : G) • x - (1 : G) • 0 := by rw [smul_sub_smul L b hg, sub_zero]
    _ = x := by rw [one_smul, one_smul, sub_zero]

/-- The linear part `L_g` of an affine action is invertible. -/
def affineEquiv {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (hg : ∀ g x, g • x = L g x + b g) (g : G) : D ≃ₗ[ℝ] D :=
  LinearEquiv.ofLinear (L g) (L g⁻¹)
    (LinearMap.ext fun x => by
      show L g (L g⁻¹ x) = x
      rw [← L_mul L b hg, mul_inv_cancel, L_one L b hg])
    (LinearMap.ext fun x => by
      show L g⁻¹ (L g x) = x
      rw [← L_mul L b hg, inv_mul_cancel, L_one L b hg])

theorem L_mem_saturation {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    {U : Type v} [AddCommGroup U] [Module ℝ U] (L : G → D →ₗ[ℝ] D) (b : G → D)
    (hg : ∀ g x, g • x = L g x + b g) (A : D →ₗ[ℝ] U) (g : G) (w : D)
    (hw : w ∈ kernelSaturation A L) : L g w ∈ kernelSaturation A L := by
  have h : kernelSaturation A L ≤ Submodule.comap (L g) (kernelSaturation A L) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, n, hn, rfl⟩
    show L g (L h n) ∈ kernelSaturation A L
    rw [← L_mul L b hg]
    exact Submodule.subset_span ⟨g * h, n, hn, rfl⟩
  exact h hw

theorem ker_le_saturation {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    {U : Type v} [AddCommGroup U] [Module ℝ U] (L : G → D →ₗ[ℝ] D) (b : G → D)
    (hg : ∀ g x, g • x = L g x + b g) (A : D →ₗ[ℝ] U) (n : D) (hn : n ∈ LinearMap.ker A) :
    n ∈ kernelSaturation A L :=
  Submodule.subset_span ⟨1, n, hn, (L_one L b hg n).symm⟩

/-- The saturation of the kernel consists of translations that do not change `k(I,R)`. -/
theorem saturation_le_translation {G : Type z} [Group G] [MulAction G D] [AddCommGroup D]
    [Module ℝ D] {X : Type v} {Y : Type w} [AddCommGroup Y] [Module ℝ Y] (I : D → X) (R : D → Y)
    (hI : ∀ a b, I a = I b ↔ ∃ g : G, g • a = b) (L : G → D →ₗ[ℝ] D) (b : G → D)
    (hg : ∀ g x, g • x = L g x + b g) (A : D →ₗ[ℝ] Y) (c : Y) (hR : ∀ x, R x = A x + c) :
    kernelSaturation A L ≤ P03.operationalTranslationSpace (commonMap I R) := by
  have hf : ∀ g x, commonMap I R (affineEquiv L b hg g x + b g) = commonMap I R x := by
    intro g x
    have e : affineEquiv L b hg g x + b g = g • x := (hg g x).symm
    rw [e]
    exact (commonMap_eq_iff I R _ _).2
      (eqRel_le_commonSetoid_left I R ((hI x (g • x)).2 ⟨g, rfl⟩).symm)
  have hA : ∀ x y, A x = A y → commonMap I R x = commonMap I R y := by
    intro x y hxy
    refine (commonMap_eq_iff I R _ _).2 (eqRel_le_commonSetoid_right I R ?_)
    show R x = R y
    rw [hR, hR, hxy]
  have hmain := (P03.operationalSaturation_iff A (affineEquiv L b hg) b (commonMap I R) hf).1 hA
  refine le_trans ?_ hmain
  refine le_sup_of_le_right (Submodule.span_mono ?_)
  rintro _ ⟨g, n, hn, rfl⟩
  exact ⟨g, n, hn, rfl⟩

/-- The classes of `K(I,R)` for an affine action and an affine reading. -/
theorem commonSetoid_iff_affine {G : Type z} [Group G] [MulAction G D] [AddCommGroup D]
    [Module ℝ D] {X : Type v} {Y : Type w} [AddCommGroup Y] [Module ℝ Y] (I : D → X) (R : D → Y)
    (hI : ∀ a b, I a = I b ↔ ∃ g : G, g • a = b) (L : G → D →ₗ[ℝ] D) (b : G → D)
    (hg : ∀ g x, g • x = L g x + b g) (A : D →ₗ[ℝ] Y) (c : Y) (hR : ∀ x, R x = A x + c)
    (a a' : D) :
    (commonSetoid I R).r a a' ↔ ∃ g : G, g • a - a' ∈ kernelSaturation A L := by
  have hW := saturation_le_translation I R hI L b hg A c hR
  have hLW := L_mem_saturation L b hg A
  have hrefl : ∀ x : D, ∃ g : G, g • x - x ∈ kernelSaturation A L := fun x =>
    ⟨1, by rw [one_smul, sub_self]; exact Submodule.zero_mem _⟩
  have hsymm : ∀ x y : D, (∃ g : G, g • x - y ∈ kernelSaturation A L) →
      ∃ g : G, g • y - x ∈ kernelSaturation A L := by
    rintro x y ⟨g, hxy⟩
    refine ⟨g⁻¹, ?_⟩
    have e : g⁻¹ • y - x = L g⁻¹ (y - g • x) := by
      rw [← smul_sub_smul L b hg g⁻¹ y (g • x), inv_smul_smul]
    rw [e]
    refine hLW g⁻¹ _ ?_
    rw [← neg_sub]
    exact Submodule.neg_mem _ hxy
  have htrans : ∀ x y z : D, (∃ g : G, g • x - y ∈ kernelSaturation A L) →
      (∃ g : G, g • y - z ∈ kernelSaturation A L) → ∃ g : G, g • x - z ∈ kernelSaturation A L := by
    rintro x y z ⟨g, h1⟩ ⟨h, h2⟩
    refine ⟨h * g, ?_⟩
    have e : (h * g) • x - z = L h (g • x - y) + (h • y - z) := by
      rw [← smul_sub_smul L b hg h (g • x) y, mul_smul]
      abel
    rw [e]
    exact Submodule.add_mem _ (hLW h _ h1) h2
  let S : Setoid D :=
    ⟨fun x y => ∃ g : G, g • x - y ∈ kernelSaturation A L,
      ⟨hrefl, fun {x y} h => hsymm x y h, fun {x y z} h1 h2 => htrans x y z h1 h2⟩⟩
  constructor
  · intro hab
    have hle : commonSetoid I R ≤ S := by
      refine sup_le ?_ ?_
      · intro x y hxy
        obtain ⟨g, rfl⟩ := (hI x y).1 hxy
        exact ⟨g, by rw [sub_self]; exact Submodule.zero_mem _⟩
      · intro x y hxy
        refine ⟨1, ?_⟩
        rw [one_smul]
        apply ker_le_saturation L b hg A
        have hxy' : R x = R y := hxy
        rw [hR, hR] at hxy'
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact add_right_cancel hxy'
    exact hle hab
  · rintro ⟨g, hw⟩
    have h1 : commonMap I R (a' + (1 : ℝ) • (g • a - a')) = commonMap I R a' := hW hw 1 a'
    have e : a' + (1 : ℝ) • (g • a - a') = g • a := by
      rw [one_smul]
      abel
    have h2 : commonMap I R (g • a) = commonMap I R a :=
      (commonMap_eq_iff I R _ _).2
        (eqRel_le_commonSetoid_left I R ((hI a (g • a)).2 ⟨g, rfl⟩).symm)
    rw [e] at h1
    exact (commonMap_eq_iff I R a a').1 (h2.symm.trans h1)

/-- The action of `G` on `D/W` induced by an affine action, for a `G`-invariant `W`. -/
def quotSMul {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (W : Submodule ℝ D)
    (hW : ∀ g, W ≤ Submodule.comap (L g) W) : SMul G (D ⧸ W) :=
  ⟨fun g q => Submodule.mapQ W W (L g) (hW g) q + Submodule.Quotient.mk (b g)⟩

theorem quotSMul_mk {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (hg : ∀ g x, g • x = L g x + b g) (W : Submodule ℝ D)
    (hW : ∀ g, W ≤ Submodule.comap (L g) W) (g : G) (x : D) :
    (quotSMul L b W hW).smul g (Submodule.Quotient.mk x : D ⧸ W) =
      Submodule.Quotient.mk (g • x) := by
  show Submodule.mapQ W W (L g) (hW g) (Submodule.Quotient.mk x) + Submodule.Quotient.mk (b g) = _
  rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_add, hg g x]

def quotMulAction {G : Type z} [Group G] [MulAction G D] [AddCommGroup D] [Module ℝ D]
    (L : G → D →ₗ[ℝ] D) (b : G → D) (hg : ∀ g x, g • x = L g x + b g) (W : Submodule ℝ D)
    (hW : ∀ g, W ≤ Submodule.comap (L g) W) : MulAction G (D ⧸ W) where
  toSMul := quotSMul L b W hW
  one_smul := fun q => by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      show (quotSMul L b W hW).smul 1 (Submodule.Quotient.mk x : D ⧸ W) = _
      rw [quotSMul_mk L b hg W hW, one_smul]
  mul_smul := fun g h q => by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      show (quotSMul L b W hW).smul (g * h) (Submodule.Quotient.mk x : D ⧸ W) =
        (quotSMul L b W hW).smul g ((quotSMul L b W hW).smul h (Submodule.Quotient.mk x : D ⧸ W))
      rw [quotSMul_mk L b hg W hW, quotSMul_mk L b hg W hW, quotSMul_mk L b hg W hW, mul_smul]

end
end LTIntRelease.LTInt.Ch4
