/- Chapter 3, Section 3.5 of the paper: "Regularity and the limits of classification".
Lemma 276; Theorem 278; Proposition 279; Proposition 281; Lemma 282; Theorem 283; Proposition 284;
Definition 287; Theorem 288; Proposition 289; Theorem 291.
The examples and remarks 277, 280, 285, 286 and the remark 290 (it is not used by Theorem 291) are not
formalized. -/
import LTIntRelease.Chapter03.Section05.Definitions
import LTIntRelease.Chapter03.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open scoped ContDiff
universe u v

/-- Lemma 276. Obstruction to a continuous complete classification. If the closure of one orbit
contains a point of another orbit, then a continuous invariant with values in a Hausdorff space takes
the same value on the two orbits, so it does not distinguish them. -/
theorem continuous_invariant_not_complete {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (hinv : ∀ (g : G) (x : X), f (g • x) = f x) (x y : X)
    (h : ∃ y' ∈ MulAction.orbit G y, y' ∈ closure (MulAction.orbit G x)) :
    f x = f y := by
  obtain ⟨y', hy', hycl⟩ := h
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hy'
  have h1 : f (g • y) ∈ closure (f '' MulAction.orbit G x) :=
    image_closure_subset_closure_image hf ⟨_, hycl, rfl⟩
  have h2 : f '' MulAction.orbit G x ⊆ {f x} := by
    rintro _ ⟨_, hz, rfl⟩
    obtain ⟨g', rfl⟩ := MulAction.mem_orbit_iff.1 hz
    exact hinv g' x
  have h3 := closure_minimal h2 isClosed_singleton h1
  rw [hinv] at h3
  exact (Set.mem_singleton_iff.1 h3).symm

/-- Theorem 278. Complete topological invariant of a prefix computation. Let `P, Q : W → W` be
continuous surjective quotient maps of a topological space `W` (in the paper `W` is the full real
space `D.StateSpace 0 n` and `P, Q` are prefix computations on it, for example
`fun x => Division.prefixSteps D n ℓ x z` of `Section01/Definitions.lean`). The relations
`P x = P y` and `Q x = Q y` coincide on all pairs if and only if there is a unique homeomorphism
`C : W → W` with `Q = C P`. -/
theorem prefix_topological_invariant {W : Type u} [TopologicalSpace W] (P Q : W → W)
    (hP : Topology.IsQuotientMap P) (hQ : Topology.IsQuotientMap Q) :
    (∀ x y, P x = P y ↔ Q x = Q y) ↔ ∃! C : W ≃ₜ W, ∀ x, Q x = C (P x) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_same_fibers P Q hP.surjective hQ.surjective h
    obtain ⟨h1, h2⟩ := equiv_continuous_of_quotient P Q hP hQ e he
    refine ⟨⟨e, h1, h2⟩, fun x => (he x).symm, ?_⟩
    intro C hC
    ext z
    obtain ⟨x, rfl⟩ := hP.surjective z
    exact ((hC x).symm.trans (he x).symm)
  · rintro ⟨C, hC, -⟩ x y
    rw [hC x, hC y]
    exact C.injective.eq_iff.symm

/-- Proposition 279. Residual step with a bounded increment. For a continuous bounded
`p : ℝ^D → ℝ^D` and `P x = x + p x`: (1) `P` is a proper continuous surjection and a quotient map
(the surjectivity uses Brouwer's fixed point theorem, taken as the hypothesis `hB`); (2) a finite
composition of such steps again has the form `x ↦ x + r x` with a continuous bounded `r`; (3) if `P`
and `Q = I + q` have the same equality relations, then the homeomorphism `C` of Theorem 278 exists, is
unique, and satisfies `‖C z - z‖ ≤ ‖p‖_∞ + ‖q‖_∞`. The statement is for general maps `x ↦ x + p x`;
the prefix computation of the paper on the full state space, `Division.prefixSteps D n ℓ · z`, is a
composition of such steps, and Item 2 shows that it again has this form. -/
theorem residual_bounded_increment (D : ℕ) (hB : BrouwerFixedPointTheorem D) :
    -- 1. proper continuous surjection and quotient map
    (∀ p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), Continuous p →
      (∃ M, ∀ x, ‖p x‖ ≤ M) →
        IsProperMap (fun x => x + p x) ∧ Function.Surjective (fun x => x + p x) ∧
          Topology.IsQuotientMap (fun x => x + p x)) ∧
    -- 2. a finite composition of such steps again has this form
    (∀ ps : List (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)),
      (∀ p ∈ ps, Continuous p ∧ ∃ M, ∀ x, ‖p x‖ ≤ M) →
        ∃ r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), Continuous r ∧
          (∃ M, ∀ x, ‖r x‖ ≤ M) ∧
          (ps.map (fun p => fun x => x + p x)).foldr (· ∘ ·) id = fun x => x + r x) ∧
    -- 3. the displacement of the homeomorphism of Theorem 278
    (∀ p q : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), Continuous p → Continuous q →
      (∃ M, ∀ x, ‖p x‖ ≤ M) → (∃ M, ∀ x, ‖q x‖ ≤ M) →
      (∀ x y, x + p x = y + p y ↔ x + q x = y + q y) →
        (∃! C : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D),
            ∀ x, x + q x = C (x + p x)) ∧
        ∀ C : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D),
          (∀ x, x + q x = C (x + p x)) →
            ∀ z, ‖C z - z‖ ≤ (⨆ x, ‖p x‖) + ⨆ x, ‖q x‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hb
    obtain ⟨M, hM⟩ := hb
    exact ⟨residual_isProperMap p hp M hM, residual_surjective hB p hp M hM,
      residual_isQuotientMap hB p hp M hM⟩
  · exact fun ps h => residual_comp_list ps h
  · intro p q hp hq hpM hqM hfib
    obtain ⟨M, hM⟩ := hpM
    obtain ⟨N, hN⟩ := hqM
    have hPq := residual_isQuotientMap hB p hp M hM
    have hQq := residual_isQuotientMap hB q hq N hN
    have hex := (prefix_topological_invariant (fun x => x + p x) (fun x => x + q x) hPq hQq).1 hfib
    refine ⟨hex, fun C hC z => ?_⟩
    exact residual_displacement p q ⟨M, hM⟩ ⟨N, hN⟩ (residual_surjective hB p hp M hM) C hC z

/-- Proposition 281. Invertibility of a residual step `P x = x + p x` on `ℝ^D`. (1) If `p` is
Lipschitz with constant `κ < 1`, then `P` is a homeomorphism with
`(1 - κ) ‖x - y‖ ≤ ‖P x - P y‖ ≤ (1 + κ) ‖x - y‖`. (2) If `p` is bounded and real-analytic and the
symmetric part of `I + Dp(x)` is positive semidefinite for all `x` (that is,
`⟪u + Dp(x) u, u⟫ ≥ 0`), then `P` is a homeomorphism (Brouwer's theorem, the hypothesis `hB`, is used
through Proposition 279); and it is not necessarily a diffeomorphism: for `D ≥ 1` there is such `p` whose
homeomorphism `P` has an inverse that is not differentiable at `P 0`. -/
theorem residual_invertible (D : ℕ) (hB : BrouwerFixedPointTheorem D) :
    -- 1. strict contraction
    (∀ (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (κ : NNReal), κ < 1 →
      LipschitzWith κ p →
        (∃ e : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D), ∀ x, e x = x + p x) ∧
        ∀ x y, (1 - (κ : ℝ)) * ‖x - y‖ ≤ ‖(x + p x) - (y + p y)‖ ∧
          ‖(x + p x) - (y + p y)‖ ≤ (1 + (κ : ℝ)) * ‖x - y‖) ∧
    -- 2. bounded analytic increment with a positive semidefinite symmetric part
    (∀ p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), (∃ M, ∀ x, ‖p x‖ ≤ M) →
      AnalyticOnNhd ℝ p Set.univ →
      (∀ x u, 0 ≤ (inner (u + fderiv ℝ p x u) u : ℝ)) →
        ∃ e : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D), ∀ x, e x = x + p x) ∧
    -- 2'. not necessarily a diffeomorphism
    (0 < D → ∃ p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∃ M, ∀ x, ‖p x‖ ≤ M) ∧ AnalyticOnNhd ℝ p Set.univ ∧
      (∀ x u, 0 ≤ (inner (u + fderiv ℝ p x u) u : ℝ)) ∧
      ∃ e : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D), (∀ x, e x = x + p x) ∧
        ¬ DifferentiableAt ℝ e.symm (e 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p κ hκ hp
    exact ⟨residual_contraction_homeo p κ hκ hp, fun x y => residual_contraction_bounds p κ hp x y⟩
  · exact fun p hb hA hpsd => residual_homeo_of_monotone hB p hb hA hpsd
  · exact fun hD => residual_counterexample hB hD

/-- Lemma 282. Complete two-sided invariant for a nonsurjective formation. For fixed input labels
`X n` and output labels `Y n` let two prefix trees of depth at most `N` be given by the formations
`P_n, P'_n` and the readings `R_n, R'_n`. The types of the roots, defined recursively from the leaves
by the label `(P_n^{-1}(z), R_n(z))` and the cardinal multiplicities of the types of the children, are
equal if and only if there are bijections `C_n` of the full domains of the states, consistent with the
truncations, with `P'_n = C_n P_n` and `R'_n C_n = R_n` (for `n ≤ N`). -/
theorem two_sided_prefix_tree {X Y : ℕ → Type u} (T T' : PrefixFormation X Y) (N : ℕ) :
    T.vtype N 0 T.rootVertex = T'.vtype N 0 T'.rootVertex ↔
      ∃ C : ∀ n, n ≤ N → T.Z n ≃ T'.Z n,
        (∀ n (h : n + 1 ≤ N) (w : T.Z (n + 1)),
          T'.parent n (C (n + 1) h w) = C n (by omega) (T.parent n w)) ∧
        (∀ n (h : n ≤ N) (x : X n), T'.P n x = C n h (T.P n x)) ∧
        (∀ n (h : n ≤ N) (z : T.Z n), T'.R n (C n h z) = T.R n z) :=
  PrefixFormation.vtype_root_iff T T' N

/-- Theorem 283. Functional criterion of regularity. Let `P, Q : O → ℝ^m` be surjections onto the
same finite-dimensional space and let `r` be a regularity (`0` for continuous, a natural number `k`,
`∞`, or `ω` for real analytic). (1) The equality `𝒜_r(P) = 𝒜_r(Q)` holds if and only if there is an
alignment `Q = C P` such that `C` and its inverse have the regularity `r`. (2) For this equality it is
enough that the coordinates of `Q` lie in `𝒜_r(P)` and the coordinates of `P` lie in `𝒜_r(Q)`. -/
theorem functional_regularity_criterion {O : Type u} {m : ℕ} (P Q : O → Fin m → ℝ)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) (r : WithTop ℕ∞) :
    -- 1. equality of the spaces of functions iff a regular alignment
    (regularReadings r P = regularReadings r Q ↔
      ∃ C : (Fin m → ℝ) ≃ (Fin m → ℝ), ContDiff ℝ r C ∧ ContDiff ℝ r C.symm ∧
        ∀ a, Q a = C (P a)) ∧
    -- 2. it suffices to check the coordinates
    ((∀ j, (fun a => Q a j) ∈ regularReadings r P) →
      (∀ j, (fun a => P a j) ∈ regularReadings r Q) →
        regularReadings r P = regularReadings r Q) := by
  have hcoord : ∀ (R : O → Fin m → ℝ) (j : Fin m), (fun a => R a j) ∈ regularReadings r R :=
    fun R j => ⟨fun y => y j, contDiff_apply ℝ ℝ j, rfl⟩
  refine ⟨⟨fun h => ?_, fun ⟨C, hC, hC', hPQ⟩ => regular_eq_of_align r C hC hC' hPQ⟩,
    fun h1 h2 => ?_⟩
  · exact regular_align_of_coords hP hQ r (fun j => by rw [h]; exact hcoord Q j)
      (fun j => by rw [← h]; exact hcoord P j)
  · obtain ⟨C, hC, hC', hPQ⟩ := regular_align_of_coords hP hQ r h1 h2
    exact regular_eq_of_align r C hC hC' hPQ

/-- Proposition 284. Rigidity of polynomial readings. Let `P, Q : O → ℝ^m` be surjections and `p ≥ 1`
(in the paper `O = ℝ^D`). The equality `𝒜^{≤p}(P) = 𝒜^{≤p}(Q)` holds if and only if `Q = C P` for an
invertible affine map `C` of `ℝ^m`. -/
theorem polynomial_readings_rigid {O : Type u} {m : ℕ} (P Q : O → Fin m → ℝ)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) (p : ℕ) (hp : 1 ≤ p) :
    polynomialReadings p P = polynomialReadings p Q ↔
      ∃ C : (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ), ∀ a, Q a = C (P a) :=
  ⟨polynomial_readings_affine P Q hP hQ p hp,
    fun ⟨C, hC⟩ => polynomial_readings_eq_of_affine P Q p C hC⟩

/- Definition 287: `fiberIdeal` (the ideal of equality of states, in the ring `smoothPairs E` of the
smooth functions on the pairs of inputs) in `Section05/Definitions.lean`. -/

/-- Theorem 288. Double filtration of smooth invariants. Let `P`, `P'` be smooth prefix computations
on the real space `E` with the finite coordinate families `κ`, `κ'` of the target, and `J(P)` the
ideal of equality of states (Definition 287). (1) If a smooth two-sided alignment connects them
(`P' = C P` and `P = C' P'` with smooth `C, C'`), then `J(P') = J(P)`. (2) For a smooth change `φ`
of the input coordinates, `J(P ∘ φ)` is the image of `J(P)` under the substitution `f ↦ f ∘ (φ × φ)`
of the pair of inputs. (3) For a family `P l i` of smooth prefix computations at the boundary `l` and
the first `i` positions, such that the state at the boundary `l + 1` is a smooth function of the state
at the boundary `l` (causality and smooth factorization through the preceding prefix) and the first `i`
positions are among the first `i + 1` positions (the restriction is a coordinate projection), the
inclusions `J_{l+1,i} ⊆ J_{l,i}` and `J_{l,i} ⊆ J_{l,i+1}` hold. -/
theorem double_filtration (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    -- 1. a smooth two-sided alignment preserves the ideal
    (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (P : E → κ → ℝ) (P' : E → κ' → ℝ)
      (C : (κ → ℝ) → (κ' → ℝ)) (C' : (κ' → ℝ) → (κ → ℝ)),
      ContDiff ℝ ∞ P → ContDiff ℝ ∞ P' → ContDiff ℝ ∞ C → ContDiff ℝ ∞ C' →
      (∀ x, P' x = C (P x)) → (∀ x, P x = C' (P' x)) → fiberIdeal P' = fiberIdeal P) ∧
    -- 2. transfer along a smooth change of input coordinates
    (∀ (E' : Type u) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (κ : Type) [Fintype κ]
      (P : E → κ → ℝ) (φ : E' → E) (hφ : ContDiff ℝ ∞ φ), ContDiff ℝ ∞ P →
      fiberIdeal (fun y => P (φ y)) =
        Ideal.map (pairPullback φ hφ) (fiberIdeal P)) ∧
    -- 3. the inclusions in depth and in width
    (∀ (κ : ℕ → ℕ → Type) [∀ l i, Fintype (κ l i)] (P : ∀ l i, E → κ l i → ℝ),
      (∀ l i, ContDiff ℝ ∞ (P l i)) →
      (∀ l i, ∃ G : (κ l i → ℝ) → (κ (l + 1) i → ℝ), ContDiff ℝ ∞ G ∧
        ∀ x, P (l + 1) i x = G (P l i x)) →
      (∀ l i, ∃ e : κ l i → κ l (i + 1), ∀ x j, P l i x j = P l (i + 1) x (e j)) →
      ∀ l i, fiberIdeal (P (l + 1) i) ≤ fiberIdeal (P l i) ∧
        fiberIdeal (P l i) ≤ fiberIdeal (P l (i + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ κ' _ _ P P' C C' hP hP' hC hC' h1 h2
    exact le_antisymm (fiberIdeal_le_of_factor P P' hP C hC h1)
      (fiberIdeal_le_of_factor P' P hP' C' hC' h2)
  · intro E' _ _ κ _ P φ hφ hP
    exact fiberIdeal_comp P hP φ hφ
  · intro κ _ P hP hG hw l i
    obtain ⟨G, hG', hGe⟩ := hG l i
    obtain ⟨e, he⟩ := hw l i
    exact ⟨fiberIdeal_le_of_factor (P l i) (P (l + 1) i) (hP l i) G hG' hGe,
      fiberIdeal_le_of_coords (P l i) (P l (i + 1)) e he⟩

/-- Proposition 289. Joint continuous lift. Let the prefix `P θ : ℝ^D → ℝ^D` be jointly continuous in
`(θ, x)` and surjective in `x`, with the deviation `‖P θ x - x‖` bounded uniformly in `x` on every
compact set of parameters. Let a continuous action `T` of the group `A` on the parameter space
(a metric space) preserve the equality relations of the prefix. Then the maps `C a θ`, defined by
`C a θ (P θ x) = P (T a θ) x`, (1) are uniquely defined and jointly continuous in `(a, θ, z)`, and
(2) satisfy the cocycle identity `C (a b) θ = C a (T b θ) ∘ C b θ`. The statement is for one boundary
`l` (that is, one prefix `P θ`, for example `Division.prefixSteps D n ℓ · z` with the parameters in
`θ`; the statement uses only the listed properties). Preservation of the terminal function is not needed and is
not assumed. -/
theorem joint_continuous_lift {A Θ : Type*} [Group A] [TopologicalSpace A] [MetricSpace Θ] (D : ℕ)
    (P : Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hP : Continuous (fun z : Θ × EuclideanSpace ℝ (Fin D) => P z.1 z.2))
    (hPs : ∀ θ, Function.Surjective (P θ))
    (hbd : ∀ K : Set Θ, IsCompact K → ∃ M, ∀ θ ∈ K, ∀ x, ‖P θ x - x‖ ≤ M)
    (T : A → Θ → Θ) (hTc : Continuous (fun z : A × Θ => T z.1 z.2))
    (hT : ∀ a b θ, T (a * b) θ = T a (T b θ))
    (hfib : ∀ a θ x y, P θ x = P θ y → P (T a θ) x = P (T a θ) y) :
    -- 1. unique definition and joint continuity
    (∃ C : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∀ a θ x, C a θ (P θ x) = P (T a θ) x) ∧
      (∀ C' : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
        (∀ a θ x, C' a θ (P θ x) = P (T a θ) x) → C' = C) ∧
      Continuous (fun z : A × Θ × EuclideanSpace ℝ (Fin D) => C z.1 z.2.1 z.2.2)) ∧
    -- 2. the cocycle identity
    (∀ C : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∀ a θ x, C a θ (P θ x) = P (T a θ) x) →
        ∀ a b θ, C (a * b) θ = C a (T b θ) ∘ C b θ) :=
  joint_lift_main P hP hPs hbd T hTc hT hfib

/-- Theorem 291. Condition of actual integration. Let `v` be a field on the parameter space `H` with a
local flow `T_t` (`LocalFlow`), `P l : H → O → W l` the prefix computations at the boundaries
`l = 0, …, L` (differentiable in the parameters), `V l = D_θ P l [v]` their velocities
(`prefixVelocity`). (1) If the flow has a lift `C l t θ` that is differentiable in `t` at `0`
(`C l t θ (P l θ x) = P l (T_t θ) x`) and fixes the terminal function, then
`V l θ x = u l θ (P l θ x)` for some `u` at each boundary and `V L = 0`. (2) A factorization
`V l θ x = u θ (P l θ x)` exists if and only if `V l θ` is constant on each fiber of `P l θ`.
(3) If the prefixes are surjective in `x`, are linked by the blocks `Fb`, the factorization holds with a
continuous `u l` that is locally Lipschitz in the state locally uniformly in the parameter, and
`V L = 0`, then for each `θ` and each `t` of the interval of the flow the fibers of `P l` at `θ` and at
`T_t θ` coincide, and there are invertible maps `C l` with `C l (P l θ x) = P l (T_t θ) x` that commute
with the blocks and fix the terminal function; if `P l θ` and `P l (T_t θ)` are quotient maps, `C l`
is a homeomorphism. -/
theorem actual_integration {H O : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace O]
    (v : H → H) (F : LocalFlow v) (L : ℕ) {W : ℕ → Type u} [∀ l, NormedAddCommGroup (W l)]
    [∀ l, NormedSpace ℝ (W l)] (P : ∀ l, H → O → W l)
    (hdiff : ∀ l θ x, DifferentiableAt ℝ (fun θ' => P l θ' x) θ) :
    -- 1. necessary condition for a differentiable lift
    (∀ C : ∀ l, ℝ → H → W l → W l,
      (∀ l ≤ L, ∀ θ, ∀ t ∈ F.dom θ, ∀ x, C l t θ (P l θ x) = P l (F.T t θ) x) →
      (∀ l ≤ L, ∀ θ z, DifferentiableAt ℝ (fun t => C l t θ z) 0) →
      (∀ θ, ∀ t ∈ F.dom θ, ∀ x, P L (F.T t θ) x = P L θ x) →
        (∃ u : ∀ l, H → W l → W l, ∀ l ≤ L, ∀ θ x,
          prefixVelocity (P l) v θ x = u l θ (P l θ x)) ∧
        ∀ θ x, prefixVelocity (P L) v θ x = 0) ∧
    -- 2. the factorization is constancy on the fibers
    (∀ l, (∃ u : H → W l → W l, ∀ θ x, prefixVelocity (P l) v θ x = u θ (P l θ x)) ↔
      ∀ θ x y, P l θ x = P l θ y → prefixVelocity (P l) v θ x = prefixVelocity (P l) v θ y) ∧
    -- 3. the lift of the flow to invertible interblock alignments
    (∀ (Fb : ∀ l, H → W l → W (l + 1)),
      (∀ l < L, ∀ θ x, P (l + 1) θ x = Fb l θ (P l θ x)) →
      (∀ l ≤ L, ∀ θ, Function.Surjective (P l θ)) →
      ∀ u : ∀ l, H → W l → W l,
      (∀ l ≤ L, ∀ θ x, prefixVelocity (P l) v θ x = u l θ (P l θ x)) →
      (∀ l ≤ L, Continuous (fun p : H × W l => u l p.1 p.2)) →
      (∀ l ≤ L, LocallyLipschitzInState (u l)) →
      (∀ θ x, prefixVelocity (P L) v θ x = 0) →
      ∀ θ, ∀ t ∈ F.dom θ,
        (∀ l ≤ L, ∀ x y, P l θ x = P l θ y ↔ P l (F.T t θ) x = P l (F.T t θ) y) ∧
        ∃ C : ∀ l, l ≤ L → W l ≃ W l,
          (∀ l (hl : l ≤ L) x, C l hl (P l θ x) = P l (F.T t θ) x) ∧
          (∀ l (hl : l < L) z, C (l + 1) hl (Fb l θ z) = Fb l (F.T t θ) (C l (by omega) z)) ∧
          (∀ z, C L le_rfl z = z) ∧
          (∀ l (hl : l ≤ L), Topology.IsQuotientMap (P l θ) →
            Topology.IsQuotientMap (P l (F.T t θ)) →
              Continuous (C l hl) ∧ Continuous (C l hl).symm)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC _ hfix
    exact lift_necessary F L P hdiff C hC hfix
  · intro l
    constructor
    · rintro ⟨u, hu⟩ θ x y hxy
      rw [hu θ x, hu θ y, hxy]
    · intro h
      have hu : ∀ θ, ∃ uθ : W l → W l,
          ∀ x, prefixVelocity (P l) v θ x = uθ (P l θ x) := fun θ =>
        (factors_iff_constant (P l θ) (prefixVelocity (P l) v θ)).2 (h θ)
      choose u hu using hu
      exact ⟨u, hu⟩
  · intro Fb hFb hsurj u hu _ hlip hV θ t ht
    exact lift_exists F L P hdiff Fb hFb hsurj u hu hlip hV θ ht

end

end LTIntRelease.LTInt.Ch3
