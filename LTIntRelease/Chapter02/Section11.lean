/- Chapter 2, Section 2.11 of the paper: "Identification and the Predictive Factor".
Definition 182; Theorem 181, Proposition 184, Proposition 185, Proposition 186. -/
import LTIntRelease.Chapter02.Section11.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01 P01R
open scoped NNReal Matrix
noncomputable section
universe u v w t x y

/-! ### Theorem 181. Identification of the fragment operator -/

/-- Theorem 181. Identification of the fragment operator from the kernels with positive row sums on a
finite state set `S` with `|S| = n`.
1. `Φ_K = Φ_L` on all distributions if and only if `K = λ L` or all normalized rows of both kernels
   coincide with one distribution `r`; in the second case the row sums are not identified.
2. Equality at the `n(n+1)/2` points `π_i` and `(π_i + π_j)/2`, `i < j`, implies equality everywhere.
3. If the midpoints are chosen after the answers on the points `π_i`, `2n - 1` probes suffice: the `n` points
   `π_i` and at most `n - 1` midpoints. -/
theorem fragment_operator_identification {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    [LinearOrder S] (n : ℕ) (hn : Fintype.card S = n) :
    -- 1. the criterion, and the row sums in the second case
    (∀ K L : FragmentKernel S T, (∀ s, 0 < rowSum K.mat s) → (∀ s, 0 < rowSum L.mat s) →
      ((∀ π : S → ℝ, IsDist π → K.operator π = L.operator π) ↔
        (∃ c : ℝ, 0 < c ∧ K.mat = c • L.mat) ∨
          (∃ r : T → ℝ, IsDist r ∧ ∀ s, normRow K.mat s = r ∧ normRow L.mat s = r))) ∧
    (∀ r : T → ℝ, IsDist r → ∀ k k' : S → ℝ, (∀ s, 0 < k s) → (∀ s, 0 < k' s) →
      ∀ π : S → ℝ, IsDist π →
        fragOp (Matrix.of fun s t => k s * r t) π = fragOp (Matrix.of fun s t => k' s * r t) π) ∧
    -- 2. the `n(n+1)/2` points
    (n + (univ.filter (fun p : S × S => p.1 < p.2)).card = n * (n + 1) / 2) ∧
    (∀ (u : S → ℝ) (η : ℝ), (∀ s, 0 < u s) → ∑ s, u s = 1 → 0 < η → η < 1 →
      ∀ K L : FragmentKernel S T, (∀ s, 0 < rowSum K.mat s) → (∀ s, 0 < rowSum L.mat s) →
        (∀ i, K.operator (basePt u η i) = L.operator (basePt u η i)) →
        (∀ i j, i < j → K.operator ((1 / 2 : ℝ) • (basePt u η i + basePt u η j)) =
          L.operator ((1 / 2 : ℝ) • (basePt u η i + basePt u η j))) →
        ∀ π : S → ℝ, IsDist π → K.operator π = L.operator π) ∧
    -- 3. adaptive choice of the midpoints
    (∀ (u : S → ℝ) (η : ℝ), (∀ s, 0 < u s) → ∑ s, u s = 1 → 0 < η → η < 1 →
      ∃ ch : (S → T → ℝ) → Finset (S × S),
        (∀ a, (ch a).card ≤ n - 1 ∧ n + (ch a).card ≤ 2 * n - 1) ∧
        ∀ K L : FragmentKernel S T, (∀ s, 0 < rowSum K.mat s) → (∀ s, 0 < rowSum L.mat s) →
          (∀ i, K.operator (basePt u η i) = L.operator (basePt u η i)) →
          (∀ p ∈ ch (fun i => K.operator (basePt u η i)),
            K.operator ((1 / 2 : ℝ) • (basePt u η p.1 + basePt u η p.2)) =
              L.operator ((1 / 2 : ℝ) • (basePt u η p.1 + basePt u η p.2))) →
          ∀ π : S → ℝ, IsDist π → K.operator π = L.operator π) := by
  refine ⟨?_, ?_, card_points_181 n hn, ?_, ?_⟩
  · intro K L hK hL
    exact criterion_181 K L hK hL
  · intro r hr k k' hk hk' π hπ
    exact rowSums_not_identified r hr.2 k k' hk hk' hπ
  · intro u η hu hu1 hη0 hη1 K L hK hL hpts hmid
    exact points_181 u η hu hu1 hη0 hη1 K L hK hL hpts hmid
  · intro u η hu hu1 hη0 hη1
    obtain ⟨ch, hcard, h⟩ := adaptive_181 (T := T) n hn u η hu hu1 hη0 hη1
    refine ⟨ch, fun a => ⟨hcard a, ?_⟩, h⟩
    have h1 := hcard a
    omega

/-! ### Definition 182. Predictive factor -/

/- Definition 182: `FiniteLanguage.PredictiveSetting` and `FiniteLanguage.PredictiveSetting.S` in
`Section11/Definitions.lean`. -/

/-! ### Proposition 184. Universal property of the predictive factor -/

open Classical in
/-- Proposition 184. Let `h : X → H` be an arbitrary map.
1. All contextual laws are determined by the value of `h` if and only if `ker h ⊆ ker 𝖲`; equivalently,
   there is a unique `g : im h → im 𝖲` with `𝖲 = g ∘ h`.
2. For such `h`, `|im 𝖲| ≤ |im h|`.
3. For such `h` and any probability `ρ` on `X`, `H_ρ(𝖲(X)) ≤ H_ρ(h(X))`, with equality if and only if `h` and
   `𝖲` correspond one-to-one on the support of `ρ`.
The factor `𝖲` itself determines all contextual laws. -/
theorem predictive_factor_universal {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym}
    {N : ℕ} {Cfg PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (T : L.PredictiveSetting) :
    -- the factor itself determines all contextual laws
    (∃ G : (T.𝒞 → List Sym → ℝ) → T.𝒞 → List Sym → ℝ,
      ∀ (x : T.X) (c : T.𝒞), L.ctxLaw x.1 c.1 = G (T.S x) c) ∧
    ∀ {H : Type t} (h : T.X → H),
      -- 1. the criterion
      ((∃ G : H → T.𝒞 → List Sym → ℝ, ∀ (x : T.X) (c : T.𝒞), L.ctxLaw x.1 c.1 = G (h x) c) ↔
        ∀ x x' : T.X, h x = h x' → T.S x = T.S x') ∧
      -- 1. equivalently, the unique factorization
      ((∀ x x' : T.X, h x = h x' → T.S x = T.S x') ↔
        ∃! g : Set.range h → Set.range T.S, ∀ x, g ⟨h x, ⟨x, rfl⟩⟩ = ⟨T.S x, ⟨x, rfl⟩⟩) ∧
      ((∀ x x' : T.X, h x = h x' → T.S x = T.S x') →
        -- 2. the cardinality of the image
        Nat.card (Set.range T.S) ≤ Nat.card (Set.range h) ∧
        -- 3. the entropy
        ∀ ρ : T.X → ℝ, (∀ x, 0 ≤ ρ x) → ∑ x, ρ x = 1 →
          entImage ρ T.S ≤ entImage ρ h ∧
            (entImage ρ T.S = entImage ρ h ↔
              ∀ x x' : T.X, 0 < ρ x → 0 < ρ x' → T.S x = T.S x' → h x = h x')) := by
  classical
  refine ⟨⟨fun s => s, fun x c => rfl⟩, ?_⟩
  intro H h
  refine ⟨?_, ⟨fun hker => predictive_factor_unique T.S h hker, ?_⟩, fun hker =>
    ⟨predictive_factor_card T.S h hker, fun ρ hρ _ => predictive_factor_entropy ρ hρ T.S h hker⟩⟩
  swap
  · rintro ⟨g, hg, -⟩ x x' hxx'
    have e1 := congrArg Subtype.val (hg x)
    have e2 := congrArg Subtype.val (hg x')
    have e : (⟨h x, ⟨x, rfl⟩⟩ : Set.range h) = ⟨h x', ⟨x', rfl⟩⟩ := Subtype.ext hxx'
    exact e1.symm.trans ((congrArg (fun z => (g z).1) e).trans e2)
  constructor
  · rintro ⟨G, hG⟩ x x' hxx'
    funext c
    show L.ctxLaw x.1 c.1 = L.ctxLaw x'.1 c.1
    rw [hG x c, hG x' c, hxx']
  · intro hker
    obtain ⟨G, hG⟩ := (predictive_factor_iff T.S h).mpr hker
    exact ⟨fun η c => G η c, fun x c => congrFun (hG x) c⟩

/-! ### Proposition 185. Order of the three equivalences -/

/-- Proposition 185. Each prefix `x ∈ X` is assigned a declared content `𝐬(x) ∈ C_q`; let
`≡_attr` be the equality of the contents, `≡_ctx` the contextual congruence `≈_q` and `≡_law` the equality of
the predictive factors.
1. `≡_attr ⊆ ≡_ctx`.
2. If `p^c_x = G([𝐬(x)], c)`, then `≡_ctx ⊆ ≡_law`.
3. If for each context of a sufficient system `𝒦_q` there are `c_C ∈ 𝒞` and `Γ_C` with
   `O(C[𝐬(x)]) = Γ_C(p^{c_C}_x)`, then `≡_law ⊆ ≡_ctx`.
4. Without the conditions of items 2 and 3 the relations `≡_ctx` and `≡_law` are incomparable, and even
   `≡_attr ⊄ ≡_law`: in a language with three realizations there are prefixes with equal contents and
   different laws, and prefixes with equal laws and inequivalent contents (for the algebra with the carrier
   `Bool`, no operations and the identity observation). -/
theorem three_equivalences {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
    (A : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    {Sym : Type x} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg PT : Type y}
    {Fill : PT → Type y} (L : FiniteLanguage.{x, y, y} Sym eos N Cfg PT Fill)
    (T : L.PredictiveSetting) (sx : T.X → C q) :
    -- 1. `≡_attr ⊆ ≡_ctx`
    (∀ x x' : T.X, sx x = sx x' → ContextEquiv A O q (some (sx x)) (some (sx x'))) ∧
    -- 2. `≡_ctx ⊆ ≡_law`
    ((∃ G : Quotient (contextEquiv_setoid A O q) → T.𝒞 → List Sym → ℝ,
        ∀ (x : T.X) (c : T.𝒞), L.ctxLaw x.1 c.1 = G (Quotient.mk _ (sx x)) c) →
      ∀ x x' : T.X, ContextEquiv A O q (some (sx x)) (some (sx x')) → T.S x = T.S x') ∧
    -- 3. `≡_law ⊆ ≡_ctx`
    (∀ K : ContextSystem A,
      (∀ a b : C q, KEquiv A O K q (some a) (some b) ↔ ContextEquiv A O q (some a) (some b)) →
      (∀ r D, K.K q r D → ∃ (c : T.𝒞) (Γ : (List Sym → ℝ) → Option (Y r)), ∀ x : T.X,
        (D (some (sx x))).map (O r) = Γ (L.ctxLaw x.1 c.1)) →
      ∀ x x' : T.X, T.S x = T.S x' → ContextEquiv A O q (some (sx x)) (some (sx x'))) ∧
    -- 4. the relations are incomparable in general
    (∃ (L' : FiniteLanguage.{0, 0, 0} (Fin 3) (2 : Fin 3) 2 Unit Unit (fun _ => Unit))
        (T' : L'.PredictiveSetting),
      ∃ s : T'.X → Bool,
        (∃ x x' : T'.X, s x = s x' ∧ T'.S x ≠ T'.S x') ∧
        (∃ x x' : T'.X,
          ContextEquiv toySig (fun _ (b : Bool) => b) () (some (s x)) (some (s x')) ∧
            T'.S x ≠ T'.S x') ∧
        (∃ x x' : T'.X, T'.S x = T'.S x' ∧
          ¬ ContextEquiv toySig (fun _ (b : Bool) => b) () (some (s x)) (some (s x')))) := by
  refine ⟨fun x x' h => attr_sub_ctx A O sx h,
    fun hG x x' h => ctx_sub_law A O sx T.S hG h, ?_, example_185⟩
  intro K hK hexpr x x' h
  rw [← hK]
  intro r D hD
  obtain ⟨c, Γ, hΓ⟩ := hexpr r D hD
  rw [hΓ x, hΓ x', show L.ctxLaw x.1 c.1 = L.ctxLaw x'.1 c.1 from congrFun h c]

/-! ### Proposition 186. Linear identifiability of the joint distribution -/

/-- Proposition 186. Let `K_c`, `c ∈ 𝒞`, be column-stochastic matrices of size `m × |𝒮|` with
`p^c_x = K_c R(x)` (the continuation law `p^c_x` is taken on `m` fixed continuations `obs i`), let `ν` be a
probability on `𝒞` with `ν(c) > 0`, `V = span{R(x) - R₀}`, `V ≠ 0`, `σ = σ_min(𝖪|_V)`. If `σ > 0`, then the
Moore--Penrose pseudoinverse `P` of `𝖪|_V` exists and is unique, and for each `x ∈ X` and each tuple `q`
the vector `R̂ = R₀ + P(q - 𝖪 R₀)` satisfies `‖R̂ - R(x)‖₂ ≤ ‖q - 𝖪 R(x)‖ / σ`; for `q = 𝖲(x)` we get
`R̂ = R(x)`. -/
theorem linear_identifiability_of_joint {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym}
    {N : ℕ} {Cfg PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) (T : L.PredictiveSetting)
    {k : ℕ} {J : Fin k → Type v} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (F : Cfg × (Σ p : PT, Fill p) → ∀ i, J i) {m : ℕ} (obs : Fin m → List Sym)
    (K : T.𝒞 → Matrix (Fin m) (∀ i, J i) ℝ)
    (hKc : ∀ c, (∀ i j, 0 ≤ K c i j) ∧ ∀ j, ∑ i, K c i j = 1)
    (hp : ∀ (x : T.X) (c : T.𝒞),
      (fun i => L.ctxLaw x.1 c.1 (obs i)) = (K c).mulVec (L.jointDist F x.1))
    (ν : T.𝒞 → ℝ) (hν : (∀ c, 0 < ν c) ∧ ∑ c, ν c = 1)
    (R0 : (∀ i, J i) → ℝ) (hR0 : IsDist R0)
    (hV : Submodule.span ℝ (Set.range fun x : T.X => L.jointDist F x.1 - R0) ≠ ⊥)
    (hσ : 0 < smin ν K (Submodule.span ℝ (Set.range fun x : T.X => L.jointDist F x.1 - R0))) :
    (∃! P : (T.𝒞 → Fin m → ℝ) →ₗ[ℝ] ((∀ i, J i) → ℝ),
      IsMoorePenrose ν K (Submodule.span ℝ (Set.range fun x : T.X => L.jointDist F x.1 - R0)) P) ∧
    ∀ P : (T.𝒞 → Fin m → ℝ) →ₗ[ℝ] ((∀ i, J i) → ℝ),
      IsMoorePenrose ν K (Submodule.span ℝ (Set.range fun x : T.X => L.jointDist F x.1 - R0)) P →
      ∀ (x : T.X) (q : T.𝒞 → Fin m → ℝ),
        eucl (R0 + P (q - kmap K R0) - L.jointDist F x.1) ≤
          wnorm ν (q - kmap K (L.jointDist F x.1)) /
            smin ν K (Submodule.span ℝ (Set.range fun x : T.X => L.jointDist F x.1 - R0)) ∧
        (q = (fun c i => L.ctxLaw x.1 c.1 (obs i)) →
          R0 + P (q - kmap K R0) = L.jointDist F x.1) := by
  refine ⟨exists_unique_moorePenrose ν hν.1 K _ hσ, ?_⟩
  intro P hP x q
  have hν0 : ∀ c, 0 < ν c := hν.1
  have hRx : L.jointDist F x.1 - R0 ∈
      Submodule.span ℝ (Set.range fun x : T.X => L.jointDist F x.1 - R0) :=
    Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨h1, h2⟩ := identifiability_aux ν hν0 K _ hσ P hP R0 (L.jointDist F x.1) hRx q
  refine ⟨h1, fun hq => ?_⟩
  have hqK : q = kmap K (L.jointDist F x.1) := by
    rw [hq]
    funext c
    exact hp x c
  have h0 : P (q - kmap K (L.jointDist F x.1)) = 0 := by
    rw [hqK, sub_self, map_zero]
  exact sub_eq_zero.mp (h2.trans h0)

end

end LTIntRelease.LTInt.Ch2
