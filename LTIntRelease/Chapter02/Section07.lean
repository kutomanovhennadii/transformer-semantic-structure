/- Chapter 2, Section 2.7 of the paper: "Transfer of k-Equivalence and Finite Systems of Contexts".
Definitions 140, 146, 149, 151; Propositions 143, 144, 148; Theorems 145, 147; Lemma 153. -/
import LTIntRelease.Chapter02.Section07.Lemmas
import LTIntRelease.Chapter02.Revised.DepthExample

namespace LTIntRelease.LTInt.Ch2
open P01 P01R
noncomputable section
universe u v w t z

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ### Definition 140. Elementary context, depth, and k-equivalence -/

/- Definition 140: `P01R.IsContextN` and `P01R.GradedRec` in `Chapter02/Revised/Graded.lean`; see the
comment in `Section07/Definitions.lean`. -/

/-! ### Proposition 143. Characterization by depth -/

/-- Proposition 143. For elements `a, b` of an extended carrier of type `q`: 1. `a ≈^r_q b` holds
exactly when the observations of `a` and `b` agree in all contexts of depth at most `r`;
2. contextual equivalence is the intersection of the `k`-equivalences. -/
theorem characterization_by_depth (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) :
    -- 1. `≈^r` is coincidence of observations in all contexts of depth at most `r`
    (∀ (r : ℕ) (q : Q) (a b : Option (C q)), GradedRec S O r q a b ↔
      ∀ (t : Q) (D : Option (C q) → Option (C t)) (m : ℕ), m ≤ r → IsContextN S q t D m →
        (D a).map (O t) = (D b).map (O t)) ∧
    -- 2. `≈_q` is the intersection of the relations `≈^r_q`
    (∀ (q : Q) (a b : Option (C q)),
      ContextEquiv S O q a b ↔ ∀ r : ℕ, GradedRec S O r q a b) := by
  refine ⟨fun r q a b => gradedRec_iff_graded S O r q a b, fun q a b => ?_⟩
  rw [contextEquiv_iff_forall_graded]
  exact forall_congr' fun r => (gradedRec_iff_graded S O r q a b).symm

/-! ### Proposition 144. Transfer of k-equivalence -/

/-- Proposition 144. Let `f` be a constructor and `a_i ≈^{r+1} b_i` for all arguments. 1. The results
`f(a)` and `f(b)` are both defined or both undefined. 2. When they are defined, `f(a) ≈^r f(b)`. -/
theorem transfer_of_k_equivalence (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (r : ℕ)
    {q : Q} (f : S.Op q) (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, GradedRec S O (r + 1) (S.arg f i) (some (a i)) (some (b i))) :
    -- 1. both defined or both undefined
    (S.run f a).isSome = (S.run f b).isSome ∧
    -- 2. when defined, `f(a) ≈^r f(b)`
    ∀ x y : C q, S.run f a = some x → S.run f b = some y →
      GradedRec S O r q (some x) (some y) := by
  have hg := graded_congr S O f a b
    (fun i => (gradedRec_iff_graded S O (r + 1) _ _ _).mp (h i))
  refine ⟨graded_defined S O hg, fun x y hx hy => ?_⟩
  rw [hx, hy] at hg
  exact (gradedRec_iff_graded S O r q _ _).mpr hg

/-! ### Theorem 145. Stabilization and exact bound on depth -/

/-- Theorem 145. 1. `≈^{r+1} ⊆ ≈^r`. 2. If `≈^{r+1} = ≈^r` for all types, then `≈^s = ≈^r = ≈` for
all `s ≥ r`. 3. For finitely many types and finite carriers, with `n = ∑ |C_q|` and
`n₀ = ∑ |O_q(C_q)|`, one has `≈_q = ≈^{n-n₀}_q` on `C_q`. 4. The bound is attained: for each `n ≥ 2`
there is an algebra with one type, `|C| = n` and `n₀ = 1`, in which `≈^{n-2} ≠ ≈^{n-1} = ≈`. -/
theorem stabilization_exact_depth_bound (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) :
    -- 1. `≈^{r+1}_q ⊆ ≈^r_q`
    (∀ (r : ℕ) (q : Q) (a b : Option (C q)),
      GradedRec S O (r + 1) q a b → GradedRec S O r q a b) ∧
    -- 2. stabilization at one step gives stabilization forever, and equality with `≈`
    (∀ r : ℕ, (∀ (q : Q) (a b : Option (C q)),
        GradedRec S O (r + 1) q a b ↔ GradedRec S O r q a b) →
      ∀ s : ℕ, r ≤ s → ∀ (q : Q) (a b : Option (C q)),
        (GradedRec S O s q a b ↔ GradedRec S O r q a b) ∧
        (GradedRec S O r q a b ↔ ContextEquiv S O q a b)) ∧
    -- 3. on finite carriers the depth `n - n₀` suffices
    (∀ [Fintype Q] [∀ q, Finite (C q)], ∀ (q : Q) (a b : C q),
      ContextEquiv S O q (some a) (some b) ↔
        GradedRec S O ((∑ q, Nat.card (C q)) - ∑ q, Nat.card (Set.range (O q))) q
          (some a) (some b)) ∧
    -- 4. the bound is attained
    (∀ n : ℕ, 2 ≤ n → ∃ (S' : Signature.{0, 0, 0} Unit (fun _ : Unit => Fin n))
        (O' : ∀ _ : Unit, Fin n → Unit),
      Nat.card (Fin n) = n ∧ Nat.card (Set.range (O' ())) = 1 ∧
      (fun a b => GradedRec S' O' (n - 2) () a b) ≠ (fun a b => GradedRec S' O' (n - 1) () a b) ∧
      ∀ a b : Option (Fin n), GradedRec S' O' (n - 1) () a b ↔ ContextEquiv S' O' () a b) := by
  refine ⟨fun r q a b h => (gradedRec_iff_graded S O r q a b).mpr
      (graded_succ_le S O r ((gradedRec_iff_graded S O (r + 1) q a b).mp h)), ?_, ?_, ?_⟩
  · intro r hr s hrs q a b
    have hs : StableAt S O r := fun q a b => by
      rw [← gradedRec_iff_graded, ← gradedRec_iff_graded]
      exact hr q a b
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
    refine ⟨?_, ?_⟩
    · rw [gradedRec_iff_graded, gradedRec_iff_graded]
      exact stable_forever S O hs d q a b
    · rw [gradedRec_iff_graded]
      exact (stable_contextEquiv S O hs a b).symm
  · intro _ _ q a b
    rw [gradedRec_iff_graded]
    exact contextEquiv_iff_graded_bound S O (some a) (some b)
  · intro n hn
    obtain ⟨-, ho, hne, hnn, hall⟩ := DepthExample.depth_bound_attained n hn
    refine ⟨DepthExample.sig n, DepthExample.obs n, ?_, ?_, ?_, ?_⟩
    · simp
    · simpa [totalObs] using ho
    · intro heq
      have h := congrFun (congrFun heq (some ⟨0, by omega⟩)) (some ⟨1, by omega⟩)
      rw [gradedRec_iff_graded, gradedRec_iff_graded] at h
      exact hnn (h.mp hne)
    · intro a b
      rw [gradedRec_iff_graded]
      exact (hall a b).symm

/-! ### Definition 146. System of contexts and its equivalence -/

/- Definition 146: `ExprContextSystem` and `ExprContextSystem.Equiv` in `Section07/Definitions.lean` are
the system of contexts and its equivalence as in the paper. The theorems use the same system as a
family of maps: `P01R.ContextSystem`, `P01R.KEquiv` in `Chapter02/Revised/Graded.lean` and
`SufficientSystem` in `Section07/Definitions.lean`; the
equivalence and the sufficiency are the same. -/

/-! ### Theorem 147. Finite criterion of sufficiency of a system of contexts -/

/-- Theorem 147. 1. A system of contexts is sufficient if and only if its equivalence is preserved
by every elementary context. 2. For finitely many types, carriers, constructors and contexts of the
system, that condition is a finite enumeration: finitely many elementary checks, each of which is a
finite check of the finitely many contexts of the system. 3. For finitely many types, carriers and
constructors, the system of compositions of at most `n - n₀` elementary contexts is finite and
sufficient. -/
theorem finite_criterion_of_sufficiency (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) :
    -- 1. sufficiency is preservation of the equivalence by every elementary context
    (∀ K : ContextSystem S, SufficientSystem S O K ↔
      ∀ (q t : Q) (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
        ∀ a b : C q, KEquiv S O K q (some a) (some b) →
          KEquiv S O K t (E (some a)) (E (some b))) ∧
    -- 2. the condition of item 1 is checked by a finite enumeration
    (∀ [Finite Q] [∀ q, Finite (C q)] [∀ q, Finite (S.Op q)] (K : ContextSystem S),
      (∀ q, Finite (Σ r, {D : Option (C q) → Option (C r) // K.K q r D})) →
      Finite (ElementaryTest S) ∧
      ((∀ (q t : Q) (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
          ∀ a b : C q, KEquiv S O K q (some a) (some b) →
            KEquiv S O K t (E (some a)) (E (some b))) ↔
        ∀ τ : ElementaryTest S, τ.Holds O K) ∧
      ∀ q : Q, ∃ F : Finset (Σ r, Option (C q) → Option (C r)),
        (∀ c, c ∈ F ↔ K.K q c.1 c.2) ∧
        ∀ x y : Option (C q), KEquiv S O K q x y ↔
          ∀ c ∈ F, (c.2 x).map (O c.1) = (c.2 y).map (O c.1)) ∧
    -- 3. compositions of at most `n - n₀` elementary contexts: a finite sufficient system
    (∀ [Fintype Q] [∀ q, Finite (C q)] [∀ q, Finite (S.Op q)],
      (∀ q, Finite (Σ r, {D : Option (C q) → Option (C r) //
        (boundedSystem S ((∑ q, Nat.card (C q)) - ∑ q, Nat.card (Set.range (O q)))).K q r D})) ∧
      SufficientSystem S O
        (boundedSystem S ((∑ q, Nat.card (C q)) - ∑ q, Nat.card (Set.range (O q))))) := by
  refine ⟨fun K => sufficient_iff_elementary S O K, ?_, ?_⟩
  · intro _ _ _ K _
    exact ⟨finite_elementaryTest S, elementary_condition_iff_tests S O K,
      kEquiv_finite_check S O K⟩
  · intro _ _ _
    exact ⟨fun q => boundedSystem_finite_sigma S _ q, fun q a b => boundedSystem_sufficient S O q a b⟩

/-! ### Proposition 148. Finite separating subsystem -/

open Classical in
/-- Proposition 148. Let `X ⊆ C_q` meet exactly `k` classes of `≈_q` and let `r₀ = |O_q(X)|`. Then
there is a system `K'_q` of contexts that contains the identity context and at most `k - r₀`
additional contexts such that for `x, y ∈ X`, `x ≈_q y` holds exactly when `x` and `y` have the
same observations in all contexts of `K'_q`. -/
theorem finite_separating_subsystem (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    (X : Set (C q)) (k r₀ : ℕ) (hk : (classOf S O q '' X).encard = k)
    (hr : (O q '' X).encard = r₀) :
    ∃ K' : Finset (Ctx S q),
      -- the identity context belongs to the system
      Ctx.ident S q ∈ K' ∧
      -- at most `k - r₀` additional contexts
      (K'.erase (Ctx.ident S q)).card ≤ k - r₀ ∧
      -- the system separates exactly the classes met by `X`
      ∀ x ∈ X, ∀ y ∈ X, ContextEquiv S O q (some x) (some y) ↔
        ∀ c ∈ K', Ctx.obs S O c (some x) = Ctx.obs S O c (some y) := by
  classical
  obtain ⟨K, hid, hcard, hsep⟩ := exists_separating_system S O X k r₀ hk hr
  refine ⟨K, hid, ?_, fun x hx y hy => ⟨fun h c _ => ctx_obs_eq_of_equiv S O c h,
    hsep x hx y hy⟩⟩
  rw [Finset.card_erase_of_mem hid]
  omega

/-! ### Definition 149. Quotient structure of language and its covered part -/

/- Definition 149: `quotientSignature` and `coveredPart` in `Section07/Definitions.lean`, with the
induced observations `classObs` and operations `classOp` of `Section06/Definitions.lean` and the
signature of an element `P01R.signature` in `Chapter02/Revised/Graded.lean`. -/

/-! ### Definition 151. Semantic unit -/

/- Definition 151: `SemanticUnit`, `ExpressionSystem.valueOf`, `ExpressionSystem.expressedUnit` and
`ExpressionSystem.Expresses` in `Section07/Definitions.lean`. -/

/-! ### Lemma 153. Passage from a parse to the value of a unit -/

/-- Lemma 153. Let `E` be an expression system with the compositionality requirement of
Definition 128, and `O` observations on its contents. Let `φ_q(c) = [d_q(c)]` (`valueOf`). For every
syntactic constructor `f_X` (`g : E.SynOp q`, an operation `E.syn g`) with the corresponding semantic
constructor `f_S` (`E.semOf g`) and every admissible tuple `p` of its arguments with result `z`,
`φ(f_X(p)) = π(f_S(d(p))) = f̄_S(φ(p))`, so `φ` is a homomorphism on the admissible syntactic
constructions. Several syntactic constructors may correspond to one semantic constructor. -/
theorem passage_parse_to_unit_value {Alph : Type*} {World : Type*} {UseCtx : Type*}
    (E : ExpressionSystem Q Alph World UseCtx) {Yo : Q → Type t} (O : ∀ q, E.S q → Yo q)
    (hcomp : E.Compositional) {q : Q} (g : E.SynOp q)
    (p : ∀ i, E.X (E.sem.arg (E.semOf g) i)) (z : E.X q)
    (hz : E.syn g p = some z) :
    -- `φ(f_X(c)) = π(f_S(d(c)))`
    some (E.valueOf O q z) =
      (E.sem.run (E.semOf g) (fun i => E.d _ (p i))).map (classOf E.sem O q) ∧
    -- `π(f_S(d(c))) = f̄_S(φ(c))`
    (E.sem.run (E.semOf g) (fun i => E.d _ (p i))).map (classOf E.sem O q) =
      classOp E.sem O (E.semOf g) (fun i => E.valueOf O _ (p i)) := by
  refine ⟨?_, (classOp_classOf E.sem O (E.semOf g) (fun i => E.d _ (p i))).symm⟩
  rw [hcomp g p z hz]
  rfl

end

end LTIntRelease.LTInt.Ch2
