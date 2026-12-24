/- Chapter 2, Section 2.10 of the paper: "The Mass Algebra".
Definitions 168, 172, 175, 178; Theorem 170, Proposition 171, Proposition 174, Proposition 177,
Theorem 179, Corollary 180. -/
import LTIntRelease.Chapter02.Section10.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01 P01R
open scoped NNReal Matrix
noncomputable section
universe u v w t x

/-! ### Definition 168. Factor system and block mass -/

/- Definition 168: `FactorSystem`, `FactorSystem.Ψ`, `FactorSystem.blockVars`,
`FactorSystem.blockFactor`, `FactorSystem.IsInterface` and `FactorSystem.blockMass` in
`Section10/Definitions.lean`. -/

/-! ### Theorem 170. Factorization of the law through the block mass -/

/-- Theorem 170. Let `J = A ⊔ B`, let the continuation variable `Y_B` lie in `V_B \ V_A`, and let `I_A`
be an interface of the block `A` (it then contains `V_A ∩ V_B`, since the variables of `V_A ∩ V_B` enter
factors of `B`, outside `A`). The sum of `Ψ` over the assignments with `v(Y_B) = y` is the sum over the
values `i` of the interface of `m_A(i) k_c(i, y)` (the sum over `Val(I_A)` is the sum over the assignments
that agree with a reference assignment `o` outside `I_A`), and for a positive total mass the continuation
law is the normalized quotient. -/
theorem factorization_through_block_mass {Var : Type u} [Fintype Var] [DecidableEq Var]
    {X : Var → Type v} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    (F : FactorSystem.{u, v, w} Var X) (A B : Finset F.J) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (R IA : Finset Var) (hIA : F.IsInterface A R IA)
    (yB : Var) (hyB : yB ∈ F.blockVars B) (hyA : yB ∉ F.blockVars A) :
    -- 1. for each value `y` of the continuation variable
    (∀ (y : X yB) (o : ∀ x, X x), o yB = y →
      ∑ v ∈ univ.filter (fun v : ∀ x, X x => v yB = y), F.Ψ v =
        ∑ i ∈ fiber IA o, F.blockMass A IA i * F.kc B IA yB i y) ∧
    -- 2. for a positive total mass the continuation law is the normalized quotient
    (0 < ∑ v, F.Ψ v → ∀ (y : X yB) (o : ∀ x, X x), o yB = y →
      F.continuationLaw yB y =
        (∑ i ∈ fiber IA o, F.blockMass A IA i * F.kc B IA yB i y) /
          ∑ i ∈ fiber IA o, ∑ y' : X yB, F.blockMass A IA i * F.kc B IA yB i y') := by
  refine ⟨?_, ?_⟩
  · intro y o hoy
    exact F.sum_filter_eq A B hdisj hcov R IA hIA yB hyB hyA y o hoy
  · intro _ y o hoy
    exact F.continuationLaw_eq A B hdisj hcov R IA hIA yB hyB hyA y o hoy

/-! ### Proposition 171. Composition of blocks -/

/-- Proposition 171. Let `A₁, …, A_m ⊆ J` be pairwise disjoint blocks, `A = ⋃ A_l`, and let the interface
`I_{A_l}` contain all variables shared with factors outside `A_l` and the required outputs `R` of the
block `A` (`F.IsInterface (A_l) R (I l)`). Let `I_A` be the interface of `A` (`F.IsInterface A R IA`);
the formula needs that `I_{A_l}` contain the part `V_{A_l} ∩ I_A` of it (`hIO`), which holds
automatically when `I_A` consists of the variables shared with factors outside `A` and of the required
outputs, as in the proof of the paper.
1. The mass of the combined block is the product of the masses of the parts summed over `V' = ⋃ I_{A_l}`
   outside `I_A`.
2. For a constructor given by a nonnegative factor `ψ_{jF}` of the variables `t, s₁, …, s_m`, where the
   blocks have the roles `s_l` as the only shared variables, the mass of the parent block on `{t}` is
   `∑_{s₁,…,s_m} F(t, s₁, …, s_m) ∏ m_l(s_l)`. -/
theorem composition_of_blocks {Var : Type u} [Fintype Var] [DecidableEq Var]
    {X : Var → Type v} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    (F : FactorSystem.{u, v, w} Var X) {ι : Type t} [Fintype ι] [DecidableEq ι]
    (Al : ι → Finset F.J) (hdisj : ∀ l k, l ≠ k → Disjoint (Al l) (Al k)) :
    -- 1. the mass of the combined block
    (∀ (R IA : Finset Var) (I : ι → Finset Var), (∀ l, F.IsInterface (Al l) R (I l)) →
      F.IsInterface (univ.biUnion Al) R IA → (∀ l, F.blockVars (Al l) ∩ IA ⊆ I l) →
      ∀ i : ∀ x, X x, F.blockMass (univ.biUnion Al) IA i =
        ∑ u ∈ fiber ((univ.biUnion I) \ IA) i, ∏ l, F.blockMass (Al l) (I l) u) ∧
    -- 2. the mass of the parent block of a constructor
    (∀ (jF : F.J) (tv : Var) (s : ι → Var), (∀ l, jF ∉ Al l) →
      F.scope jF = insert tv (univ.image s) → (∀ l, s l ∈ F.blockVars (Al l)) →
      (∀ l, tv ∉ F.blockVars (Al l)) →
      (∀ l k, l ≠ k → Disjoint (F.blockVars (Al l)) (F.blockVars (Al k))) →
      ∀ o : ∀ x, X x, F.blockMass (insert jF (univ.biUnion Al)) {tv} o =
        ∑ u ∈ fiber (univ.image s) o, F.ψ jF u * ∏ l, F.blockMass (Al l) {s l} u) := by
  refine ⟨?_, ?_⟩
  · intro R IA I hI hIA hIO i
    have hIV : ∀ l, I l ⊆ F.blockVars (Al l) := fun l => (hI l).1
    have hshare : ∀ l k, l ≠ k → F.blockVars (Al l) ∩ F.blockVars (Al k) ⊆ I l := by
      intro l k hlk x hx
      obtain ⟨hxl, hxk⟩ := mem_inter.mp hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxk
      exact (hI l).2.1 x hxl ⟨j, Finset.disjoint_left.mp (hdisj k l (Ne.symm hlk)) hj, hxj⟩
    have h := P01R.block_composition (fun l => F.blockVars (Al l)) I IA hIV hIO hshare
      (fun l => F.blockFactor (Al l)) (fun l => F.dependsOn_blockFactor (Al l)) i
    unfold FactorSystem.blockMass
    rw [F.blockVars_biUnion, F.blockFactor_biUnion Al hdisj]
    exact h
  · intro jF tv s hjF hscope hs ht hdisjV o
    have hF : P01R.DependsOn (F.ψ jF) (insert tv (univ.image s)) := hscope ▸ F.dep jF
    have h := P01R.constructor_mass (fun l => F.blockVars (Al l)) s tv hs ht hdisjV
      (fun l => F.blockFactor (Al l)) (fun l => F.dependsOn_blockFactor (Al l)) (F.ψ jF) hF o
    have hnot : jF ∉ univ.biUnion Al := by
      simp only [mem_biUnion, mem_univ, true_and, not_exists]
      exact hjF
    unfold FactorSystem.blockMass
    rw [F.blockVars_insert, hscope, F.blockVars_biUnion, F.blockFactor_insert jF _ hnot,
      F.blockFactor_biUnion Al hdisj]
    exact h

/-! ### Definition 172. Kernel of a fragment and its operator -/

/- Definition 172: `FragmentKernel`, `FragmentKernel.operator`, `ProjRel`, `NonzeroMass`, `projSetoid`
and `ProjectiveObject` in `Section10/Definitions.lean`. -/

/-! ### Proposition 174. Fragment operators -/

/-- Proposition 174. Composition of fragment operators; well-definedness of the sequential composition on
projective objects; the sum of alternatives is not defined on projective objects. -/
theorem fragment_operators {S : Type u} {T : Type v} {U : Type w} [Fintype S] [Fintype T]
    [Fintype U] :
    -- 1. `Φ_L(Φ_K(π)) = Φ_{KL}(π)`
    (∀ (K : FragmentKernel S T) (L : FragmentKernel T U) (π : S → ℝ), IsDist π →
      0 < tot (π ᵥ* K.mat) → 0 < tot (π ᵥ* (K.comp L).mat) →
        0 < tot (K.operator π ᵥ* L.mat) ∧ L.operator (K.operator π) = (K.comp L).operator π) ∧
    -- 2. `[πK]` depends only on `[π]`, and `Φ_{λK} = Φ_K` for `λ > 0`
    (∀ (K : FragmentKernel S T) (m m' : S → ℝ), ProjRel m m' →
      ProjRel (m ᵥ* K.mat) (m' ᵥ* K.mat)) ∧
    (∀ (K : FragmentKernel S T) (c : ℝ) (hc : 0 < c) (π : S → ℝ),
      (K.smul c hc).operator π = K.operator π) ∧
    -- 3. the sum of alternatives is not defined on projective objects
    ((![1, 1] + ![1, 2] : Fin 2 → ℝ) = ![2, 3] ∧
      ((2 : ℝ) • ![1, 1] + ![1, 2] : Fin 2 → ℝ) = ![3, 4] ∧
      ProjRel (![1, 1] : Fin 2 → ℝ) ((2 : ℝ) • ![1, 1]) ∧
      ¬ ProjRel (![2, 3] : Fin 2 → ℝ) ![3, 4]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L π _ h1 h2
    exact P01R.fragOp_comp K.mat L.mat π h1 h2
  · rintro K m m' ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    rw [e]
    exact Matrix.vecMul_smul K.mat c m
  · intro K c hc π
    exact (P01R.fragOp_projective K.mat π hc).2
  · refine ⟨?_, ?_, ⟨2, two_pos, rfl⟩, ?_⟩
    · ext i; fin_cases i <;> norm_num
    · ext i; fin_cases i <;> norm_num
    · rintro ⟨c, -, e⟩
      exact P01R.projective_sum_undefined.2.2 ⟨c, e⟩

/-! ### Definition 175. Deterministic kernel -/

/- Definition 175: `detKernel` and `massAction` in `Section10/Definitions.lean` (the strict totalization
`f⁺` is the function `f : T → Option B` itself). -/

/-! ### Proposition 177. Linear form of constructors -/

/-- Proposition 177. The action `L_f` of a constructor on masses. -/
theorem linear_form_of_constructors :
    -- 1. `L_f e_a = e_{f⁺(a)}`
    (∀ {T : Type u} {B : Type v} [Fintype T] [DecidableEq T] [DecidableEq B]
      (f : T → Option B) (a : T), massAction f (Pi.single a 1) = Pi.single (f a) 1) ∧
    -- 2. the mass is preserved
    (∀ {T : Type u} {B : Type v} [Fintype T] [Fintype B] [DecidableEq B]
      (f : T → Option B) (m : T → ℝ≥0), ∑ b : Option B, massAction f m b = ∑ a, m a) ∧
    -- 3. the Boolean variant: the image of the indicator of a set `D`
    (∀ {T : Type u} {B : Type v} (f : T → Option B) (D : Set T),
      (∀ c : B, boolAction f D (some c) ↔ c ∈ {c : B | ∃ a ∈ D ∩ ctorDomain f, f a = some c}) ∧
      (boolAction f D none ↔ ¬ D ⊆ ctorDomain f)) ∧
    --    for `D = R ∩ ∏ A_i` (Definition 109) the image is the set `B = f[R ∩ Dom(f) ∩ ∏ A_i]`
    (∀ {k : ℕ} {A : Fin k → Type u} {B : Type v} (f : (∀ i, A i) → Option B)
      (R : Set (∀ i, A i)) (Ai : ∀ i, Set (A i)) (c : B),
      boolAction f (R ∩ {a | ∀ i, a i ∈ Ai i}) (some c) ↔
        c ∈ {c : B | ∃ a ∈ R ∩ ctorDomain f ∩ {a | ∀ i, a i ∈ Ai i}, f a = some c}) ∧
    -- 4. composition of constructors, `L_g L_f = L_{g⁺ ∘ f⁺}`
    (∀ {T : Type u} {B : Type v} {C : Type w} [Fintype T] [Fintype B] [DecidableEq B]
      [DecidableEq C] (f : T → Option B) (g : B → Option C) (m : T → ℝ≥0),
      massAction (strictExt g) (massAction f m) = massAction (fun a => strictExt g (f a)) m) ∧
    -- 5. independent operands
    (∀ {k : ℕ} {A : Fin k → Type u} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {B : Type v}
      [DecidableEq B] (f : (∀ i, A i) → Option B) (mi : ∀ i, A i → ℝ≥0) (b : Option B),
      massAction f (fun a => ∏ i, mi i (a i)) b =
        ∑ a ∈ univ.filter (fun a => f a = b), ∏ i, mi i (a i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T B _ _ _ f a
    funext b
    unfold massAction detKernel
    rw [Finset.sum_eq_single a]
    · by_cases h : f a = b
      · simp [h, Pi.single_apply]
      · simp [h, Pi.single_apply, Ne.symm h]
    · intro a' _ ha'
      simp [Pi.single_apply, ha']
    · intro h
      exact absurd (mem_univ a) h
  · intro T B _ _ _ f m
    unfold massAction detKernel
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  · intro T B f D
    refine ⟨fun c => ?_, ?_⟩
    · constructor
      · rintro ⟨a, ha, hfa⟩
        exact ⟨a, ⟨ha, by simp [ctorDomain, hfa]⟩, hfa⟩
      · rintro ⟨a, ⟨ha, _⟩, hfa⟩
        exact ⟨a, ha, hfa⟩
    · constructor
      · rintro ⟨a, ha, hfa⟩ hsub
        have := hsub ha
        simp [ctorDomain, hfa] at this
      · intro h
        rw [Set.not_subset] at h
        obtain ⟨a, ha, hna⟩ := h
        exact ⟨a, ha, by simpa [ctorDomain] using hna⟩
  · intro k A B f R Ai c
    constructor
    · rintro ⟨a, ⟨hR, hA⟩, hfa⟩
      exact ⟨a, ⟨⟨hR, by simp [ctorDomain, hfa]⟩, hA⟩, hfa⟩
    · rintro ⟨a, ⟨⟨hR, _⟩, hA⟩, hfa⟩
      exact ⟨a, ⟨hR, hA⟩, hfa⟩
  · intro T B C _ _ _ _ f g m
    funext c
    unfold massAction detKernel
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single (f a)]
    · simp [strictExt]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (mem_univ _) h
  · intro k A _ _ B _ f mi b
    unfold massAction detKernel
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp

/-! ### Definition 178. Mass algebra -/

/- Definition 178: `MassOp`, `massSignature`, `ClosedVal`, `IsMassContext` and `MassEquiv` in
`Section10/Definitions.lean`; the carriers, the observation and the homogeneity are the existing
`P01R.Mass`, `P01R.massObs` and `P01R.Homogeneous`. If all masses are constants, `MassEquiv` is the
contextual equivalence of Definition 134 (`massEquiv_univ_iff` in `Section10/Lemmas.lean`). -/

/-! ### Theorem 179. Congruence of the mass algebra -/

/-- Theorem 179. Let `≈` (`MassEquiv`) be the contextual equivalence of the mass algebra with a declared
subsignature `D` and declared constants `Cst`.
1. If every operation of the subsignature is positively homogeneous of degree one in each argument,
   then `m ≈ m'` if and only if `m' = λ m` for some `λ > 0` or `m = m' = 0`. The application of a kernel,
   the multiplication by a likelihood and the multilinear composition are such operations, so this holds
   for every subsignature without the sum of alternatives.
2. If the subsignature contains the sum of alternatives on a type `S` with `|S| ≥ 2`, and among the
   constants of type `S` there is a mass `n` linearly independent of a nonzero mass `m`, then
   `m ≉ λ m` for every `λ > 0`, `λ ≠ 1`. If all masses of type `S` are constants, then `≈` on this type
   is equality (here also the sum of alternatives on `S` belongs to the subsignature and `|S| ≥ 2`). -/
theorem mass_algebra_congruence {Q : Type u} (Sx : Q → Type v) [∀ q, Fintype (Sx q)]
    (D : ∀ q, Set (MassOp Sx q)) (Cst : ∀ q, Set (Mass Sx q)) :
    -- 1. homogeneous subsignature
    (P01R.Homogeneous (massSignature Sx D) →
      ∀ (q : Q) (m m' : Mass Sx q), MassEquiv Sx D Cst q m m' ↔
        (∃ c : ℝ≥0, 0 < c ∧ m' = c • m) ∨ (m = 0 ∧ m' = 0)) ∧
    --    the kernels, the likelihoods and the multilinear compositions are homogeneous
    ((∀ q : Q, MassOp.sum q ∉ D q) → P01R.Homogeneous (massSignature Sx D)) ∧
    -- 2. the subsignature contains the sum of alternatives
    (∀ S : Q, 2 ≤ Fintype.card (Sx S) → MassOp.sum S ∈ D S →
      (∀ (m n : Mass Sx S), m ≠ 0 → n ∈ Cst S →
        LinearIndependent ℝ ![fun s => (m s : ℝ), fun s => (n s : ℝ)] →
        ∀ c : ℝ≥0, 0 < c → c ≠ 1 → ¬ MassEquiv Sx D Cst S m (c • m)) ∧
      (Cst S = Set.univ → ∀ m m' : Mass Sx S, MassEquiv Sx D Cst S m m' ↔ m = m')) := by
  refine ⟨fun hS q m m' => massEquiv_homogeneous_iff hS q m m', homogeneous_of_no_sum, ?_⟩
  intro S h2 hsum
  refine ⟨?_, fun hC m m' => massEquiv_eq_of_univ hsum h2 hC m m'⟩
  intro m n hm hn hli c _ hc1
  have hind : ∀ a b : ℝ, (∀ s, a * (m s : ℝ) + b * (n s : ℝ) = 0) → a = 0 ∧ b = 0 := by
    intro a b hab
    refine LinearIndependent.pair_iff.mp hli a b ?_
    funext s
    simpa using hab s
  exact sum_not_equiv hsum hm hn hind hc1

/-! ### Corollary 180. Invariance of the composition of masses on the quotient -/

/-- Corollary 180. Suppose that a system of contexts `K` of the mass algebra (with the declared
subsignature `D`) satisfies the criterion of Theorem 147: its equivalence is preserved by every elementary
context.
1. The equivalence `≈^K` is preserved by every operation of the subsignature; in particular for a
   multilinear composition with kernel `L`.
2. The class of the result depends only on the classes of the operands, and the operations are well
   defined on the quotient of the mass algebra by `≈^K`. -/
theorem mass_composition_invariant_on_quotient {Q : Type u} (Sx : Q → Type v)
    [∀ q, Fintype (Sx q)] (D : ∀ q, Set (MassOp Sx q)) (K : ContextSystem (massSignature Sx D))
    (hK : ∀ q r (E : Option (Mass Sx q) → Option (Mass Sx r)),
      IsContextN (massSignature Sx D) q r E 1 → ∀ a b : Mass Sx q,
        KEquiv (massSignature Sx D) (massObs Sx) K q (some a) (some b) →
          KEquiv (massSignature Sx D) (massObs Sx) K r (E (some a)) (E (some b))) :
    -- 1. preservation by every operation of the subsignature
    (∀ (q : Q) (f : (massSignature Sx D).Op q) (a b : ∀ i, Mass Sx ((massSignature Sx D).arg f i)),
      (∀ i, KEquiv (massSignature Sx D) (massObs Sx) K _ (some (a i)) (some (b i))) →
        KEquiv (massSignature Sx D) (massObs Sx) K q ((massSignature Sx D).run f a)
          ((massSignature Sx D).run f b)) ∧
    --    in particular for a multilinear composition
    (∀ {qa qb qt : Q} (L : Sx qt → Sx qa → Sx qb → ℝ≥0), MassOp.multilinear L ∈ D qt →
      ∀ (mA mA' : Mass Sx qa) (mB mB' : Mass Sx qb),
        KEquiv (massSignature Sx D) (massObs Sx) K qa (some mA) (some mA') →
        KEquiv (massSignature Sx D) (massObs Sx) K qb (some mB) (some mB') →
          KEquiv (massSignature Sx D) (massObs Sx) K qt
            (some fun u => ∑ i, ∑ j, L u i j * mA i * mB j)
            (some fun u => ∑ i, ∑ j, L u i j * mA' i * mB' j)) ∧
    -- 2. the class of the result depends only on the classes of the operands
    (∀ (q : Q) (f : (massSignature Sx D).Op q) (a b : ∀ i, Mass Sx ((massSignature Sx D).arg f i)),
      (∀ i, Quotient.mk (kSetoid Sx D K _) (a i) = Quotient.mk (kSetoid Sx D K _) (b i)) →
        ((massSignature Sx D).run f a).map (Quotient.mk (kSetoid Sx D K q)) =
          ((massSignature Sx D).run f b).map (Quotient.mk (kSetoid Sx D K q))) ∧
    --    the operations are well defined on the quotient
    (∀ (q : Q) (f : (massSignature Sx D).Op q),
      ∃ g : (∀ i, Quotient (kSetoid Sx D K ((massSignature Sx D).arg f i))) →
          Option (Quotient (kSetoid Sx D K q)),
        ∀ a : ∀ i, Mass Sx ((massSignature Sx D).arg f i),
          g (fun i => Quotient.mk (kSetoid Sx D K _) (a i)) =
            ((massSignature Sx D).run f a).map (Quotient.mk (kSetoid Sx D K q))) := by
  have i1 : ∀ (q : Q) (f : (massSignature Sx D).Op q)
      (a b : ∀ i, Mass Sx ((massSignature Sx D).arg f i)),
      (∀ i, KEquiv (massSignature Sx D) (massObs Sx) K _ (some (a i)) (some (b i))) →
        KEquiv (massSignature Sx D) (massObs Sx) K q ((massSignature Sx D).run f a)
          ((massSignature Sx D).run f b) :=
    fun q f a b h => P01R.kEquiv_congr (massSignature Sx D) (massObs Sx) K hK f a b h
  have i3 : ∀ (q : Q) (f : (massSignature Sx D).Op q)
      (a b : ∀ i, Mass Sx ((massSignature Sx D).arg f i)),
      (∀ i, Quotient.mk (kSetoid Sx D K _) (a i) = Quotient.mk (kSetoid Sx D K _) (b i)) →
        ((massSignature Sx D).run f a).map (Quotient.mk (kSetoid Sx D K q)) =
          ((massSignature Sx D).run f b).map (Quotient.mk (kSetoid Sx D K q)) := by
    intro q f a b h
    have h1 := i1 q f a b (fun i => (Quotient.eq (r := kSetoid Sx D K _)).mp (h i))
    show (some (f.1.eval a)).map _ = (some (f.1.eval b)).map _
    simp only [Option.map_some']
    exact congrArg some (Quotient.sound h1)
  refine ⟨i1, ?_, i3, ?_⟩
  · intro qa qb qt L hL mA mA' mB mB' hA hB
    have h := i1 qt ⟨MassOp.multilinear L, hL⟩
      (fun i => match i with
        | ⟨0, _⟩ => mA
        | ⟨1, _⟩ => mB
        | ⟨k + 2, hk⟩ => absurd hk (Nat.not_lt.mpr (Nat.le_add_left 2 k)))
      (fun i => match i with
        | ⟨0, _⟩ => mA'
        | ⟨1, _⟩ => mB'
        | ⟨k + 2, hk⟩ => absurd hk (Nat.not_lt.mpr (Nat.le_add_left 2 k)))
      (fun i => match i with
        | ⟨0, _⟩ => hA
        | ⟨1, _⟩ => hB
        | ⟨k + 2, hk⟩ => absurd hk (Nat.not_lt.mpr (Nat.le_add_left 2 k)))
    exact h
  · intro q f
    refine ⟨fun x => ((massSignature Sx D).run f (fun i => (x i).out)).map
      (Quotient.mk (kSetoid Sx D K q)), ?_⟩
    intro a
    exact i3 q f _ a (fun i => Quotient.out_eq _)

end

end LTIntRelease.LTInt.Ch2
