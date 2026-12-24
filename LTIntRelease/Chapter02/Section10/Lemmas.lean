/- Auxiliary lemmas for the proofs of Section 2.10 of the paper. They are not statements of the paper;
the statements are in `Section10.lean`. -/
import LTIntRelease.Chapter02.Section10.Definitions

namespace LTIntRelease.LTInt.Ch2
open Finset P01 P01R
open scoped NNReal
noncomputable section
universe u v w t

/-! ### Factor systems -/

section Factor
variable {Var : Type u} [Fintype Var] [DecidableEq Var] {X : Var → Type v}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

/-- A sum over a fibre of a function that does not depend on the coordinate `y ∉ s` does not change when the
reference assignment changes at `y`. -/
theorem sum_fiber_update {K : Type*} [AddCommMonoid K] {s : Finset Var} {y : Var} (hy : y ∉ s)
    (g : (∀ x, X x) → K) (hg : ∀ u a, g (Function.update u y a) = g u) (o : ∀ x, X x) (a : X y) :
    ∑ u ∈ fiber s (Function.update o y a), g u = ∑ u ∈ fiber s o, g u := by
  refine Finset.sum_nbij' (fun u => Function.update u y (o y)) (fun u => Function.update u y a)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_fiber] at hu ⊢
    intro x hx
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simp [Function.update_of_ne hxy, hu x hx]
  · intro u hu
    rw [mem_fiber] at hu ⊢
    intro x hx
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simp [Function.update_of_ne hxy, hu x hx]
  · intro u hu
    rw [mem_fiber] at hu
    funext x
    rcases eq_or_ne x y with rfl | hxy
    · simp [hu x hy]
    · simp [Function.update_of_ne hxy]
  · intro u hu
    rw [mem_fiber] at hu
    funext x
    rcases eq_or_ne x y with rfl | hxy
    · simp [hu x hy]
    · simp [Function.update_of_ne hxy]
  · intro u _
    rw [hg]

namespace FactorSystem
variable (F : FactorSystem.{u, v, w} Var X)

theorem dependsOn_blockFactor (A : Finset F.J) :
    P01R.DependsOn (F.blockFactor A) (F.blockVars A) :=
  dependsOn_prod A (fun j hj => (F.dep j).mono (Finset.subset_biUnion_of_mem F.scope hj))

theorem blockMass_update (A : Finset F.J) (I : Finset Var) (y : Var) (hy : y ∉ F.blockVars A)
    (u : ∀ x, X x) (a : X y) : F.blockMass A I (Function.update u y a) = F.blockMass A I u := by
  have h := sumOut_dependsOn_of (s := F.blockVars A \ I) (F.dependsOn_blockFactor A)
  refine h _ _ (fun x hx => ?_)
  have hxy : x ≠ y := fun e => hy (e ▸ (mem_sdiff.mp hx).1)
  simp [Function.update_of_ne hxy]

theorem kc_update (B : Finset F.J) (IA : Finset Var) (yB : Var) (u : ∀ x, X x) (a y : X yB) :
    F.kc B IA yB (Function.update u yB a) y = F.kc B IA yB u y := by
  unfold kc
  rw [Function.update_idem]

theorem blockVars_biUnion {ι : Type*} [Fintype ι] (Al : ι → Finset F.J) :
    F.blockVars (univ.biUnion Al) = univ.biUnion (fun l => F.blockVars (Al l)) := by
  unfold blockVars
  rw [Finset.biUnion_biUnion]

theorem blockFactor_biUnion {ι : Type*} [Fintype ι] (Al : ι → Finset F.J)
    (hdisj : ∀ l k, l ≠ k → Disjoint (Al l) (Al k)) :
    F.blockFactor (univ.biUnion Al) = fun v => ∏ l, F.blockFactor (Al l) v := by
  funext v
  unfold blockFactor
  rw [Finset.prod_biUnion (fun l _ k _ hlk => hdisj l k hlk)]

theorem blockVars_insert (jF : F.J) (A : Finset F.J) :
    F.blockVars (insert jF A) = F.scope jF ∪ F.blockVars A := by
  unfold blockVars
  rw [Finset.biUnion_insert]

theorem blockFactor_insert (jF : F.J) (A : Finset F.J) (h : jF ∉ A) :
    F.blockFactor (insert jF A) = fun v => F.ψ jF v * F.blockFactor A v := by
  funext v
  unfold blockFactor
  rw [Finset.prod_insert h]

/-- Item 1 of Theorem 170. -/
theorem sum_filter_eq (A B : Finset F.J) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (R IA : Finset Var) (hIA : F.IsInterface A R IA) (yB : Var) (hyB : yB ∈ F.blockVars B)
    (hyA : yB ∉ F.blockVars A) (y : X yB) (o : ∀ x, X x) (hoy : o yB = y) :
    ∑ v ∈ univ.filter (fun v : ∀ x, X x => v yB = y), F.Ψ v =
      ∑ i ∈ fiber IA o, F.blockMass A IA i * F.kc B IA yB i y := by
  subst hoy
  have hΨ : ∀ v, F.Ψ v = F.blockFactor A v * F.blockFactor B v := by
    intro v
    unfold Ψ blockFactor
    rw [← Finset.prod_union hdisj, hcov]
  have hcover : ∀ x, x ∈ F.blockVars A ∨ x ∈ F.blockVars B := by
    intro x
    obtain ⟨j, hj⟩ := F.cover x
    have hjAB : j ∈ A ∪ B := by rw [hcov]; exact mem_univ j
    rcases mem_union.mp hjAB with h | h
    · exact Or.inl (mem_biUnion.mpr ⟨j, h, hj⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨j, h, hj⟩)
  have hshare : F.blockVars A ∩ F.blockVars B ⊆ IA := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxB
    exact hIA.2.1 x hxA ⟨j, Finset.disjoint_right.mp hdisj hj, hxj⟩
  have key := P01R.block_factorization (F.blockVars A) (F.blockVars B) IA yB hcover hIA.1 hshare
    hyB hyA (F.blockFactor A) (F.blockFactor B) (F.dependsOn_blockFactor A)
    (F.dependsOn_blockFactor B) o
  have hyI : yB ∉ IA := fun h => hyA (hIA.1 h)
  rw [Finset.sum_congr rfl (fun v _ => hΨ v), key]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have h1 : u yB = o yB := (mem_fiber.mp hu) yB hyI
  have h2 : Function.update u yB (o yB) = u := by
    calc Function.update u yB (o yB) = Function.update u yB (u yB) := by rw [h1]
      _ = u := Function.update_eq_self _ _
  unfold blockMass kc
  rw [h2]

/-- Item 2 of Theorem 170. -/
theorem continuationLaw_eq (A B : Finset F.J) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (R IA : Finset Var) (hIA : F.IsInterface A R IA) (yB : Var) (hyB : yB ∈ F.blockVars B)
    (hyA : yB ∉ F.blockVars A) (y : X yB) (o : ∀ x, X x) (hoy : o yB = y) :
    F.continuationLaw yB y =
      (∑ i ∈ fiber IA o, F.blockMass A IA i * F.kc B IA yB i y) /
        ∑ i ∈ fiber IA o, ∑ y' : X yB, F.blockMass A IA i * F.kc B IA yB i y' := by
  have hyI : yB ∉ IA := fun h => hyA (hIA.1 h)
  have hden : ∑ v, F.Ψ v =
      ∑ i ∈ fiber IA o, ∑ y' : X yB, F.blockMass A IA i * F.kc B IA yB i y' := by
    calc ∑ v, F.Ψ v
        = ∑ y' : X yB, ∑ v ∈ univ.filter (fun v : ∀ x, X x => v yB = y'), F.Ψ v :=
          (Finset.sum_fiberwise (Finset.univ : Finset (∀ x, X x)) (fun v => v yB) F.Ψ).symm
      _ = ∑ y' : X yB, ∑ i ∈ fiber IA o, F.blockMass A IA i * F.kc B IA yB i y' := by
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [F.sum_filter_eq A B hdisj hcov R IA hIA yB hyB hyA y' (Function.update o yB y')
            (by simp)]
          exact sum_fiber_update hyI (fun i => F.blockMass A IA i * F.kc B IA yB i y')
            (fun u a => by
              simp only [F.blockMass_update A IA yB hyA u a, F.kc_update B IA yB u a]) o y'
      _ = ∑ i ∈ fiber IA o, ∑ y' : X yB, F.blockMass A IA i * F.kc B IA yB i y' :=
          Finset.sum_comm
  unfold continuationLaw
  rw [F.sum_filter_eq A B hdisj hcov R IA hIA yB hyB hyA y o hoy, hden]

end FactorSystem
end Factor

/-! ### Mass algebra -/

section MassLemmas
variable {Q : Type u} {Sx : Q → Type v} [∀ q, Fintype (Sx q)]
variable {D : ∀ q, Set (MassOp Sx q)} {Cst : ∀ q, Set (Mass Sx q)}

/-- The application of a kernel, the multiplication by a likelihood and the multilinear composition are
homogeneous of degree one in each argument. -/
theorem massOp_eval_scale {q : Q} (f : MassOp Sx q) (hf : f ≠ MassOp.sum q)
    (a : ∀ i : Fin f.arity, Mass Sx (f.arg i)) (j : Fin f.arity) (c : ℝ≥0) (x : Mass Sx (f.arg j)) :
    f.eval (replaceArg a j (scaleMass c x)) = scaleMass c (f.eval (replaceArg a j x)) := by
  cases f with
  | sum q => exact absurd rfl hf
  | kernel K =>
    obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    funext t
    show ∑ s, replaceArg a ⟨0, hj⟩ (scaleMass c x) ⟨0, hj⟩ s * K s t =
      c * ∑ s, replaceArg a ⟨0, hj⟩ x ⟨0, hj⟩ s * K s t
    rw [replaceArg_same, replaceArg_same, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    show c * x s * K s t = c * (x s * K s t)
    ring
  | likelihood e =>
    obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    funext s
    show replaceArg a ⟨0, hj⟩ (scaleMass c x) ⟨0, hj⟩ s * e s =
      c * (replaceArg a ⟨0, hj⟩ x ⟨0, hj⟩ s * e s)
    rw [replaceArg_same, replaceArg_same]
    show c * x s * e s = c * (x s * e s)
    ring
  | multilinear L =>
    obtain ⟨j, hj⟩ := j
    have hj2 : j = 0 ∨ j = 1 := by
      have h2 : j < 2 := hj
      omega
    rcases hj2 with rfl | rfl
    · funext t
      show ∑ i, ∑ k, L t i k * replaceArg a ⟨0, hj⟩ (scaleMass c x) ⟨0, hj⟩ i *
          replaceArg a ⟨0, hj⟩ (scaleMass c x) ⟨1, Nat.one_lt_two⟩ k =
        c * ∑ i, ∑ k, L t i k * replaceArg a ⟨0, hj⟩ x ⟨0, hj⟩ i *
          replaceArg a ⟨0, hj⟩ x ⟨1, Nat.one_lt_two⟩ k
      rw [replaceArg_same, replaceArg_same,
        replaceArg_other a ⟨0, hj⟩ ⟨1, Nat.one_lt_two⟩ _ (by simp [Fin.ext_iff]),
        replaceArg_other a ⟨0, hj⟩ ⟨1, Nat.one_lt_two⟩ _ (by simp [Fin.ext_iff]), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      show L t i k * (c * x i) * a ⟨1, Nat.one_lt_two⟩ k =
        c * (L t i k * x i * a ⟨1, Nat.one_lt_two⟩ k)
      ring
    · funext t
      show ∑ i, ∑ k, L t i k * replaceArg a ⟨1, hj⟩ (scaleMass c x) ⟨0, Nat.zero_lt_two⟩ i *
          replaceArg a ⟨1, hj⟩ (scaleMass c x) ⟨1, hj⟩ k =
        c * ∑ i, ∑ k, L t i k * replaceArg a ⟨1, hj⟩ x ⟨0, Nat.zero_lt_two⟩ i *
          replaceArg a ⟨1, hj⟩ x ⟨1, hj⟩ k
      rw [replaceArg_same, replaceArg_same,
        replaceArg_other a ⟨1, hj⟩ ⟨0, Nat.zero_lt_two⟩ _ (by simp [Fin.ext_iff]),
        replaceArg_other a ⟨1, hj⟩ ⟨0, Nat.zero_lt_two⟩ _ (by simp [Fin.ext_iff]), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      show L t i k * a ⟨0, Nat.zero_lt_two⟩ i * (c * x k) =
        c * (L t i k * a ⟨0, Nat.zero_lt_two⟩ i * x k)
      ring

/-- A subsignature without the sum of alternatives is positively homogeneous. -/
theorem homogeneous_of_no_sum (h : ∀ q : Q, MassOp.sum q ∉ D q) :
    P01R.Homogeneous (massSignature Sx D) := by
  intro q f a j c _ x
  have hf : f.1 ≠ MassOp.sum q := fun e => h q (e ▸ f.2)
  exact congrArg some (massOp_eval_scale f.1 hf a j c x)

/-- A context with declared constants is a context of the signature `massSignature Sx D`. -/
theorem isContext_of_massContext {q r : Q} {E : Mass Sx q → Mass Sx r}
    (hE : IsMassContext Sx D Cst q r E) :
    ∃ F, IsContext (massSignature Sx D) q r F ∧ ∀ x, F (some x) = some (E x) := by
  induction hE with
  | ident q => exact ⟨id, IsContext.ident q, fun _ => rfl⟩
  | cons f hf a j ha E hE ih =>
    obtain ⟨F, hF, h⟩ := ih
    exact ⟨_, IsContext.cons (S := massSignature Sx D) ⟨f, hf⟩ a j F hF,
      fun x => h (f.eval (replaceArg a j x))⟩

/-- If all masses are constants, every context of the signature `massSignature Sx D` is a context with
declared constants. -/
theorem massContext_of_isContext {q r : Q} {F : Option (Mass Sx q) → Option (Mass Sx r)}
    (hF : IsContext (massSignature Sx D) q r F) :
    ∃ E, IsMassContext Sx D (fun _ => Set.univ) q r E ∧ ∀ x, F (some x) = some (E x) := by
  induction hF with
  | ident q => exact ⟨id, IsMassContext.ident q, fun _ => rfl⟩
  | cons f a j F hF ih =>
    obtain ⟨E, hE, h⟩ := ih
    exact ⟨_, IsMassContext.cons f.1 f.2 a j (fun i _ => ClosedVal.const (Set.mem_univ _)) E hE,
      fun x => h (f.1.eval (replaceArg a j x))⟩

/-- Definition 178. If all masses are constants, `≈` is the contextual equivalence of Definition 134 for
the signature `massSignature Sx D`; Corollary 180 is stated for the contexts of this signature. -/
theorem massEquiv_univ_iff (q : Q) (m m' : Mass Sx q) :
    MassEquiv Sx D (fun _ => Set.univ) q m m' ↔
      ContextEquiv (massSignature Sx D) (massObs Sx) q (some m) (some m') := by
  constructor
  · intro h r F hF
    obtain ⟨E, hE, e⟩ := massContext_of_isContext hF
    rw [e, e]
    exact congrArg some (h r E hE)
  · intro h r E hE
    obtain ⟨F, hF, e⟩ := isContext_of_massContext hE
    have h1 := h r F hF
    rw [e, e] at h1
    exact Option.some.inj h1

/-- A context of the mass algebra with a homogeneous subsignature commutes with multiplication by a
positive number. -/
theorem massContext_smul (hS : P01R.Homogeneous (massSignature Sx D)) {q r : Q}
    {E : Mass Sx q → Mass Sx r} (hE : IsMassContext Sx D Cst q r E) {c : ℝ≥0} (hc : 0 < c) :
    ∀ x : Mass Sx q, E (scaleMass c x) = scaleMass c (E x) := by
  induction hE with
  | ident q => intro x; rfl
  | cons f hf a j ha E hE ih =>
    intro x
    show E (f.eval (replaceArg a j (scaleMass c x))) =
      scaleMass c (E (f.eval (replaceArg a j x)))
    have h := hS _ ⟨f, hf⟩ a j c hc x
    have h' : f.eval (replaceArg a j (scaleMass c x)) = scaleMass c (f.eval (replaceArg a j x)) := by
      have := h
      simp only [massSignature, Option.map_some'] at this
      exact Option.some.inj this
    rw [h', ih]

/-- Item 1 of Theorem 179. -/
theorem massEquiv_homogeneous_iff (hS : P01R.Homogeneous (massSignature Sx D)) (q : Q)
    (m m' : Mass Sx q) :
    MassEquiv Sx D Cst q m m' ↔ (∃ c : ℝ≥0, 0 < c ∧ m' = c • m) ∨ (m = 0 ∧ m' = 0) := by
  constructor
  · intro h
    have h0 := h q id (IsMassContext.ident q)
    rcases (massObs_eq_iff m m').mp h0 with ⟨h1, h2⟩ | ⟨c, hc, e⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨c, hc, e⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨rfl, rfl⟩)
    · intro r E hE
      have e := massContext_smul hS hE hc m
      have e' : E (c • m) = scaleMass c (E m) := e
      rw [e']
      exact (massObs_smul (E m) hc).symm
    · intro r E hE
      rfl

/-- The context `− + n` of the sum of alternatives with a declared constant `n`. -/
theorem sum_context {S : Q} (hS : MassOp.sum S ∈ D S) {n : Mass Sx S} (hn : n ∈ Cst S) :
    IsMassContext Sx D Cst S S (fun x => fun s => x s + n s) := by
  let a : ∀ i : Fin (MassOp.sum (Sx := Sx) S).arity, Mass Sx ((MassOp.sum (Sx := Sx) S).arg i) :=
    fun i => if i.1 = 0 then (0 : Mass Sx S) else n
  have h : IsMassContext Sx D Cst S S (fun x : Mass Sx S => id ((MassOp.sum (Sx := Sx) S).eval
      (replaceArg a ⟨0, Nat.zero_lt_two⟩ x))) :=
    IsMassContext.cons (MassOp.sum (Sx := Sx) S) hS a
    ⟨0, Nat.zero_lt_two⟩ (fun i hi => by
      have hi1 : i.1 ≠ 0 := fun e => hi (Fin.ext e)
      show ClosedVal Sx D Cst S (if i.1 = 0 then (0 : Mass Sx S) else n)
      rw [if_neg hi1]
      exact ClosedVal.const hn) id (IsMassContext.ident S)
  have e : (fun x : Mass Sx S => id ((MassOp.sum (Sx := Sx) S).eval
      (replaceArg a ⟨0, Nat.zero_lt_two⟩ x))) = fun x => fun s => x s + n s := by
    funext x s
    show replaceArg a ⟨0, Nat.zero_lt_two⟩ x ⟨0, Nat.zero_lt_two⟩ s +
      replaceArg a ⟨0, Nat.zero_lt_two⟩ x ⟨1, Nat.one_lt_two⟩ s = x s + n s
    rw [replaceArg_same, replaceArg_other a ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ x
      (by simp [Fin.ext_iff])]
    simp [a]
  rw [e] at h
  exact h

/-- The context `− + n` separates `m` from `c • m` for linearly independent `m`, `n`. -/
theorem sum_not_equiv {S : Q} (hS : MassOp.sum S ∈ D S) {m n : Mass Sx S} (hm : m ≠ 0)
    (hn : n ∈ Cst S)
    (hind : ∀ a b : ℝ, (∀ s, a * (m s : ℝ) + b * (n s : ℝ) = 0) → a = 0 ∧ b = 0)
    {c : ℝ≥0} (hc1 : c ≠ 1) : ¬ MassEquiv Sx D Cst S m (c • m) := by
  intro h
  exact sum_separates m n hm hind hc1 (h S _ (sum_context hS hn))

/-- Item 2 of Theorem 179: if all masses of type `S` are constants, the equivalence is equality. -/
theorem massEquiv_eq_of_univ {S : Q} (hS : MassOp.sum S ∈ D S) (h2 : 2 ≤ Fintype.card (Sx S))
    (hC : Cst S = Set.univ) (m m' : Mass Sx S) : MassEquiv Sx D Cst S m m' ↔ m = m' := by
  classical
  constructor
  · intro h
    have h0 := h S id (IsMassContext.ident S)
    rcases (massObs_eq_iff m m').mp h0 with ⟨rfl, rfl⟩ | ⟨c, hc, rfl⟩
    · rfl
    · by_cases hm : m = 0
      · subst hm; funext s; simp
      by_cases hc1 : c = 1
      · subst hc1; funext s; simp
      exfalso
      obtain ⟨s', hs'⟩ : ∃ s', m s' ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hm (funext hall)
      have hnt : Nontrivial (Sx S) := Fintype.one_lt_card_iff_nontrivial.mp h2
      obtain ⟨s, hss'⟩ : ∃ s, s ≠ s' := exists_ne s'
      let n : Mass Sx S := fun x => if x = s then 1 else 0
      have hind : ∀ a b : ℝ, (∀ x, a * (m x : ℝ) + b * (n x : ℝ) = 0) → a = 0 ∧ b = 0 := by
        intro a b hab
        have e1 := hab s'
        simp only [n, if_neg (Ne.symm hss'), NNReal.coe_zero, mul_zero, add_zero] at e1
        have hms : (m s' : ℝ) ≠ 0 := by exact_mod_cast hs'
        have ha : a = 0 := by
          rcases mul_eq_zero.mp e1 with h | h
          · exact h
          · exact absurd h hms
        have e2 := hab s
        simp only [n, if_pos rfl, NNReal.coe_one, mul_one, ha, zero_mul, zero_add] at e2
        exact ⟨ha, e2⟩
      have hn : n ∈ Cst S := by rw [hC]; exact Set.mem_univ n
      exact sum_not_equiv hS hm hn hind hc1 h
  · rintro rfl
    intro r E hE
    rfl

end MassLemmas

end

end LTIntRelease.LTInt.Ch2
