/- Language and semantic patterns.
In the paper: Sections 2.10, 8.1, 8.4; Appendix G.3.
Related paper statements: Theorem 170, Proposition 171, Definition 172, Proposition 174,
  Definition 175, Proposition 177, Definition 178, Theorem 179, Proposition 743, Theorem 758,
  Proposition 822. -/
import LTIntRelease.Chapter02.Revised.Semiring
import LTIntRelease.Chapter02.Revised.Graded

/-!
# Chapter 2 of the paper: algebra of masses

Formalization of the statements of the paper listed in the header.
Assignments are represented globally, as in the module
`Semiring`; the mass of a block on the interface is `sumOut` over the internal variables of the block.
-/

namespace LTIntRelease.LTInt.P01R
open LTIntRelease.LTInt.P01
noncomputable section
open Finset

/-! ## Factorization and composition of blocks -/

section Blocks
variable {α : Type*} [Fintype α] [DecidableEq α] {X : α → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
variable {K : Type*} [CommSemiring K]

/- Paper: Theorem 170 "Factorization of the law through the block mass" (Section 2.10). -/
/-- The sum of the unnormalized law over the assignments with `v(Y_B) = y` equals
`Σ_i m_A(i) k_c(i, y)`; here `m_A = sumOut (V_A \ I_A) Ψ_A`, `k_c = sumOut (V_B \ (I_A ∪ {Y_B})) Ψ_B`,
and the sum over `i ∈ Val(I_A)` is the sum over the assignments that coincide with `o` outside `I_A`. -/
theorem block_factorization (VA VB IA : Finset α) (yB : α)
    (hcover : ∀ x, x ∈ VA ∨ x ∈ VB) (hIA : IA ⊆ VA) (hshare : VA ∩ VB ⊆ IA)
    (hyB : yB ∈ VB) (hyA : yB ∉ VA)
    (ΨA ΨB : (∀ x, X x) → K) (hA : DependsOn ΨA VA) (hB : DependsOn ΨB VB) (o : ∀ x, X x) :
    ∑ v ∈ univ.filter (fun v => v yB = o yB), ΨA v * ΨB v =
      ∑ u ∈ fiber IA o, sumOut (VA \ IA) ΨA u * sumOut (VB \ insert yB IA) ΨB u := by
  let V : Bool → Finset α := fun b => if b then VA else VB
  let I : Bool → Finset α := fun b => if b then IA else insert yB (VB ∩ IA)
  let ψ : Bool → (∀ x, X x) → K := fun b => if b then ΨA else ΨB
  have hyI : yB ∉ IA := fun h => hyA (hIA h)
  have hcov : ∀ x, ∃ b, x ∈ V b := by
    intro x
    rcases hcover x with h | h
    · exact ⟨true, by simpa [V] using h⟩
    · exact ⟨false, by simpa [V] using h⟩
  have hIV : ∀ b, I b ⊆ V b := by
    intro b
    cases b
    · intro x hx
      simp only [I, V, Bool.false_eq_true, if_false, mem_insert, mem_inter] at hx ⊢
      rcases hx with rfl | ⟨h, -⟩
      · exact hyB
      · exact h
    · simpa [I, V] using hIA
  have hIO : ∀ b, V b ∩ {yB} ⊆ I b := by
    intro b
    cases b
    · intro x hx
      simp only [I, V, Bool.false_eq_true, if_false, mem_inter, mem_singleton, mem_insert] at hx ⊢
      exact Or.inl hx.2
    · intro x hx
      simp only [V, if_true, mem_inter, mem_singleton] at hx
      exact absurd (hx.2 ▸ hx.1) hyA
  have hIshare : ∀ b c, b ≠ c → V b ∩ V c ⊆ I b := by
    intro b c hbc
    cases b <;> cases c
    · exact absurd rfl hbc
    · intro x hx
      simp only [V, I, Bool.false_eq_true, if_false, if_true, mem_inter, mem_insert] at hx ⊢
      exact Or.inr ⟨hx.1, hshare (mem_inter.mpr ⟨hx.2, hx.1⟩)⟩
    · intro x hx
      simp only [V, I, Bool.false_eq_true, if_false, if_true] at hx ⊢
      exact hshare hx
    · exact absurd rfl hbc
  have hψ : ∀ b, DependsOn (ψ b) (V b) := by
    intro b
    cases b
    · simpa [ψ, V] using hB
    · simpa [ψ, V] using hA
  have h := variable_elimination V I {yB} hcov hIV hIO hIshare ψ hψ o
  have hV' : (univ.biUnion I) \ {yB} = IA := by
    ext x
    simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨b, hb⟩, hx⟩
      cases b
      · simp only [I, Bool.false_eq_true, if_false, mem_insert, mem_inter] at hb
        rcases hb with h1 | h1
        · exact absurd h1 hx
        · exact h1.2
      · simpa [I] using hb
    · intro hx
      exact ⟨⟨true, by simpa [I] using hx⟩, fun h => hyI (h ▸ hx)⟩
  have hVB : VB \ insert yB (VB ∩ IA) = VB \ insert yB IA := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_inter, not_or, not_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun h => h3 h1 h⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun _ => h3⟩
  unfold totalSum reducedSum at h
  simp only [Fintype.prod_bool] at h
  rw [hV'] at h
  simp only [ψ, V, I, marginal, if_true, Bool.false_eq_true, if_false, hVB, mem_singleton,
    forall_eq] at h
  exact h

/- Paper: Theorem 170 "Factorization of the law through the block mass" (Section 2.10). -/
/-- Continuation law: normalization of both parts over the values of `Y_B`. -/
theorem block_continuation_law (VA VB IA : Finset α) (yB : α)
    (hcover : ∀ x, x ∈ VA ∨ x ∈ VB) (hIA : IA ⊆ VA) (hshare : VA ∩ VB ⊆ IA)
    (hyB : yB ∈ VB) (hyA : yB ∉ VA)
    (ΨA ΨB : (∀ x, X x) → ℝ) (hA : DependsOn ΨA VA) (hB : DependsOn ΨB VB) (o : ∀ x, X x) :
    (∑ v ∈ univ.filter (fun v => v yB = o yB), ΨA v * ΨB v) /
      (∑ y : X yB, ∑ v ∈ univ.filter (fun v => v yB = y), ΨA v * ΨB v) =
    (∑ u ∈ fiber IA o, sumOut (VA \ IA) ΨA u * sumOut (VB \ insert yB IA) ΨB u) /
      (∑ y : X yB, ∑ u ∈ fiber IA (Function.update o yB y),
        sumOut (VA \ IA) ΨA u * sumOut (VB \ insert yB IA) ΨB u) := by
  have h := fun y : X yB => block_factorization VA VB IA yB hcover hIA hshare hyB hyA ΨA ΨB hA hB
    (Function.update o yB y)
  simp only [Function.update_self] at h
  rw [block_factorization VA VB IA yB hcover hIA hshare hyB hyA ΨA ΨB hA hB o]
  congr 1
  exact Finset.sum_congr rfl (fun y _ => h y)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- Paper: Proposition 171 "Composition of blocks" (Section 2.10);
   Proposition 822 "Composition of normalized messages" (Appendix G.3). -/
/-- The mass of the merged block is the sum of the product of the masses of the parts over the variables
`V' = ⋃ I_{A_l}` outside the interface `I_A`. -/
theorem block_composition (V I : ι → Finset α) (IA : Finset α)
    (hIV : ∀ l, I l ⊆ V l) (hIO : ∀ l, V l ∩ IA ⊆ I l)
    (hIshare : ∀ l k, l ≠ k → V l ∩ V k ⊆ I l)
    (Ψ : ι → (∀ x, X x) → K) (hΨ : ∀ l, DependsOn (Ψ l) (V l)) (u : ∀ x, X x) :
    sumOut ((univ.biUnion V) \ IA) (fun v => ∏ l, Ψ l v) u =
      ∑ u' ∈ fiber ((univ.biUnion I) \ IA) u, ∏ l, sumOut (V l \ I l) (Ψ l) u' :=
  variable_elimination_gen V I IA hIV hIO hIshare Ψ hΨ u

/- Paper: Proposition 171 "Composition of blocks" (Section 2.10);
   Proposition 177 "Linear form of constructors" (Section 2.10). -/
/-- Special case: blocks with roles `s_l` at the input of a constructor given by the
factor `F` of `t, s_1, …, s_m`; the blocks have no other common variables. -/
theorem constructor_mass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : κ → Finset α) (s : κ → α) (t : α)
    (hs : ∀ l, s l ∈ V l) (ht : ∀ l, t ∉ V l) (hdisj : ∀ l k, l ≠ k → Disjoint (V l) (V k))
    (Ψ : κ → (∀ x, X x) → K) (hΨ : ∀ l, DependsOn (Ψ l) (V l))
    (F : (∀ x, X x) → K) (hF : DependsOn F (insert t (univ.image s))) (o : ∀ x, X x) :
    sumOut ((insert t (univ.image s) ∪ univ.biUnion V) \ {t}) (fun v => F v * ∏ l, Ψ l v) o =
      ∑ u ∈ fiber (univ.image s) o, F u * ∏ l, sumOut (V l \ {s l}) (Ψ l) u := by
  set VF := insert t (univ.image s) with hVF
  let V' : Option κ → Finset α := fun i => i.elim VF V
  let I' : Option κ → Finset α := fun i => i.elim VF (fun l => {s l})
  let ψ' : Option κ → (∀ x, X x) → K := fun i => i.elim F Ψ
  have hts : t ∉ univ.image s := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro l h
    exact ht l (h ▸ hs l)
  have hVlF : ∀ l, V l ∩ VF ⊆ {s l} := by
    intro l x hx
    simp only [mem_inter, hVF, mem_insert, mem_image, mem_univ, true_and] at hx
    obtain ⟨hxl, hxt | ⟨k, hk⟩⟩ := hx
    · exact absurd (hxt ▸ hxl) (ht l)
    · by_cases hkl : k = l
      · subst hkl; exact mem_singleton.mpr hk.symm
      · exact absurd (hk ▸ hs k) (Finset.disjoint_left.mp (hdisj l k (Ne.symm hkl)) hxl)
  have hIV : ∀ i, I' i ⊆ V' i := by
    intro i
    cases i with
    | none => exact subset_rfl
    | some l => simpa [I', V'] using hs l
  have hIO : ∀ i, V' i ∩ {t} ⊆ I' i := by
    intro i
    cases i with
    | none => exact inter_subset_left
    | some l =>
      intro x hx
      simp only [V', Option.elim, mem_inter, mem_singleton] at hx
      exact absurd (hx.2 ▸ hx.1) (ht l)
  have hIshare : ∀ i k, i ≠ k → V' i ∩ V' k ⊆ I' i := by
    intro i k hik
    cases i with
    | none => exact inter_subset_left
    | some l =>
      cases k with
      | none => simpa [V', I'] using hVlF l
      | some k =>
        have hlk : l ≠ k := fun h => hik (h ▸ rfl)
        intro x hx
        simp only [V', Option.elim, mem_inter] at hx
        exact absurd hx.2 (Finset.disjoint_left.mp (hdisj l k hlk) hx.1)
  have hψ : ∀ i, DependsOn (ψ' i) (V' i) := by
    intro i
    cases i with
    | none => exact hF
    | some l => exact hΨ l
  have h := variable_elimination_gen V' I' {t} hIV hIO hIshare ψ' hψ o
  have hU : univ.biUnion V' = VF ∪ univ.biUnion V := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | none => exact Or.inl hi
      | some l => exact Or.inr ⟨l, hi⟩
    · rintro (h | ⟨l, h⟩)
      · exact ⟨none, h⟩
      · exact ⟨some l, h⟩
  have hUI : (univ.biUnion I') \ {t} = univ.image s := by
    ext x
    simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, hxt⟩
      cases i with
      | none =>
        simp only [I', Option.elim, hVF, mem_insert] at hi
        rcases hi with h1 | h1
        · exact absurd h1 hxt
        · exact h1
      | some l =>
        simp only [I', Option.elim, mem_singleton] at hi
        exact mem_image.mpr ⟨l, mem_univ _, hi.symm⟩
    · intro hx
      exact ⟨⟨none, by simp only [I', Option.elim, hVF]; exact mem_insert_of_mem hx⟩,
        fun h => hts (h ▸ hx)⟩
  unfold blockSum reducedSum at h
  rw [hU, hUI] at h
  simp only [Fintype.prod_option] at h
  simp only [ψ', V', I', Option.elim, marginal, sdiff_self] at h
  convert h using 2 with u
  rw [Finset.bot_eq_empty, sumOut_empty]

end Blocks

/-! ## Fragment operators -/

section Fragments
open Matrix
variable {S T U : Type*} [Fintype S] [Fintype T] [Fintype U]

/- Paper: Definition 172 "Kernel of a fragment and its operator" (Section 2.10). -/
/-- Total mass of a vector. -/
def tot {T : Type*} [Fintype T] (v : T → ℝ) : ℝ := ∑ t, v t

/- Paper: Definition 172 "Kernel of a fragment and its operator" (Section 2.10). -/
/-- Fragment operator `Φ_K(π) = πK / (πK𝟏)`. -/
def fragOp (K : Matrix S T ℝ) (π : S → ℝ) : T → ℝ := (tot (π ᵥ* K))⁻¹ • (π ᵥ* K)

theorem tot_smul {T : Type*} [Fintype T] (c : ℝ) (v : T → ℝ) : tot (c • v) = c * tot v := by
  simp [tot, Finset.mul_sum]

omit [Fintype T] in
theorem vecMul_smul_right (v : S → ℝ) (c : ℝ) (M : Matrix S T ℝ) :
    v ᵥ* (c • M) = c • (v ᵥ* M) := by
  ext t
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => by ring)

/- Paper: Proposition 174 "Fragment operators" (Section 2.10);
   Proposition 743 "Composition of joint semantic operations" (Section 8.1);
   Proposition 822 "Composition of normalized messages" (Appendix G.3). -/
/-- Item 1: sequential composition of fragment operators. -/
theorem fragOp_comp (K : Matrix S T ℝ) (L : Matrix T U ℝ) (π : S → ℝ)
    (hK : 0 < tot (π ᵥ* K)) (hKL : 0 < tot (π ᵥ* (K * L))) :
    0 < tot (fragOp K π ᵥ* L) ∧ fragOp L (fragOp K π) = fragOp (K * L) π := by
  have e : fragOp K π ᵥ* L = (tot (π ᵥ* K))⁻¹ • (π ᵥ* (K * L)) := by
    rw [fragOp, Matrix.vecMul_smul, Matrix.vecMul_vecMul]
  refine ⟨?_, ?_⟩
  · rw [e, tot_smul]
    exact mul_pos (inv_pos.mpr hK) hKL
  · rw [fragOp, e, tot_smul, smul_smul, fragOp]
    congr 1
    field_simp
    ring

/- Paper: Proposition 174 "Fragment operators" (Section 2.10). -/
/-- Item 2: the composition is well defined on projective objects. -/
theorem fragOp_projective (K : Matrix S T ℝ) (π : S → ℝ) {c : ℝ} (hc : 0 < c) :
    (c • π) ᵥ* K = c • (π ᵥ* K) ∧ fragOp (c • K) π = fragOp K π := by
  refine ⟨Matrix.vecMul_smul K c π, ?_⟩
  unfold fragOp
  rw [vecMul_smul_right, tot_smul, smul_smul]
  by_cases h0 : tot (π ᵥ* K) = 0
  · rw [h0]; simp
  · congr 1
    field_simp

/- Paper: Proposition 174 "Fragment operators" (Section 2.10). -/
/-- Item 3: the sum of alternatives is not defined on projective objects. -/
theorem projective_sum_undefined :
    (![1, 1] + ![1, 2] : Fin 2 → ℝ) = ![2, 3] ∧ ((2 : ℝ) • ![1, 1] + ![1, 2] : Fin 2 → ℝ) = ![3, 4] ∧
      ¬ ∃ c : ℝ, (![3, 4] : Fin 2 → ℝ) = c • ![2, 3] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> norm_num
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linarith

end Fragments

/-! ## Linear form of constructors -/

section Graph
variable {A B C : Type*} [Fintype A] [DecidableEq B] [DecidableEq C]

/- Paper: Definition 175 "Deterministic kernel" (Section 2.10). -/
/-- Matrix of the graph of the strict totalization `f⁺ : A → B ∪ {⊥}`. -/
def graphMat (fp : A → Option B) (b : Option B) (a : A) : ℝ := if fp a = b then 1 else 0

/- Paper: Definition 175 "Deterministic kernel" (Section 2.10);
   Definition 178 "Mass algebra" (Section 2.10). -/
/-- Action of a constructor on masses. -/
def massAct (fp : A → Option B) (m : A → ℝ) (b : Option B) : ℝ := ∑ a, graphMat fp b a * m a

/- Paper: Proposition 177 "Linear form of constructors" (Section 2.10);
   Proposition 743 "Composition of joint semantic operations" (Section 8.1);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
/-- Item 1: a point mass is mapped to the point mass of the value. -/
theorem massAct_point [DecidableEq A] (fp : A → Option B) (a0 : A) (b : Option B) :
    massAct fp (fun a => if a = a0 then 1 else 0) b = if fp a0 = b then 1 else 0 := by
  simp [massAct, graphMat]

/- Paper: Proposition 177 "Linear form of constructors" (Section 2.10);
   Proposition 743 "Composition of joint semantic operations" (Section 8.1). -/
/-- Item 2: the mass is preserved. -/
theorem massAct_total [Fintype B] (fp : A → Option B) (m : A → ℝ) :
    ∑ b, massAct fp m b = ∑ a, m a := by
  unfold massAct graphMat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/- Paper: Proposition 177 "Linear form of constructors" (Section 2.10). -/
/-- Boolean version of the action: disjunction over the tuples of the set `D`. -/
def massActBool (fp : A → Option B) (D : A → Prop) (b : Option B) : Prop := ∃ a, D a ∧ fp a = b

omit [Fintype A] [DecidableEq B] in
/- Paper: Proposition 177 "Linear form of constructors" (Section 2.10). -/
/-- Item 3: the image of an indicator is the indicator of the image, with `⊥` added
if `D` does not lie in the domain of definition. -/
theorem massActBool_spec (fp : A → Option B) (D : A → Prop) :
    (∀ c : B, massActBool fp D (some c) ↔ ∃ a, D a ∧ fp a = some c) ∧
    (massActBool fp D none ↔ ¬ ∀ a, D a → (fp a).isSome) := by
  refine ⟨fun c => Iff.rfl, ?_⟩
  unfold massActBool
  constructor
  · rintro ⟨a, hD, ha⟩ hall
    have := hall a hD
    rw [ha] at this
    exact absurd this (by simp)
  · intro h
    push_neg at h
    obtain ⟨a, hD, ha⟩ := h
    exact ⟨a, hD, by simpa using ha⟩

/- Paper: Proposition 177 "Linear form of constructors" (Section 2.10);
   Proposition 743 "Composition of joint semantic operations" (Section 8.1);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
/-- Item 4: composition of unary constructors. -/
theorem massAct_comp [Fintype B] (fp : A → Option B) (gp : Option B → Option C) (m : A → ℝ) :
    massAct gp (massAct fp m) = massAct (gp ∘ fp) m := by
  funext c
  unfold massAct graphMat
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (fp a)]
  · simp [Function.comp]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (mem_univ _) h

/- Paper: Proposition 177 "Linear form of constructors" (Section 2.10). -/
/-- Item 5: independent operands. -/
theorem massAct_indep {k : ℕ} {Ai : Fin k → Type*} [∀ i, Fintype (Ai i)] [∀ i, DecidableEq (Ai i)]
    (fp : (∀ i, Ai i) → Option B) (mi : ∀ i, Ai i → ℝ) (b : Option B) :
    massAct fp (fun a => ∏ i, mi i (a i)) b =
      ∑ a ∈ univ.filter (fun a => fp a = b), ∏ i, mi i (a i) := by
  unfold massAct graphMat
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> simp

end Graph

/-! ## Algebra of masses and its congruence -/

section MassAlgebra
variable {Q : Type*} (Sx : Q → Type*) [∀ q, Fintype (Sx q)]

/- Paper: Definition 178 "Mass algebra" (Section 2.10). -/
/-- Carrier of an interface type: nonnegative masses. -/
abbrev Mass (q : Q) : Type _ := Sx q → NNReal

open Classical in
/- Paper: Definition 178 "Mass algebra" (Section 2.10). -/
/-- Observation: the normalized law; zero mass is observed as a separate value `none`. -/
def massObs (q : Q) (m : Sx q → NNReal) : Option (Sx q → NNReal) :=
  if m = 0 then none else some (fun s => (∑ s', m s')⁻¹ * m s)

variable {Sx}

omit [∀ q, Fintype (Sx q)] in
theorem smul_ne_zero_of_pos {q} {m : Sx q → NNReal} (hm : m ≠ 0) {c : NNReal} (hc : 0 < c) :
    (fun s => c * m s) ≠ 0 := by
  intro h
  apply hm
  funext s
  have := congrFun h s
  simp only [Pi.zero_apply, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact absurd h1 (ne_of_gt hc)
  · exact h1

theorem massSum_ne_zero {q} {m : Sx q → NNReal} (hm : m ≠ 0) : (∑ s, m s) ≠ 0 := by
  intro h
  apply hm
  funext s
  exact (Finset.sum_eq_zero_iff.mp h) s (mem_univ s)

theorem massObs_smul {q} (m : Sx q → NNReal) {c : NNReal} (hc : 0 < c) :
    massObs Sx q (fun s => c * m s) = massObs Sx q m := by
  unfold massObs
  by_cases hm : m = 0
  · subst hm; simp; rfl
  · rw [if_neg (smul_ne_zero_of_pos hm hc), if_neg hm]
    congr 1
    funext s
    have hs : (∑ s', c * m s') = c * ∑ s', m s' := by rw [Finset.mul_sum]
    have key : (c * ∑ s', m s')⁻¹ * c = (∑ s', m s')⁻¹ := by
      rw [mul_inv, mul_comm (c⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), mul_one]
    rw [hs, ← mul_assoc, key]

theorem massObs_eq_iff {q} (m m' : Sx q → NNReal) :
    massObs Sx q m = massObs Sx q m' ↔
      (m = 0 ∧ m' = 0) ∨ ∃ c : NNReal, 0 < c ∧ m' = fun s => c * m s := by
  constructor
  · intro h
    unfold massObs at h
    by_cases hm : m = 0 <;> by_cases hm' : m' = 0
    · exact Or.inl ⟨hm, hm'⟩
    · rw [if_pos hm, if_neg hm'] at h; exact absurd h (by simp)
    · rw [if_neg hm, if_pos hm'] at h; exact absurd h (by simp)
    · rw [if_neg hm, if_neg hm'] at h
      have h' := Option.some.inj h
      right
      refine ⟨(∑ s, m' s) * (∑ s, m s)⁻¹,
        mul_pos (pos_iff_ne_zero.mpr (massSum_ne_zero hm'))
          (inv_pos.mpr (pos_iff_ne_zero.mpr (massSum_ne_zero hm))), ?_⟩
      funext s
      have hs := congrFun h' s
      simp only at hs
      rw [mul_assoc, hs, ← mul_assoc, mul_inv_cancel₀ (massSum_ne_zero hm'), one_mul]
  · rintro (⟨rfl, rfl⟩ | ⟨c, hc, rfl⟩)
    · rfl
    · exact (massObs_smul m hc).symm

/- Paper: Definition 178 "Mass algebra" (Section 2.10). -/
/-- Multiplication of a mass by a number. -/
def scaleMass {q : Q} (c : NNReal) (m : Sx q → NNReal) : Sx q → NNReal := fun s => c * m s

/- Paper: Definition 178 "Mass algebra" (Section 2.10). -/
/-- The operations of the subsignature are positively homogeneous of degree one in each argument. -/
def Homogeneous (S : Signature Q (Mass Sx)) : Prop :=
  ∀ q (f : S.Op q) (a : ∀ i, Mass Sx (S.arg f i)) (j : Fin (S.arity f)) (c : NNReal), 0 < c →
    ∀ x : Sx (S.arg f j) → NNReal,
      S.run f (replaceArg a j (scaleMass c x)) = (S.run f (replaceArg a j x)).map (scaleMass c)

omit [∀ q, Fintype (Sx q)] in
/-- A context built from homogeneous operations commutes with multiplication by a positive number. -/
theorem context_smul (S : Signature Q (Mass Sx)) (hS : Homogeneous S) {q r}
    {D : Option (Mass Sx q) → Option (Mass Sx r)} (hD : IsContext S q r D) {c : NNReal}
    (hc : 0 < c) (x : Option (Sx q → NNReal)) :
    D (x.map (scaleMass c)) = (D x).map (scaleMass c) := by
  induction hD with
  | ident q => rfl
  | cons f a j D hD ih =>
    simp only [Function.comp]
    rw [← ih]
    congr 1
    cases x with
    | none => rfl
    | some b =>
      show S.run f (replaceArg a j (scaleMass c b)) = (S.run f (replaceArg a j b)).map (scaleMass c)
      exact hS _ f a j c hc b

/- Paper: Theorem 179 "Congruence of the mass algebra" (Section 2.10). -/
/-- Item 1: for homogeneous operations, `m ≈ m'` if and only if the masses
are proportional with a positive factor or both are zero. -/
theorem mass_congruence_homogeneous (S : Signature Q (Mass Sx)) (hS : Homogeneous S) {q}
    (m m' : Sx q → NNReal) :
    ContextEquiv S (massObs Sx) q (some m) (some m') ↔
      (m = 0 ∧ m' = 0) ∨ ∃ c : NNReal, 0 < c ∧ m' = fun s => c * m s := by
  constructor
  · intro h
    have h0 := contextEquiv_observe S (massObs Sx) h
    simp only [Option.map_some'] at h0
    exact (massObs_eq_iff m m').mp (Option.some.inj h0)
  · rintro (⟨rfl, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact contextEquiv_refl S _ q _
    · intro r D hD
      have e := context_smul S hS hD hc (some m)
      simp only [Option.map_some'] at e
      have e' : D (some (fun s => c * m s)) = (D (some m)).map (scaleMass c) := e
      rw [e', Option.map_map]
      congr 1
      funext y
      exact (massObs_smul y hc).symm

open Matrix in
/- Paper: Definition 178 "Mass algebra" (Section 2.10);
   Theorem 179 "Congruence of the mass algebra" (Section 2.10). -/
/-- Homogeneity of the application of a kernel. -/
theorem kernel_homogeneous {S' T' : Type*} [Fintype S'] (K : Matrix S' T' NNReal) (c : NNReal)
    (m : S' → NNReal) : (c • m) ᵥ* K = c • (m ᵥ* K) := Matrix.vecMul_smul K c m

/- Paper: Definition 178 "Mass algebra" (Section 2.10);
   Theorem 179 "Congruence of the mass algebra" (Section 2.10). -/
/-- Homogeneity of multiplication by a likelihood. -/
theorem likelihood_homogeneous {S' : Type*} (e : S' → NNReal) (c : NNReal) (m : S' → NNReal) :
    (c • m) * e = c • (m * e) := smul_mul_assoc c m e

/- Paper: Definition 178 "Mass algebra" (Section 2.10);
   Theorem 179 "Congruence of the mass algebra" (Section 2.10). -/
/-- Homogeneity of multilinear composition in each argument. -/
theorem multilinear_homogeneous {I' J' T' : Type*} [Fintype I'] [Fintype J']
    (L : T' → I' → J' → NNReal) (c : NNReal) (mA : I' → NNReal) (mB : J' → NNReal) :
    (fun t => ∑ i, ∑ j, L t i j * (c • mA) i * mB j) =
        c • (fun t => ∑ i, ∑ j, L t i j * mA i * mB j) ∧
      (fun t => ∑ i, ∑ j, L t i j * mA i * (c • mB) j) =
        c • (fun t => ∑ i, ∑ j, L t i j * mA i * mB j) := by
  constructor <;> funext t <;>
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/- Paper: Theorem 179 "Congruence of the mass algebra" (Section 2.10). -/
/-- Key of item 2: the context `− + n` distinguishes `m` and `λm` for `λ ≠ 1`, if the masses
`m` and `n` are linearly independent. -/
theorem sum_separates {q} (m n : Sx q → NNReal) (hm : m ≠ 0)
    (hind : ∀ a b : ℝ, (∀ s, a * (m s : ℝ) + b * (n s : ℝ) = 0) → a = 0 ∧ b = 0)
    {c : NNReal} (hc1 : c ≠ 1) :
    massObs Sx q (fun s => m s + n s) ≠ massObs Sx q (fun s => c * m s + n s) := by
  intro h
  have hmn : (fun s => m s + n s) ≠ 0 := by
    intro h0
    apply hm
    funext s
    have := congrFun h0 s
    simp only [Pi.zero_apply, add_eq_zero] at this
    exact this.1
  rcases (massObs_eq_iff _ _).mp h with ⟨h1, -⟩ | ⟨ν, hν, hνe⟩
  · exact hmn h1
  · have hs : ∀ s, ((c : ℝ) - ν) * (m s : ℝ) + (1 - ν) * (n s : ℝ) = 0 := by
      intro s
      have := congrArg (fun z : NNReal => (z : ℝ)) (congrFun hνe s)
      simp only [NNReal.coe_add, NNReal.coe_mul] at this
      linarith
    have h1 := (hind _ _ hs).1
    have h2 := (hind _ _ hs).2
    apply hc1
    have : (c : ℝ) = 1 := by linarith
    exact_mod_cast this

/- Paper: Theorem 179 "Congruence of the mass algebra" (Section 2.10). -/
/-- Item 2: if the contexts `− + n` are available for all masses `n` of type `q`
(the sum of alternatives in the subsignature and all masses as constants) and the type has at least two
elements, then contextual equivalence on this type is equality. -/
theorem mass_congruence_sum (S : Signature Q (Mass Sx)) {q}
    (hplus : ∀ n : Sx q → NNReal, ∃ D : Option (Mass Sx q) → Option (Mass Sx q),
      IsContext S q q D ∧ ∀ x : Sx q → NNReal, D (some x) = some (fun s => x s + n s))
    (h2 : ∃ s s' : Sx q, s ≠ s') (m m' : Sx q → NNReal) :
    ContextEquiv S (massObs Sx) q (some m) (some m') ↔ m = m' := by
  classical
  constructor
  · intro h
    have h0 := contextEquiv_observe S (massObs Sx) h
    simp only [Option.map_some'] at h0
    rcases (massObs_eq_iff m m').mp (Option.some.inj h0) with ⟨rfl, rfl⟩ | ⟨c, hc, rfl⟩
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
      obtain ⟨s, hss'⟩ : ∃ s, s ≠ s' := by
        obtain ⟨a, b, hab⟩ := h2
        by_cases ha : a = s'
        · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
        · exact ⟨a, ha⟩
      let n : Sx q → NNReal := fun x => if x = s then 1 else 0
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
      obtain ⟨D, hD, hDn⟩ := hplus n
      have e := h q D hD
      rw [hDn, hDn] at e
      simp only [Option.map_some'] at e
      exact sum_separates m n hm hind hc1 (Option.some.inj e)
  · rintro rfl
    exact contextEquiv_refl S _ q _

end MassAlgebra

/-! ## Invariance of composition on the quotient -/

section Invariance
universe u v w t
variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
variable (S : Signature.{u,v,w} Q C) (O : ∀ q, C q → Y q)

/-- If a system of contexts satisfies the finite sufficiency criterion, then its
equivalence is preserved by every operation. -/
theorem kEquiv_congr (K : ContextSystem S)
    (hK : ∀ q t (E : Option (C q) → Option (C t)), IsContextN S q t E 1 →
      ∀ a b : C q, KEquiv S O K q (some a) (some b) →
        KEquiv S O K t (E (some a)) (E (some b)))
    {q} (f : S.Op q) (a b : ∀ i, C (S.arg f i))
    (h : ∀ i, KEquiv S O K _ (some (a i)) (some (b i))) :
    KEquiv S O K q (S.run f a) (S.run f b) := by
  have hs := (sufficient_iff_elementary S O K).mpr hK
  apply kEquiv_of_contextEquiv
  exact contextEquiv_strong S O f a b (fun i => (hs _ (a i) (b i)).mp (h i))

end Invariance

end

end LTIntRelease.LTInt.P01R
