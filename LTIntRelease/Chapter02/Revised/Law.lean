/- Language and semantic patterns.
In the paper: Sections 2.9, 2.10, 2.13, 8.1, 8.5.
Related paper statements: Definition 159, Definition 161, Definition 163, Definition 165,
  Proposition 167, Proposition 171, Definition 194, Lemma 195, Proposition 743, Theorem 760. -/
import Mathlib

/-!
# Chapter 2 of the paper: the law of a language and partial observation

Formalization of the statements of the paper listed in the header.

A finite probabilistic language is given by a finite set of realizations `Ω`, weights `μ ≥ 0` and
a manifestation `Y : Ω → List Sym`. The probability of a cylinder `P(x)` is the sum of the weights of the realizations whose text
begins with `x`; the continuation law is `P_x(w) = P(xw)/P(x)`.
-/

namespace LTIntRelease.LTInt.P01R
noncomputable section
open Finset

section Law
variable {Ω Sym : Type*} [Fintype Ω] [DecidableEq Sym] (μ : Ω → ℝ) (Y : Ω → List Sym)

/- Paper: Definition 159 "Finite probabilistic language" (Section 2.9);
   Definition 161 "Cylinder, continuation law, and text context" (Section 2.9);
   Definition 194 "Probability of a prefix" (Section 2.13). -/
/-- Cylinder of a string `x`: the realizations whose text begins with `x`. -/
def cyl (x : List Sym) : Finset Ω := univ.filter (fun ω => x <+: Y ω)

/- Paper: Definition 159 "Finite probabilistic language" (Section 2.9);
   Definition 161 "Cylinder, continuation law, and text context" (Section 2.9);
   Definition 194 "Probability of a prefix" (Section 2.13). -/
/-- Probability of the cylinder `P(x)`. -/
def cylP (x : List Sym) : ℝ := ∑ ω ∈ cyl Y x, μ ω

/- Paper: Definition 159 "Finite probabilistic language" (Section 2.9);
   Definition 161 "Cylinder, continuation law, and text context" (Section 2.9). -/
/-- Continuation law `P_x(w) = P(xw)/P(x)`. -/
def contP (x w : List Sym) : ℝ := cylP μ Y (x ++ w) / cylP μ Y x

variable {μ}

theorem cylP_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (x : List Sym) : 0 ≤ cylP μ Y x :=
  Finset.sum_nonneg (fun ω _ => hμ ω)

/- Paper: Lemma 195 "Additivity of probabilities" (Section 2.13). -/
/-- The cylinder of an extended prefix is contained in the cylinder of the prefix. -/
theorem cylP_mono (hμ : ∀ ω, 0 ≤ μ ω) (x a : List Sym) : cylP μ Y (x ++ a) ≤ cylP μ Y x := by
  unfold cylP
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hμ ω)
  intro ω hω
  simp only [cyl, mem_filter, mem_univ, true_and] at hω ⊢
  exact (List.prefix_append x a).trans hω

theorem contP_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (x w : List Sym) : 0 ≤ contP μ Y x w :=
  div_nonneg (cylP_nonneg Y hμ _) (cylP_nonneg Y hμ _)

/- Paper: Proposition 167 "Refinement law and generating process" (Section 2.9);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
/-- Item 1: refinement law. -/
theorem refine_law (hμ : ∀ ω, 0 ≤ μ ω) {x a : List Sym} (h : 0 < cylP μ Y (x ++ a))
    (w : List Sym) : contP μ Y (x ++ a) w = contP μ Y x (a ++ w) / contP μ Y x a := by
  have hx : 0 < cylP μ Y x := lt_of_lt_of_le h (cylP_mono Y hμ x a)
  unfold contP
  rw [List.append_assoc]
  field_simp

theorem cylP_pos_of_contP_pos (hμ : ∀ ω, 0 ≤ μ ω) {x a : List Sym} (h : 0 < contP μ Y x a) :
    0 < cylP μ Y (x ++ a) := by
  rcases (cylP_nonneg Y hμ (x ++ a)).lt_or_eq with hlt | heq
  · exact hlt
  · unfold contP at h
    rw [← heq, zero_div] at h
    exact absurd h (lt_irrefl 0)

/- Paper: Proposition 167 "Refinement law and generating process" (Section 2.9);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
/-- Item 2: equality of continuation laws up to the horizon `h` is preserved
by refinement, passing to the horizon `h − |a|`. -/
theorem refine_horizon (hμ : ∀ ω, 0 ≤ μ ω) {x x' a : List Sym} {h : ℕ}
    (heq : ∀ w : List Sym, w.length ≤ h → contP μ Y x w = contP μ Y x' w)
    (ha : a.length ≤ h) (hpos : 0 < contP μ Y x a) :
    contP μ Y x' a = contP μ Y x a ∧ 0 < contP μ Y x' a ∧
      ∀ w : List Sym, w.length ≤ h - a.length →
        contP μ Y (x ++ a) w = contP μ Y (x' ++ a) w := by
  have e1 : contP μ Y x' a = contP μ Y x a := (heq a ha).symm
  have hpos' : 0 < contP μ Y x' a := e1 ▸ hpos
  refine ⟨e1, hpos', fun w hw => ?_⟩
  rw [refine_law Y hμ (cylP_pos_of_contP_pos Y hμ hpos) w,
    refine_law Y hμ (cylP_pos_of_contP_pos Y hμ hpos') w, e1,
    heq (a ++ w) (by rw [List.length_append]; omega)]

end Law

/-! ## Generating process (item 3) -/

section Process
variable {St Sym : Type*}

/-- Probability that the process started in the state `σ` selects the symbols `a₁,…,aₙ`: at each step the symbol `a`
is selected with probability `L σ [a]`, and the process moves to `D a σ`. -/
def genProb (L : St → List Sym → ℝ) (D : Sym → St → St) : St → List Sym → ℝ
  | _, [] => 1
  | σ, a :: w => L σ [a] * genProb L D (D a σ) w

/- Paper: Proposition 167 "Refinement law and generating process" (Section 2.9);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
/-- Item 3: the process generates strings with the probabilities of the state law.
State laws are prefix laws on strings: `L σ [] = 1`, nonnegativity, and
`L σ (a :: w) = 0` when `L σ [a] = 0`. -/
theorem genProb_eq (L : St → List Sym → ℝ) (D : Sym → St → St)
    (h0 : ∀ σ, L σ [] = 1) (hnn : ∀ σ w, 0 ≤ L σ w)
    (hmono : ∀ σ a w, L σ [a] = 0 → L σ (a :: w) = 0)
    (hD : ∀ σ a w, 0 < L σ [a] → L (D a σ) w = L σ (a :: w) / L σ [a]) :
    ∀ σ w, genProb L D σ w = L σ w := by
  intro σ w
  induction w generalizing σ with
  | nil => simp [genProb, h0]
  | cons a w ih =>
    simp only [genProb, ih]
    rcases (hnn σ [a]).lt_or_eq with hpos | hzero
    · rw [hD σ a w hpos]
      field_simp
    · rw [← hzero, zero_mul, hmono σ a w hzero.symm]

end Process

section PrefixProcess
variable {Ω Sym : Type*} [Fintype Ω] [DecidableEq Sym] {μ : Ω → ℝ} (Y : Ω → List Sym)

/- Paper: Definition 159 "Finite probabilistic language" (Section 2.9);
   Definition 161 "Cylinder, continuation law, and text context" (Section 2.9). -/
/-- Prefixes of positive probability as states. -/
def PosPrefix (μ : Ω → ℝ) (Y : Ω → List Sym) : Type _ := {x : List Sym // 0 < cylP μ Y x}

/- Paper: Definition 161 "Cylinder, continuation law, and text context" (Section 2.9). -/
/-- Refinement of a prefix by a symbol `a`; for zero probability the state does not change
(this does not affect the generation probability). -/
def prefixStep (a : Sym) (x : PosPrefix μ Y) : PosPrefix μ Y :=
  if h : 0 < cylP μ Y (x.1 ++ [a]) then ⟨x.1 ++ [a], h⟩ else x

/- Paper: Proposition 167 "Refinement law and generating process" (Section 2.9). -/
/-- Item 3 for the prefixes themselves: `σ = x`, `D_a x = xa`. -/
theorem genProb_prefix (hμ : ∀ ω, 0 ≤ μ ω) (x : PosPrefix μ Y) (w : List Sym) :
    genProb (fun x : PosPrefix μ Y => contP μ Y x.1) (prefixStep Y) x w = contP μ Y x.1 w := by
  apply genProb_eq
  · intro σ
    unfold contP
    rw [List.append_nil]
    exact div_self (ne_of_gt σ.2)
  · intro σ w
    exact contP_nonneg Y hμ _ _
  · intro σ a w h0
    have hle : cylP μ Y (σ.1 ++ a :: w) ≤ cylP μ Y (σ.1 ++ [a]) := by
      have := cylP_mono Y hμ (σ.1 ++ [a]) w
      simpa [List.append_assoc] using this
    have hz : cylP μ Y (σ.1 ++ [a]) = 0 := by
      unfold contP at h0
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h (ne_of_gt σ.2)
    unfold contP
    rw [le_antisymm (hle.trans hz.le) (cylP_nonneg Y hμ _), zero_div]
  · intro σ a w hpos
    have hp := cylP_pos_of_contP_pos Y hμ hpos
    simp only [prefixStep, hp, dif_pos]
    exact refine_law Y hμ hp w

end PrefixProcess

/-! ## Hierarchy of observations -/

section Hierarchy
variable {W A B : Type*} [Fintype W] [DecidableEq A] [DecidableEq B]

/- Paper: Definition 163 "Hierarchy of continuation observations" (Section 2.9);
   Definition 165 "Joint distribution" (Section 2.9). -/
/-- Image of the law `p` on `W` under the map `C`. -/
def push (C : W → A) (p : W → ℝ) (b : A) : ℝ := ∑ w ∈ univ.filter (fun w => C w = b), p w

/- Paper: Definition 163 "Hierarchy of continuation observations" (Section 2.9);
   Proposition 171 "Composition of blocks" (Section 2.10);
   Proposition 743 "Composition of joint semantic operations" (Section 8.1). -/
/-- The image under a composition is the iterated image: `p^{(j−1)} = (g_j)_# p^{(j)}`. -/
theorem push_comp [Fintype A] (C : W → A) (g : A → B) (p : W → ℝ) :
    push (g ∘ C) p = push g (push C p) := by
  funext b
  unfold push
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun w => (g ∘ C) w = b))
    (t := univ.filter (fun a => g a = b)) (g := C) (by intro w hw; simpa using hw)]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp only [mem_filter, mem_univ, true_and, Function.comp] at hx ⊢
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by rw [h]; exact hx, h⟩

/- Paper: Definition 163 "Hierarchy of continuation observations" (Section 2.9);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
/-- Equality of laws at level `j` implies equality of laws at all coarser levels. -/
theorem push_eq_of_finer [Fintype A] (C : W → A) (g : A → B) {p p' : W → ℝ}
    (h : push C p = push C p') : push (g ∘ C) p = push (g ∘ C) p' := by
  rw [push_comp, push_comp, h]

end Hierarchy

/-! ## Marginals do not determine the joint object -/

/-- Uniform measure on `{(0,0),(1,1)}`. -/
def jointDiag (p : Fin 2 × Fin 2) : ℝ := if p.1 = p.2 then 1 / 2 else 0

/-- Uniform measure on `{(0,1),(1,0)}`. -/
def jointAnti (p : Fin 2 × Fin 2) : ℝ := if p.1 = p.2 then 0 else 1 / 2

/- Paper: Proposition 743 "Composition of joint semantic operations" (Section 8.1). -/
theorem marginals_not_determine :
    (∀ a : Fin 2, ∑ b, jointDiag (a, b) = ∑ b, jointAnti (a, b)) ∧
    (∀ b : Fin 2, ∑ a, jointDiag (a, b) = ∑ a, jointAnti (a, b)) ∧
    (∑ p : Fin 2 × Fin 2, (if p.1 = p.2 then jointDiag p else 0)) = 1 ∧
    (∑ p : Fin 2 × Fin 2, (if p.1 = p.2 then jointAnti p else 0)) = 0 := by
  refine ⟨fun a => ?_, fun b => ?_, ?_, ?_⟩
  · fin_cases a <;> simp [jointDiag, jointAnti, Fin.sum_univ_two]
  · fin_cases b <;> simp [jointDiag, jointAnti, Fin.sum_univ_two]
  · simp [jointDiag, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [jointAnti, Fintype.sum_prod_type, Fin.sum_univ_two]

end

end LTIntRelease.LTInt.P01R
