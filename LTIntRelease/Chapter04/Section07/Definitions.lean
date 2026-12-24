/- Chapter 4, Section 4.7 of the paper: "Recovery of invariants from the output".
Definitions used by the statements of `Section07.lean`: the overlap graph of responses (Definition 430),
the number of messages `m` (Proposition 437), the label distance `δ` (Proposition 440), the matrices `B`
and `C` (Corollary 434) and the two-block transformer of Proposition 442.
Definitions 427, 429, 436 are in `Core/Suffix.lean` (see `Section07.lean`). -/
import LTIntRelease.Chapter04.Core.Suffix
import LTIntRelease.Chapter04.Core.Core
import LTIntRelease.Chapter01.Section02.Definitions

namespace LTIntRelease.LTInt.Ch4
open LTIntRelease.LTInt.P03
noncomputable section

section Graph
variable {A Y : Type*}

/-- Definition 430. The overlap graph of responses on the set of labels: two distinct labels are joined
by an edge if and only if their sets of responses `U a` and `U b` intersect. -/
def overlapGraph (U : A → Set Y) : SimpleGraph A where
  Adj a b := a ≠ b ∧ Suffix.overlap U a b
  symm := fun _ _ h => ⟨h.1.symm, h.2.elim fun y hy => ⟨y, hy.2, hy.1⟩⟩
  loopless := fun _ h => h.1 rfl

/-- Proposition 437. The largest number `m` of labels of a set `S ∈ 𝓕` that is independent in the graph `G`. -/
def maxMessages (G : SimpleGraph A) (F : Set (Finset A)) : ℕ :=
  sSup {n | ∃ S ∈ F, G.IsIndepSet (S : Set A) ∧ S.card = n}

/-- Corollary 434. The subspace of the recoverable functions (Definition 429) of the space `ℝ^A`. -/
def recoverable (U : A → Set Y) : Submodule ℝ (A → ℝ) where
  carrier := {f | Suffix.Reads U f}
  zero_mem' := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨d, hd⟩ ⟨e, he⟩
    exact ⟨fun y => d y + e y, fun a y hy => by
      show d ⟨y, a, hy⟩ + e ⟨y, a, hy⟩ = f a + g a
      rw [hd a y hy, he a y hy]⟩
  smul_mem' := by
    rintro c f ⟨d, hd⟩
    exact ⟨fun y => c * d y, fun a y hy => by
      show c * d ⟨y, a, hy⟩ = c * f a
      rw [hd a y hy]⟩

/-- Corollary 434. The matrix `B`: its columns are the values on `A` of the vectors of the chosen basis
`b` of the subspace `V`, that is, it sends the coordinates in the basis to the function on `A`. -/
def basisMatrix {ι : Type*} (V : Submodule ℝ (A → ℝ)) (b : Basis ι ℝ V) : Matrix A ι ℝ :=
  Matrix.of fun a i => (b i : A → ℝ) a

/-- Corollary 434. The matrix `C` of the edge differences: the edge `e` is oriented from `s e` to `t e`,
and the row of `e` takes the difference `f (t e) - f (s e)` of the values at its endpoints. -/
def edgeMatrix [DecidableEq A] {E : Type*} (s t : E → A) : Matrix E A ℝ :=
  Matrix.of fun e a => (if a = t e then 1 else 0) - (if a = s e then 1 else 0)

end Graph

section Distance
variable {X A : Type*} {E : Type*} [NormedAddCommGroup E]

/-- Proposition 440. The smallest distance `δ(a, b)` between the exact outputs `R x` and `R x'` of the
cases `x`, `x'` with the labels `I x = a`, `I x' = b`. -/
def labelDistance (I : X → A) (R : X → E) (a b : A) : ℝ :=
  ⨅ p : {p : X × X // I p.1 = a ∧ I p.2 = b}, ‖R p.1.1 - R p.1.2‖

end Distance

/-! ### Proposition 442. The two-block transformer of width two -/

/-- The number of ones in a prefix of two binary tokens. -/
def ones (a : Fin 2 → Bool) : ℕ := (Finset.univ.filter fun j => a j = true).card

/-- The positions permitted at the position `i` by the causal mask are `1, …, i`; the softmax
normalizer on this set is nonempty. -/
instance causalNonempty {n : ℕ} (i : Fin n) : Nonempty (Finset.Iic i) :=
  ⟨⟨i, Finset.mem_Iic.2 le_rfl⟩⟩

/-- Proposition 442. The data of a two-block causal transformer of width two with one head per block:
the embeddings of the binary tokens, two blocks with RMS normalization before attention (Definition 19)
with the additive constants `eps₁`, `eps₂`, the additive constant `epsF` of the final normalization,
and the output matrix. -/
structure TwoBlockTransformer (q v : ℕ) where
  /-- the embedding of the token. -/
  embed : Bool → Fin 2 → ℝ
  /-- the first block. -/
  block₁ : Ch1.PreNormBlock 2 q v
  /-- the second block. -/
  block₂ : Ch1.PreNormBlock 2 q v
  /-- the additive constant under the root of the normalization of the first block. -/
  eps₁ : ℝ
  /-- the additive constant under the root of the normalization of the second block. -/
  eps₂ : ℝ
  /-- the additive constant under the root of the final normalization. -/
  epsF : ℝ
  /-- the output matrix, applied to the finally normalized state. -/
  unembed : Matrix (Fin 2) (Fin 2) ℝ
  eps₁_pos : 0 < eps₁
  eps₂_pos : 0 < eps₂
  epsF_pos : 0 < epsF

namespace TwoBlockTransformer
variable {q v : ℕ} (T : TwoBlockTransformer q v)

/-- Proposition 442. The state of the complete live boundary between the two blocks: the output of the
first block, at all positions of the text `a`. Attention is causal with softmax weights. -/
def boundary {n : ℕ} (a : Fin n → Bool) : Fin n → Fin 2 → ℝ :=
  T.block₁.output T.eps₁ (fun _ i => Finset.Iic i)
    (fun _ i => Ch1.softmaxNormalizer (Finset.Iic i)) (fun j => T.embed (a j))

/-- Proposition 442. The state after the second block. -/
def secondOutput {n : ℕ} (a : Fin n → Bool) : Fin n → Fin 2 → ℝ :=
  T.block₂.output T.eps₂ (fun _ i => Finset.Iic i)
    (fun _ i => Ch1.softmaxNormalizer (Finset.Iic i)) (T.boundary a)

/-- Proposition 442. The logits of the next token at the position `i`: the output matrix applied to the
finally normalized state. -/
def logits {n : ℕ} (a : Fin n → Bool) (i : Fin n) : Fin 2 → ℝ :=
  T.unembed.mulVec (Ch1.rmsNorm T.epsF (fun _ => 1) (fun _ => 0) (T.secondOutput a i))

/-- Proposition 442. The distribution of the next token at the position `i`, a point of the binary
simplex. -/
def nextToken {n : ℕ} (a : Fin n → Bool) (i : Fin n) : Fin 2 → ℝ :=
  fun t => Real.exp (T.logits a i t) / ∑ s, Real.exp (T.logits a i s)

end TwoBlockTransformer

end
end LTIntRelease.LTInt.Ch4
