/- Definitions of Section 6.9 of the paper: "What Remains Unknown under an Exact Prediction". The statements are in
`Section09.lean`. -/
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors
import LTIntRelease.Chapter05.Section09.Lemmas.Acquire
import LTIntRelease.Chapter06.Core.ClosureDetection
import LTIntRelease.Chapter06.Section03.Lemmas.Natural
import LTIntRelease.Chapter06.Section04.Lemmas.Tables

namespace LTIntRelease.LTInt.Ch6
open Finset
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section

/-! ### Theorem 668. Two signs for one law -/

section Signs
variable {A X C O S₀ : Type} [Fintype X] [Fintype C] {d r : ℕ} {μ : X → ℝ} {S : X → S₀}

/-- The messages of the lower prefix `x₁(x)` without their projection onto `H`: the neutral substitution at the
boundary that consists of all messages sent from the lower prefix to the later positions. -/
def removedMessages (N : Ch5.CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O) (𝒬 : Ch5.RowPrefixes A X C)
    (H : SemanticSpace μ S r) (x : X) (k j : ℕ) : Fin (d + 1) → ℝ :=
  N.sent (𝒬.x₁ x) k j - H.proj (fun y => N.sent (𝒬.x₁ y) k j) x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear observation of a table of logits on the upper rows. -/
def observed (K : C → (O → ℝ) →ₗ[ℝ] E) (Y : X × C → O → ℝ) (x : X) (c : C) : E := K c (Y (x, c))

/-- `Q_H Y` for the natural response of the network. -/
def naturalPart (N : Ch5.CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O) (𝒬 : Ch5.RowPrefixes A X C)
    (H : SemanticSpace μ S r) (ν : C → ℝ) (K : C → (O → ℝ) →ₗ[ℝ] E) : X → C → E :=
  H.Q ν (observed K fun p => N.response (𝒬.x₂ p))

/-- `Q_H Y⁻` for the response of the network after the neutral substitution. -/
def neutralPart (N : Ch5.CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O) (𝒬 : Ch5.RowPrefixes A X C)
    (H : SemanticSpace μ S r) (ν : C → ℝ) (K : C → (O → ℝ) →ₗ[ℝ] E) : X → C → E :=
  H.Q ν (observed K fun p => N.responseCut 𝒬.m (removedMessages N 𝒬 H p.1) (𝒬.x₂ p))

/-- `j = ⟨d, Q_H Y - Q_H Y⁻⟩` with `d = Q_H Y / ‖Q_H Y‖`: the participation of the record (Definition 618). -/
def recordParticipation (N : Ch5.CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O) (𝒬 : Ch5.RowPrefixes A X C)
    (H : SemanticSpace μ S r) (ν : C → ℝ) (K : C → (O → ℝ) →ₗ[ℝ] E) : ℝ :=
  tableInner μ ν ((tableNorm μ ν (naturalPart N 𝒬 H ν K))⁻¹ • naturalPart N 𝒬 H ν K)
    (naturalPart N 𝒬 H ν K - neutralPart N 𝒬 H ν K)

/-- The cross-entropy of the transformer on the natural prefixes `P` with the weights `ω` and the laws `q`: the risk
of Definition 557. -/
def crossEntropy [Fintype A] [Fintype O] {L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (P : Finset (List A)) (ω : List A → ℝ)
    (q : List A → O → ℝ) (θ : Ch5.ParSpace A O d L w) : ℝ :=
  ∑ p ∈ P, ω p * logLoss (fun l : O → ℝ => Ch5.softmax l) (q p) ((Ch5.transformer ε (Ch5.asTheta θ)).response p)

end Signs

/-! ### Proposition 669. Detection of dependence -/

section Detection
variable {X I : Type} [Fintype X] [DecidableEq X] (m : Ch5.FinWeight X)

/-- The coordinate `i` of the state `Z` as a function of the prefix. -/
def stateCoord (Z : X → I → ℝ) (i : I) : Ch5.WL2 m ℝ := Ch5.WL2.mk m fun y => Z y i

/-- `B`: the linear span of the projections of the coordinates of the state onto `D^⊥`. -/
def dependenceSpace (D : Submodule ℝ (Ch5.WL2 m ℝ)) (Z : X → I → ℝ) : Submodule ℝ (Ch5.WL2 m ℝ) :=
  P05.candidateSpan Dᗮ (stateCoord m Z)

/-- `e_x = 1_{x} / μ(x)`. -/
def rowRepresentative (x : X) : Ch5.WL2 m ℝ := Ch5.WL2.mk m (Pi.single x (m.mass x)⁻¹)

/-- `J u = E[Z u]`. -/
def stateResponse (Z : X → I → ℝ) (u : Ch5.WL2 m ℝ) (i : I) : ℝ := ∑ y, m.mass y * (Z y i * u y)

/-- `b = P_B e_x`. -/
def rowProjection (D : Submodule ℝ (Ch5.WL2 m ℝ)) (Z : X → I → ℝ) (x : X) : dependenceSpace m D Z :=
  (dependenceSpace m D Z).orthogonalProjection (rowRepresentative m x)

end Detection

/-! ### Proposition 671. Exact update of an affine reader -/

namespace NaturalRows
variable {ι Word J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Word] [Fintype J] (N : NaturalRows ι Word)

/-- `H`: the weighted natural inputs `√w_x a_x` of the reader, one column for each row; a trainable bias is a unit
coordinate of the input. -/
def inputTable (a : ι → J → ℝ) : Matrix J ι ℝ := Matrix.of fun j x => Real.sqrt (N.w x) * a x j

/-- `Z`: the weighted probabilistic residuals `√w_x (q_x - p_x)` of the reader, one column for each row. -/
def residualTable (a : ι → J → ℝ) (b : Word → ℝ) (W : EuclideanSpace ℝ (Word × J)) : Matrix Word ι ℝ :=
  Matrix.of fun v x => N.residual univ (readerLogits a b W) (x, v)

end NaturalRows

end
end LTIntRelease.LTInt.Ch6
