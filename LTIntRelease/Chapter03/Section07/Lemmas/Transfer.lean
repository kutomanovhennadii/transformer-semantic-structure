/- Lemmas of Section 3.7 (Chapter 3): the transfer of an elementary residual diagram by a map `A` of the
stabilizer of the normalization (the converse part of the first item of Theorem 302). -/
import Mathlib
import LTIntRelease.Chapter03.Section07.Lemmas.Wild

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

variable {S : ResidualScheme}

/-- The recoding of the transfer by `A`: all residual maps equal `A`, the gauges are the identity,
`σ = id`. -/
def transferRecoding (S : ResidualScheme) (A : ResGL S.width) : Recoding S where
  bndLin _ := A
  bndShift _ := 0
  blockOut _ := A
  writerOut _ := A
  normOut _ := A
  gaugeT _ := 1
  gaugeP _ := 1
  sigma := 1

/-- The diagram obtained from `G` by the transfer `R_k ↦ R_k A⁻¹`, `W_k ↦ A W_k`, `P_k ↦ P_k A⁻¹`,
`Q_k ↦ Q_k A⁻¹`, `v ↦ A v`, `c ↦ c A⁻¹`. -/
def transferDiagram (G : ResidualDiagram S) (A : ResGL S.width) : ResidualDiagram S where
  reader k := G.reader k * A⁻¹.1
  writer k := A.1 * G.writer k
  readP k := G.readP k * A⁻¹.1
  readQ k := G.readQ k * A⁻¹.1
  marks a := (transferRecoding S A).markMap a (G.marks a)
  tabT := G.tabT
  tabP := G.tabP

lemma transfer_aligns (G : ResidualDiagram S) (A : ResGL S.width)
    (hA : A ∈ normStabilizer S.width S.nu) :
    (transferRecoding S A).Aligns G (transferDiagram G A) := by
  have hsig : (transferRecoding S A).sigma = 1 := rfl
  unfold Recoding.Aligns
  dsimp only
  rw [hsig]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ x u
    simp [Recoding.bnd, transferRecoding, Matrix.mulVec_add]
  · intro ℓ w
    exact map_sum (Matrix.mulVecLin A.1) _ _
  · intro mm x
    have := hA x
    simpa [Recoding.bnd, transferRecoding] using this
  · intro k
    rw [permute_one_reader]
    simp [transferDiagram, transferRecoding]
  · intro k
    rw [permute_one_writer]
    simp [transferDiagram, transferRecoding]
  · intro k
    rw [permute_one_readP]
    simp [transferDiagram, transferRecoding]
  · intro k
    rw [permute_one_readQ]
    simp [transferDiagram, transferRecoding]
  · intro a
    rfl
  · intro k
    rfl
  · intro k
    rfl

end

end LTIntRelease.LTInt.Ch3
