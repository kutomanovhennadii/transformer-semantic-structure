/- Helper lemmas for Section 1.6, Theorem 97 (the realization bridge): the scalar product of two
vectors rotated by the angles of the positions `i` and `j` in the plane (RoPE with two dimensions) is
the form `rope2Form`, which depends on the positions through `j - i`; the score of the concrete modern
head is written through it. -/
import LTIntRelease.Support.LTabs.A11.ModernBridge
import LTIntRelease.Support.LTabs.A11.ProfileSmooth

namespace LTIntRelease.LTInt.Ch1
open scoped BigOperators
noncomputable section
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11
open LTIntRelease.LTabs.A11.ParameterProfile
open LTIntRelease.Literature.ModernCausal
open DenseHeads LocalMaps

theorem rope2_e00 (n : ℕ) :
    ropeEntry 2 (fun _ => true) (fun _ => 1) n 0 0 = Real.cos n := by
  simp [ropeEntry, activePair]

theorem rope2_e01 (n : ℕ) :
    ropeEntry 2 (fun _ => true) (fun _ => 1) n 0 1 = -Real.sin n := by
  simp [ropeEntry, activePair]

theorem rope2_e10 (n : ℕ) :
    ropeEntry 2 (fun _ => true) (fun _ => 1) n 1 0 = Real.sin n := by
  simp [ropeEntry, activePair]

theorem rope2_e11 (n : ℕ) :
    ropeEntry 2 (fun _ => true) (fun _ => 1) n 1 1 = Real.cos n := by
  simp [ropeEntry, activePair]

/-- The bilinear form of two rotated plane vectors; it depends on the positions only through
their difference. -/
def rope2Form (u v : V 2) (i j : ℕ) : ℝ :=
  (u 0 * v 0 + u 1 * v 1) * Real.cos ((j : ℝ) - i) +
    (u 1 * v 0 - u 0 * v 1) * Real.sin ((j : ℝ) - i)

theorem rope2_dot (u v : V 2) (i j : ℕ) :
    ∑ c : Fin 2, posEval (rope 2 (fun _ => true) (fun _ => 1)) i u c *
        posEval (rope 2 (fun _ => true) (fun _ => 1)) j v c = rope2Form u v i j := by
  simp only [rope2Form, posEval, rope, Fin.sum_univ_two, rope2_e00, rope2_e01, rope2_e10,
    rope2_e11]
  rw [Real.cos_sub, Real.sin_sub]
  ring

theorem headOf_sum {d w : ℕ} (p : BlockSlot d w → ℝ) (i j : ℕ) (x y : V (d + 1)) :
    (∑ c : Fin (headOf p).qdim, qvec (headOf p) i x c * kvec (headOf p) j y c) =
      rope2Form (evalMap (headOf p).query x) (evalMap (headOf p).key y) i j :=
  rope2_dot _ _ i j

end
end LTIntRelease.LTInt.Ch1
