/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace LTIntRelease.LTabs.A04
open scoped BigOperators NNReal
noncomputable section

def scalarRow (M t : ℝ) : ℝ :=
  (M*Real.exp (M*t)+t*Real.exp (t*t))/(Real.exp (M*t)+Real.exp (t*t))

theorem scalar_row_deriv (M : ℝ) :
    HasDerivAt (scalarRow M) (1/2+M^2/4) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => M*t) M 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul M
  have h2 : HasDerivAt (fun t : ℝ => t*t) 0 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))
  have h3 : HasDerivAt (fun t => Real.exp (M*t)) M 0 := by simpa using h1.exp
  have h4 : HasDerivAt (fun t => Real.exp (t*t)) 0 0 := by simpa using h2.exp
  have hn := (h3.const_mul M).add ((hasDerivAt_id (0:ℝ)).mul h4)
  have hd := h3.add h4
  have H := hn.div hd (by norm_num)
  unfold scalarRow
  convert H using 1
  norm_num
  ring

theorem no_uniform_slice_lipschitz :
    ¬ ∃ L : ℝ≥0, ∀ M : ℝ, LipschitzWith L (scalarRow M) := by
  rintro ⟨L,hL⟩
  let M : ℝ := 2*((L:ℝ)+1)
  have h := norm_deriv_le_of_lipschitz (x₀ := (0:ℝ)) (hL M)
  rw [(scalar_row_deriv M).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  have hl : 0 ≤ (L:ℝ) := L.coe_nonneg
  dsimp [M] at h
  nlinarith [sq_nonneg (L:ℝ)]

theorem scalarRow_attention (M t : ℝ) :
    scalarRow M t = attend (Finset.univ : Finset (Fin 2))
      (fun j => if j=0 then M*t else t*t)
      (fun j => if j=0 then M else t) := by
  unfold scalarRow attend avg soft weight mass
  simp [Fin.sum_univ_two,smul_eq_mul]
  ring

theorem sharp_two_rate (D R : ℝ) :
    avg (Finset.univ : Finset (Fin 2))
      (rate Finset.univ (fun _ => (1:ℝ)/2) (fun j => if j=0 then 0 else R))
      (fun j => if j=0 then 0 else D) = D*R/4 := by
  simp [avg,rate,Fin.sum_univ_two,smul_eq_mul]
  ring

theorem balanced_two_euclidean (r : ℝ) :
    (∑ j : Fin 2,(rate Finset.univ (fun _ => (1:ℝ)/2)
      (fun j => if j=0 then r else -r) j)^2) =
        (∑ j : Fin 2,(if j=0 then r else -r)^2)/4 := by
  simp [rate,avg,Fin.sum_univ_two,smul_eq_mul]
  ring

theorem balanced_two_cross :
    (∑ j : Fin 2,|rate Finset.univ (fun _ => (1:ℝ)/2)
      (fun j => if j=0 then 1 else -1) j|)=1 := by
  norm_num [rate,avg,Fin.sum_univ_two,smul_eq_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  norm_num

end
end LTIntRelease.LTabs.A04
