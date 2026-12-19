/- Operational factorization and semantic capacity.
Related numbered paper statements: 167, 168, 187. -/
import LTIntRelease.Chapter04.Core.Core

namespace LTIntRelease.LTInt.P03

noncomputable section

def silu (t : ℝ) : ℝ := t / (1 + Real.exp (-t))

theorem silu_pos {t : ℝ} (ht : 0 < t) : 0 < silu t := by
  unfold silu; exact div_pos ht (by positivity)

def tStar (d eps : ℝ) : ℝ := 1 / Real.sqrt (1/d+eps)

def alpha (d eps : ℝ) : ℝ := 1 / (silu (tStar d eps)*tStar d eps)

def normalizedFirst (d eps : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 / Real.sqrt ((x.1^2+x.2^2)/d+eps)

def residualF (d eps : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1-alpha d eps*silu (normalizedFirst d eps x)*normalizedFirst d eps x,x.2)

theorem tStar_pos {d eps : ℝ} (hd : 0 < d) (he : 0 < eps) : 0 < tStar d eps := by
  unfold tStar; positivity

/- Paper statement 187 (partial). -/
theorem witness_zero (d eps : ℝ) : residualF d eps (0,0) = (0,0) := by
  simp [residualF,normalizedFirst]

/- Paper statement 187 (partial). -/
theorem witness_e1 {d eps : ℝ} (hd : 0 < d) (he : 0 < eps) :
    residualF d eps (1,0) = (0,0) := by
  have ht : 0 < tStar d eps := tStar_pos hd he
  have hs : 0 < silu (tStar d eps) := silu_pos ht
  have hn : normalizedFirst d eps (1,0) = tStar d eps := by norm_num [normalizedFirst,tStar]
  apply Prod.ext
  · change 1-alpha d eps*silu (normalizedFirst d eps (1,0))*normalizedFirst d eps (1,0) = 0
    rw [hn]
    unfold alpha
    field_simp [ne_of_gt ht,ne_of_gt hs]
  · rfl

/- Paper statement 187 (partial). -/
theorem witness_e2 (d eps : ℝ) : residualF d eps (0,1) = (0,1) := by
  simp [residualF,normalizedFirst]

/- Paper statement 187 (partial). -/
theorem witness_no_reversible {d eps : ℝ} (hd : 0 < d) (he : 0 < eps) :
    ¬ ∃ c : (ℝ × ℝ) → (ℝ × ℝ), ∀ x, c (residualF d eps x) = x := by
  rintro ⟨c,hc⟩
  have ha := hc (0,0)
  have hb := hc (1,0)
  rw [witness_zero] at ha
  rw [witness_e1 hd he] at hb
  have hh := congrArg Prod.fst (ha.symm.trans hb)
  norm_num at hh

def normScalar (d eps t : ℝ) : ℝ := t / Real.sqrt (t^2/d+eps)

/- Paper statement 167 (partial). -/
theorem nonlinear_three_points {d eps : ℝ} (hd : 0 < d) (he : 0 < eps) :
    normScalar d eps 2 ≠ 2*normScalar d eps 1 := by
  have h1 : 0 < Real.sqrt (1/d+eps) := by positivity
  have h4 : 0 < Real.sqrt (4/d+eps) := by positivity
  have hlt : 1/d+eps < 4/d+eps := by
    have hp : 0 < 1/d := by positivity
    linarith [show 4/d = 4*(1/d) by ring]
  have hsq : Real.sqrt (1/d+eps) < Real.sqrt (4/d+eps) :=
    Real.sqrt_lt_sqrt (by positivity) hlt
  intro h
  have hn : 2 / Real.sqrt (4/d+eps) = 2*(1/Real.sqrt (1/d+eps)) := by
    simpa [normScalar, show (2 : ℝ)^2 = 4 by norm_num] using h
  have hn' : 2/Real.sqrt (4/d+eps) = 2/Real.sqrt (1/d+eps) := by
    calc
      _ = 2*(1/Real.sqrt (1/d+eps)) := hn
      _ = _ := by ring
  have hcross := (div_eq_div_iff (ne_of_gt h4) (ne_of_gt h1)).1 hn'
  linarith

/- Paper statement 168 (partial). -/
theorem single_reader_rank_obstruction (a b u v : ℝ)
    (h11 : a*u = -1) (h12 : a*v = 0) (h21 : b*u = 0) (h22 : b*v = 1) : False := by
  have he : (a*u)*(b*v) = (a*v)*(b*u) := by ring
  rw [h11,h12,h21,h22] at he
  norm_num at he

end

end LTIntRelease.LTInt.P03

