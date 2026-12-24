/- Helper lemmas of Section A.1: the triangular function of a selector and the affine forms of the local update. -/
import LTIntRelease.AppendixA.Section01.Definitions

namespace LTIntRelease.LTInt.AppA
open Finset Ch1
noncomputable section

theorem selectorRadius_pos (j : ℕ) : 0 < selectorRadius j := by
  unfold selectorRadius
  positivity

theorem bosMean_pos (i : ℕ) : 0 < bosMean i := by
  unfold bosMean
  positivity

theorem bosMean_le_one (i : ℕ) : bosMean i ≤ 1 := by
  unfold bosMean
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem bosMean_anti {i j : ℕ} (h : i ≤ j) : bosMean j ≤ bosMean i := by
  unfold bosMean
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem bosMean_sub (j : ℕ) : bosMean j - bosMean (j + 1) = selectorRadius j := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h3 : (j : ℝ) + 2 ≠ 0 := by positivity
  unfold bosMean selectorRadius
  push_cast
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (by positivity)]
  ring

theorem selectorRadius_anti (j : ℕ) : selectorRadius (j + 1) ≤ selectorRadius j := by
  unfold selectorRadius
  push_cast
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem selectorRadius_le_one (j : ℕ) : selectorRadius j ≤ 1 := by
  unfold selectorRadius
  rw [div_le_one (by positivity)]
  have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem selector_center (j : ℕ) : selector j (2 + bosMean j) = 1 := by
  have h := selectorRadius_pos j
  unfold selector
  rw [sub_self, zero_add, zero_sub, max_eq_left h.le, max_self, max_eq_right (by linarith), mul_zero, sub_zero,
    add_zero, div_self h.ne']

theorem selector_right {j : ℕ} {x : ℝ} (hx : 2 + bosMean j + selectorRadius j ≤ x) : selector j x = 0 := by
  have h := selectorRadius_pos j
  unfold selector
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  rw [show x - (2 + bosMean j) + selectorRadius j - 2 * (x - (2 + bosMean j)) +
    (x - (2 + bosMean j) - selectorRadius j) = 0 by ring, zero_div]

theorem selector_left {j : ℕ} {x : ℝ} (hx : x ≤ 2 + bosMean j - selectorRadius j) : selector j x = 0 := by
  have h := selectorRadius_pos j
  unfold selector
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  norm_num

open Classical in
/-- The value of a selector on the reference input. -/
theorem selectorValue_eq {A : Type*} (s : ℕ → Option A) (j : ℕ) (a : A) (i : ℕ) :
    selectorValue s j a i = if i = j ∧ s i = some a then 1 else 0 := by
  unfold selectorValue
  by_cases ha : s i = some a
  · rw [if_pos ha, mul_one, add_comm (bosMean i)]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg fun h => hij.ne h.1]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine selector_right ?_
      have h1 := bosMean_anti (show i ≤ j' by omega)
      have h2 := bosMean_sub j'
      have h3 := selectorRadius_anti j'
      linarith
    · rw [if_pos ⟨rfl, ha⟩, selector_center]
    · rw [if_neg fun h => hij.ne' h.1]
      refine selector_left ?_
      have h1 := bosMean_anti (show j + 1 ≤ i by omega)
      have h2 := bosMean_sub j
      linarith
  · rw [if_neg ha, if_neg fun h => ha h.2]
    refine selector_left ?_
    have h1 := bosMean_le_one i
    have h2 := bosMean_pos j
    have h3 := selectorRadius_le_one j
    linarith

/-- The affine form `x ↦ x_p + 2 x_q + b` of a working state. -/
def argumentForm {D : ℕ} (p q : Fin D) (b : ℝ) : WorkingState D →ᵃ[ℝ] ℝ where
  toFun x := x p + 2 * x q + b
  linear := LinearMap.proj p + (2 : ℝ) • LinearMap.proj q
  map_vadd' x v := by
    show (v p + x p) + 2 * (v q + x q) + b = (v p + 2 * v q) + (x p + 2 * x q + b)
    ring

/-- The bias and the coefficient of the three hinges of one selector. -/
def hingeShift (j : ℕ) (m : Fin 3) : ℝ :=
  -(2 + bosMean j) + (if m = 0 then selectorRadius j else if m = 1 then 0 else -selectorRadius j)

def hingeWeight (j : ℕ) (m : Fin 3) : ℝ := (if m = 1 then -2 else 1) / selectorRadius j

theorem sum_hinges (j : ℕ) (x : ℝ) : ∑ m, hingeWeight j m * max (x + hingeShift j m) 0 = selector j x := by
  rw [Fin.sum_univ_three]
  have h0 : hingeShift j 0 = -(2 + bosMean j) + selectorRadius j := rfl
  have h1 : hingeShift j 1 = -(2 + bosMean j) + 0 := rfl
  have h2 : hingeShift j 2 = -(2 + bosMean j) + -selectorRadius j := rfl
  have g0 : hingeWeight j 0 = 1 / selectorRadius j := rfl
  have g1 : hingeWeight j 1 = -2 / selectorRadius j := rfl
  have g2 : hingeWeight j 2 = 1 / selectorRadius j := rfl
  rw [h0, h1, h2, g0, g1, g2]
  unfold selector
  rw [show x + (-(2 + bosMean j) + selectorRadius j) = x - (2 + bosMean j) + selectorRadius j by ring,
    show x + (-(2 + bosMean j) + 0) = x - (2 + bosMean j) by ring,
    show x + (-(2 + bosMean j) + -selectorRadius j) = x - (2 + bosMean j) - selectorRadius j by ring]
  ring

open Classical in
/-- The code is the normalized indicator of the tokens of the first `k` positions. -/
theorem prefixCode_eq {A : Type*} (k : ℕ) (w : List A) (j : Fin k) (a : A) :
    prefixCode k w j a = if w[(j : ℕ)]? = some a then 1 / ((w.length : ℝ) + 1) else 0 := by
  unfold prefixCode
  have h : ∀ i ∈ range (w.length + 1), selectorValue (tokenAt w) (j + 1) a i =
      if i = (j : ℕ) + 1 then (if w[(j : ℕ)]? = some a then 1 else 0) else 0 := by
    intro i _
    rw [selectorValue_eq]
    by_cases hi : i = (j : ℕ) + 1
    · subst hi
      rw [if_pos rfl]
      have e : tokenAt w ((j : ℕ) + 1) = w[(j : ℕ)]? := rfl
      rw [e]
      by_cases ha : w[(j : ℕ)]? = some a
      · rw [if_pos ⟨rfl, ha⟩, if_pos ha]
      · rw [if_neg fun h => ha h.2, if_neg ha]
    · rw [if_neg fun h => hi h.1, if_neg hi]
  rw [sum_congr rfl h]
  by_cases ha : w[(j : ℕ)]? = some a
  · have hj : (j : ℕ) < w.length := by
      by_contra hn
      rw [List.getElem?_eq_none (not_lt.1 hn)] at ha
      cases ha
    rw [if_pos ha, sum_ite_eq' (range (w.length + 1)) ((j : ℕ) + 1) fun _ => (1 : ℝ),
      if_pos (mem_range.2 (by omega)), mul_one, if_pos ha]
  · simp only [if_neg ha, ite_self, sum_const_zero, mul_zero]

end
end LTIntRelease.LTInt.AppA
