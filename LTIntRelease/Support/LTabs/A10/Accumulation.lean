/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Proposition 92. -/
import LTIntRelease.Support.LTabs.A10.Compare

/-! Accumulation of differences along finite autoregressive generation.

The Bhattacharyya coefficient (`affinity`) of two path laws is multiplicative along the generated
history (`pathAffinity_succ`). Hence uniform per-step bounds on the conditional affinities give
two-sided product bounds for the path laws (`path_affinity_bounds`), the squared Hellinger distance
(`deficit`) obeys `1 - ∏(1 - δ_t) ≤ H² ≤ 1 - ∏(1 - ε_t)` (`path_deficit_two_sided`), and, since
`H² ≤ TV` (`deficit_le_tv`), the total variation is at least `1 - ∏(1 - δ_t)` (`path_tv_lower`). A
direct recursion gives `TV ≤ 1 - ∏(1 - τ_t)` for per-step total variation bounds `τ_t`
(`path_tv_product`). -/

namespace LTIntRelease.LTabs.A10
open scoped BigOperators
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section
universe u v

local instance accPathFintype {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

/-- Splitting the first factor of a product over a shifted range. -/
theorem prod_shift_succ (f : ℕ → ℝ) (m n : ℕ) :
    ∏ t ∈ Finset.range (n+1), f (m + t) = f m * ∏ t ∈ Finset.range n, f (m + 1 + t) := by
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  congr 1
  omega

/-- **Two-sided product bounds for the affinity of path laws.** -/
theorem path_affinity_bounds {A : Type u} [Fintype A] (p q : Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q) (lo hi : ℕ → ℝ)
    (hlo : ∀ t, 0 ≤ lo t) (hhi : ∀ t, 0 ≤ hi t)
    (hstep_lo : ∀ g : List A, lo g.length ≤ affinity (p g) (q g))
    (hstep_hi : ∀ g : List A, affinity (p g) (q g) ≤ hi g.length) (n : ℕ) (h : List A) :
    ∏ t ∈ Finset.range n, lo (h.length + t) ≤ affinity (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) ∧
      affinity (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) ≤ ∏ t ∈ Finset.range n, hi (h.length + t) := by
  induction n generalizing h with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    constructor
    · change (1:ℝ) ≤ ∑ _ : PUnit, Real.sqrt 1 * Real.sqrt 1
      simp
    · change (∑ _ : PUnit, Real.sqrt 1 * Real.sqrt 1) ≤ (1:ℝ)
      simp
  | succ n ih =>
    have hL0 : 0 ≤ ∏ t ∈ Finset.range n, lo (h.length + 1 + t) :=
      Finset.prod_nonneg (fun t _ => hlo _)
    have hU0 : 0 ≤ ∏ t ∈ Finset.range n, hi (h.length + 1 + t) :=
      Finset.prod_nonneg (fun t _ => hhi _)
    have hchild : ∀ a,
        ∏ t ∈ Finset.range n, lo (h.length + 1 + t) ≤
          affinity (pathMass.{u,v} p n (h ++ [a])) (pathMass.{u,v} q n (h ++ [a])) ∧
        affinity (pathMass.{u,v} p n (h ++ [a])) (pathMass.{u,v} q n (h ++ [a])) ≤
          ∏ t ∈ Finset.range n, hi (h.length + 1 + t) := by
      intro a
      simpa [List.length_append, Nat.add_assoc] using ih (h ++ [a])
    have hw : ∀ a, 0 ≤ Real.sqrt (p h a) * Real.sqrt (q h a) := fun a => by positivity
    rw [prod_shift_succ lo, prod_shift_succ hi, pathAffinity_succ p q hp hq n h]
    constructor
    · calc lo h.length * ∏ t ∈ Finset.range n, lo (h.length + 1 + t)
          ≤ affinity (p h) (q h) * ∏ t ∈ Finset.range n, lo (h.length + 1 + t) :=
            mul_le_mul_of_nonneg_right (hstep_lo h) hL0
        _ = ∑ a, Real.sqrt (p h a) * Real.sqrt (q h a) *
              ∏ t ∈ Finset.range n, lo (h.length + 1 + t) := by
            unfold affinity
            rw [Finset.sum_mul]
        _ ≤ ∑ a, Real.sqrt (p h a) * Real.sqrt (q h a) *
              affinity (pathMass.{u,v} p n (h ++ [a])) (pathMass.{u,v} q n (h ++ [a])) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hchild a).1 (hw a))
    · calc ∑ a, Real.sqrt (p h a) * Real.sqrt (q h a) *
              affinity (pathMass.{u,v} p n (h ++ [a])) (pathMass.{u,v} q n (h ++ [a]))
          ≤ ∑ a, Real.sqrt (p h a) * Real.sqrt (q h a) *
              ∏ t ∈ Finset.range n, hi (h.length + 1 + t) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hchild a).2 (hw a))
        _ = affinity (p h) (q h) * ∏ t ∈ Finset.range n, hi (h.length + 1 + t) := by
            unfold affinity
            rw [Finset.sum_mul]
        _ ≤ hi h.length * ∏ t ∈ Finset.range n, hi (h.length + 1 + t) :=
            mul_le_mul_of_nonneg_right (hstep_hi h) hU0

/-- **Two-sided law for the squared Hellinger distance of path laws.** -/
theorem path_deficit_two_sided {A : Type u} [Fintype A] (p q : Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q) (δ ε : ℕ → ℝ)
    (hδ : ∀ t, δ t ≤ 1) (hε : ∀ t, ε t ≤ 1)
    (hlow : ∀ g : List A, δ g.length ≤ deficit (p g) (q g))
    (hup : ∀ g : List A, deficit (p g) (q g) ≤ ε g.length) (n : ℕ) (h : List A) :
    1 - ∏ t ∈ Finset.range n, (1 - δ (h.length + t)) ≤
        deficit (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) ∧
      deficit (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) ≤
        1 - ∏ t ∈ Finset.range n, (1 - ε (h.length + t)) := by
  have hb := path_affinity_bounds p q hp hq (fun t => 1 - ε t) (fun t => 1 - δ t)
    (fun t => show (0:ℝ) ≤ 1 - ε t by linarith [hε t])
    (fun t => show (0:ℝ) ≤ 1 - δ t by linarith [hδ t])
    (fun g => show 1 - ε g.length ≤ affinity (p g) (q g) by
      have := hup g
      unfold deficit at this
      linarith)
    (fun g => show affinity (p g) (q g) ≤ 1 - δ g.length by
      have := hlow g
      unfold deficit at this
      linarith) n h
  beta_reduce at hb
  unfold deficit
  constructor
  · linarith [hb.2]
  · linarith [hb.1]

/-- **Lower half alone**: per-step lower bounds force the path laws apart. -/
theorem path_deficit_lower {A : Type u} [Fintype A] (p q : Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q) (δ : ℕ → ℝ) (hδ : ∀ t, δ t ≤ 1)
    (hlow : ∀ g : List A, δ g.length ≤ deficit (p g) (q g)) (n : ℕ) (h : List A) :
    1 - ∏ t ∈ Finset.range n, (1 - δ (h.length + t)) ≤
      deficit (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) := by
  have hb := (path_affinity_bounds p q hp hq (fun _ => 0) (fun t => 1 - δ t)
    (fun _ => le_refl 0)
    (fun t => show (0:ℝ) ≤ 1 - δ t by linarith [hδ t])
    (fun g => show (0:ℝ) ≤ affinity (p g) (q g) from affinity_nonneg _ _)
    (fun g => show affinity (p g) (q g) ≤ 1 - δ g.length by
      have := hlow g
      unfold deficit at this
      linarith) n h).2
  beta_reduce at hb
  unfold deficit
  linarith

/-- The squared Hellinger distance does not exceed the total variation. -/
theorem deficit_le_tv {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) : deficit p q ≤ tv p q := by
  have key : ∀ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 ≤ |p a - q a| := by
    intro a
    have h1 := Real.sqrt_nonneg (p a)
    have h2 := Real.sqrt_nonneg (q a)
    have e1 := Real.sq_sqrt (hp.1 a)
    have e2 := Real.sq_sqrt (hq.1 a)
    have hpq : p a - q a =
        (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) := by
      linear_combination -e1 + e2
    have hs : 0 ≤ Real.sqrt (p a) + Real.sqrt (q a) := by positivity
    have habs : |Real.sqrt (p a) - Real.sqrt (q a)| ≤ Real.sqrt (p a) + Real.sqrt (q a) := by
      rw [abs_le]
      constructor <;> linarith
    rw [hpq, abs_mul, abs_of_nonneg hs, ← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => key a)
  rw [twice_deficit p q hp hq] at hsum
  unfold tv
  linarith

/-- **Total variation of path laws is bounded below by the accumulated per-step lower bounds.** -/
theorem path_tv_lower {A : Type u} [Fintype A] (p q : Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q) (δ : ℕ → ℝ) (hδ : ∀ t, δ t ≤ 1)
    (hlow : ∀ g : List A, δ g.length ≤ deficit (p g) (q g)) (n : ℕ) (h : List A) :
    1 - ∏ t ∈ Finset.range n, (1 - δ (h.length + t)) ≤
      tv (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) :=
  (path_deficit_lower p q hp hq δ hδ hlow n h).trans
    (deficit_le_tv _ _ (pathMass_normalized p hp n h) (pathMass_normalized q hq n h))

/-- The minimum of two numbers through their sum and distance. -/
theorem min_eq_half (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [min_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    ring

/-- One letter of the first step: the contribution splits into the overlap and the difference. -/
theorem letter_bound {Y : Type*} [Fintype Y] (x y : ℝ) (P Q : Y → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hP : Normalized P) (hQ : Normalized Q) :
    ∑ w, |x * P w - y * Q w| ≤ min x y * ∑ w, |P w - Q w| + |x - y| := by
  rcases le_total y x with hle | hle
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    calc ∑ w, |x * P w - y * Q w|
        ≤ ∑ w, (y * |P w - Q w| + (x - y) * P w) := by
          apply Finset.sum_le_sum
          intro w _
          have e : x * P w - y * Q w = y * (P w - Q w) + (x - y) * P w := by ring
          rw [e]
          refine (abs_add _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg (hP.1 w)]
      _ = y * ∑ w, |P w - Q w| + (x - y) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.2, mul_one]
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    calc ∑ w, |x * P w - y * Q w|
        ≤ ∑ w, (x * |P w - Q w| + -(x - y) * Q w) := by
          apply Finset.sum_le_sum
          intro w _
          have e : x * P w - y * Q w = x * (P w - Q w) + (x - y) * Q w := by ring
          rw [e]
          refine (abs_add _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr hle),
            abs_of_nonneg (hQ.1 w)]
      _ = x * ∑ w, |P w - Q w| + -(x - y) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ.2, mul_one]

/- Paper: Proposition 92 "Total variation through stepwise differences" (Section 1.6). -/
/-- **Product bound for the total variation of path laws** (finite alphabet, direct recursion). -/
theorem path_tv_product {A : Type u} [Fintype A] (p q : Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q) (τ : ℕ → ℝ) (hτ : ∀ t, τ t ≤ 1)
    (hstep : ∀ g : List A, tv (p g) (q g) ≤ τ g.length) (n : ℕ) (h : List A) :
    tv (pathMass.{u,v} p n h) (pathMass.{u,v} q n h) ≤
      1 - ∏ t ∈ Finset.range n, (1 - τ (h.length + t)) := by
  induction n generalizing h with
  | zero =>
    have h0 : tv (pathMass.{u,v} p 0 h) (pathMass.{u,v} q 0 h) = 0 := by
      unfold tv
      change (∑ _ : PUnit, |(1:ℝ) - 1|) / 2 = 0
      simp
    rw [h0]
    simp
  | succ n ih =>
    have hPi0 : 0 ≤ ∏ t ∈ Finset.range n, (1 - τ (h.length + 1 + t)) :=
      Finset.prod_nonneg (fun t _ => by linarith [hτ (h.length + 1 + t)])
    have hchild : ∀ a, tv (pathMass.{u,v} p n (h ++ [a])) (pathMass.{u,v} q n (h ++ [a])) ≤
        1 - ∏ t ∈ Finset.range n, (1 - τ (h.length + 1 + t)) := by
      intro a
      simpa [List.length_append, Nat.add_assoc] using ih (h ++ [a])
    have hsplit : 2 * tv (pathMass.{u,v} p (n+1) h) (pathMass.{u,v} q (n+1) h) =
        ∑ a, ∑ w, |p h a * pathMass.{u,v} p n (h ++ [a]) w - q h a * pathMass.{u,v} q n (h ++ [a]) w| := by
      unfold tv
      rw [mul_div_cancel₀ _ (two_ne_zero)]
      change (∑ x : A × LTIntRelease.Literature.ModernCausal.Stochastic.Path.{u,v} A n,
        |p h x.1 * pathMass.{u,v} p n (h ++ [x.1]) x.2 - q h x.1 * pathMass.{u,v} q n (h ++ [x.1]) x.2|) = _
      rw [Fintype.sum_prod_type]
    have hletter : ∀ a, ∑ w, |p h a * pathMass.{u,v} p n (h ++ [a]) w -
          q h a * pathMass.{u,v} q n (h ++ [a]) w| ≤
        min (p h a) (q h a) * (2 * (1 - ∏ t ∈ Finset.range n, (1 - τ (h.length + 1 + t)))) +
          |p h a - q h a| := by
      intro a
      have hP := pathMass_normalized p hp n (h ++ [a])
      have hQ := pathMass_normalized q hq n (h ++ [a])
      refine (letter_bound _ _ _ _ ((hp h).1 a) ((hq h).1 a) hP hQ).trans ?_
      have h2 : ∑ w, |pathMass.{u,v} p n (h ++ [a]) w - pathMass.{u,v} q n (h ++ [a]) w| =
          2 * tv (pathMass.{u,v} p n (h ++ [a])) (pathMass.{u,v} q n (h ++ [a])) := by
        unfold tv
        ring
      rw [h2]
      have hm : 0 ≤ min (p h a) (q h a) := le_min ((hp h).1 a) ((hq h).1 a)
      have := hchild a
      nlinarith
    have hmin : ∑ a, min (p h a) (q h a) = 1 - tv (p h) (q h) := by
      simp_rw [min_eq_half]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, (hp h).2, (hq h).2]
      unfold tv
      ring
    have htot := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hletter a)
    rw [← hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hmin] at htot
    have htvh : (∑ a, |p h a - q h a|) = 2 * tv (p h) (q h) := by
      unfold tv
      ring
    rw [htvh] at htot
    rw [prod_shift_succ (fun t => 1 - τ t)]
    have hs := hstep h
    have htv0 : 0 ≤ tv (p h) (q h) := tv_nonneg _ _
    nlinarith
