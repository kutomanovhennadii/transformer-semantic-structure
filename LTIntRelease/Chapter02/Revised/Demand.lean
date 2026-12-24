/- Language and semantic patterns.
In the paper: Section 2.15.
Related paper statements: Definition 209, Proposition 210, Definition 211, Proposition 212. -/
import Mathlib

/- Demand for a pattern and separating text contexts. Entropy and conditional mutual information are defined for finite-valued variables on a finite space with nonnegative masses, using the natural logarithm. The pair (N, C) is represented by one variable Z, so the observation φ(Y, C) is generalized to φ(Y, Z). The chain rule uses a common finite range for the patterns; different ranges can be included in their union. Masses need not be normalized to one. -/

namespace LTIntRelease.LTInt.P01R

noncomputable section

open Finset

/- Entropy and conditional mutual information. -/

section Information

variable {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

/- Probability of the value w of X. -/

def prb {W : Type*} [DecidableEq W] (X : Ω → W) (w : W) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => X ω = w), μ ω

/- Shannon entropy of a finite-valued variable. -/

def ent {W : Type*} [Fintype W] [DecidableEq W] (X : Ω → W) : ℝ :=
  ∑ w, Real.negMulLog (prb μ X w)

/- Conditional mutual information I(X; Y | Z). -/

/- Paper: Definition 209 "Conditional relevance of a pattern" (Section 2.15). -/
def cmi (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : ℝ :=
  ent μ (fun ω => (X ω, Z ω)) + ent μ (fun ω => (Y ω, Z ω)) -
    ent μ (fun ω => (X ω, Y ω, Z ω)) - ent μ Z

/- Conditional independence of X and Y given Z. -/

def CondIndep (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : Prop :=
  ∀ a b c, prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * prb μ Z c =
    prb μ (fun ω => (X ω, Z ω)) (a, c) * prb μ (fun ω => (Y ω, Z ω)) (b, c)

theorem prb_nonneg (hμ : ∀ ω, 0 ≤ μ ω) {W : Type*} [DecidableEq W] (X : Ω → W) (w : W) :
    0 ≤ prb μ X w :=
  Finset.sum_nonneg (fun ω _ => hμ ω)

theorem prb_mul {W : Type*} [DecidableEq W] (X : Ω → W) (w : W) (c : ℝ) :
    prb μ X w * c = ∑ ω ∈ univ.filter (fun ω => X ω = w), μ ω * c :=
  Finset.sum_mul _ _ _

theorem prb_le_of_imp (hμ : ∀ ω, 0 ≤ μ ω) {W W' : Type*} [DecidableEq W] [DecidableEq W']
    (X : Ω → W) (X' : Ω → W') (w : W) (w' : W') (h : ∀ ω, X ω = w → X' ω = w') :
    prb μ X w ≤ prb μ X' w' :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact h ω hω) (fun ω _ _ => hμ ω)

/- Entropy as mean surprise: H(X) = −Σ_ω μ(ω) log P(X = X(ω)). -/

theorem ent_eq_surprisal {W : Type*} [Fintype W] [DecidableEq W] (X : Ω → W) :
    ent μ X = -∑ ω, μ ω * Real.log (prb μ X (X ω)) := by
  unfold ent
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_inj]
  rw [← Finset.sum_fiberwise univ X (fun ω => μ ω * Real.log (prb μ X (X ω)))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [prb_mul]
  refine Finset.sum_congr rfl (fun ω hω => ?_)
  rw [(mem_filter.mp hω).2]

theorem prb_congr {W W' : Type*} [DecidableEq W] [DecidableEq W'] {X : Ω → W} {X' : Ω → W'}
    (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') (ω : Ω) : prb μ X (X ω) = prb μ X' (X' ω) := by
  unfold prb
  congr 1
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  exact h ω' ω

/- Entropy depends only on the partition induced by the variable. -/

theorem ent_congr {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {X : Ω → W} {X' : Ω → W'} (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') :
    ent μ X = ent μ X' := by
  rw [ent_eq_surprisal, ent_eq_surprisal]
  congr 1
  exact Finset.sum_congr rfl (fun ω _ => by rw [prb_congr μ h ω])

/- The sum of the probabilities of all values equals the total mass. -/

theorem sum_prb {W : Type*} [Fintype W] [DecidableEq W] (X : Ω → W) :
    ∑ w, prb μ X w = ∑ ω, μ ω :=
  Finset.sum_fiberwise univ X μ

/- Marginal of a pair on the first coordinate. -/

theorem sum_prb_pair {W W' : Type*} [Fintype W] [DecidableEq W] [DecidableEq W'] (X : Ω → W)
    (Z : Ω → W') (c : W') : ∑ a, prb μ (fun ω => (X ω, Z ω)) (a, c) = prb μ Z c := by
  unfold prb
  rw [← Finset.sum_fiberwise (univ.filter (fun ω => Z ω = c)) X μ]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

/- A conditional mutual-information summand at t = (a, b, c). -/

def cmiTerm (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (t : A × B × C) : ℝ :=
  Real.log (prb μ (fun ω => (X ω, Y ω, Z ω)) t) + Real.log (prb μ Z t.2.2) -
    Real.log (prb μ (fun ω => (X ω, Z ω)) (t.1, t.2.2)) -
    Real.log (prb μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2))

/-  `I(X;Y|Z) = Σ_{a,b,c} p(a,b,c) log (p(a,b,c) p(c) / (p(a,c) p(b,c)))`. -/

theorem cmi_eq_sum (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cmi μ X Y Z = ∑ t, prb μ (fun ω => (X ω, Y ω, Z ω)) t * cmiTerm μ X Y Z t := by
  have h1 : cmi μ X Y Z = ∑ ω, μ ω * cmiTerm μ X Y Z (X ω, Y ω, Z ω) := by
    unfold cmi cmiTerm
    rw [ent_eq_surprisal, ent_eq_surprisal, ent_eq_surprisal, ent_eq_surprisal]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [h1, ← Finset.sum_fiberwise univ (fun ω => (X ω, Y ω, Z ω))
    (fun ω => μ ω * cmiTerm μ X Y Z (X ω, Y ω, Z ω))]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [prb_mul]
  refine Finset.sum_congr rfl (fun ω hω => ?_)
  rw [(mem_filter.mp hω).2]

/- Gibbs inequality for one summand. -/

theorem gibbs_term {p pz pxz pyz : ℝ} (hp : 0 ≤ p) (hpz : p ≤ pz) (hpxz : p ≤ pxz)
    (hpyz : p ≤ pyz) (hxz0 : 0 ≤ pxz) (hyz0 : 0 ≤ pyz) (hz0 : 0 ≤ pz) :
    p - pxz * pyz / pz ≤ p * (Real.log p + Real.log pz - Real.log pxz - Real.log pyz) := by
  rcases hp.lt_or_eq with hp' | hp'
  · have hz := lt_of_lt_of_le hp' hpz
    have hxz := lt_of_lt_of_le hp' hpxz
    have hyz := lt_of_lt_of_le hp' hpyz
    have hy : 0 < pxz * pyz / (p * pz) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hxz.ne' hyz.ne',
      Real.log_mul hp'.ne' hz.ne'] at hlog
    have hp0 := hp'.ne'
    have hz0' := hz.ne'
    have e : p * (pxz * pyz / (p * pz)) = pxz * pyz / pz := by
      field_simp
      ring
    have h1 : 1 - pxz * pyz / (p * pz) ≤
        Real.log p + Real.log pz - Real.log pxz - Real.log pyz := by linarith
    calc p - pxz * pyz / pz = p * (1 - pxz * pyz / (p * pz)) := by rw [mul_sub, mul_one, e]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hp
  · rw [← hp', zero_mul, zero_sub, neg_nonpos]
    exact div_nonneg (mul_nonneg hxz0 hyz0) hz0

/- Strict Gibbs inequality if p > 0 and the equality p·p_z = p_{xz}·p_{yz} fails. -/

theorem gibbs_term_strict {p pz pxz pyz : ℝ} (hp' : 0 < p) (hpz : p ≤ pz) (hpxz : p ≤ pxz)
    (hpyz : p ≤ pyz) (hne : p * pz ≠ pxz * pyz) :
    p - pxz * pyz / pz < p * (Real.log p + Real.log pz - Real.log pxz - Real.log pyz) := by
  have hz := lt_of_lt_of_le hp' hpz
  have hxz := lt_of_lt_of_le hp' hpxz
  have hyz := lt_of_lt_of_le hp' hpyz
  have hy : 0 < pxz * pyz / (p * pz) := by positivity
  have hy1 : pxz * pyz / (p * pz) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (by positivity)] at h
    exact hne h.symm
  have hlog := Real.log_lt_sub_one_of_pos hy hy1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hxz.ne' hyz.ne',
    Real.log_mul hp'.ne' hz.ne'] at hlog
  have hp0 := hp'.ne'
  have hz0' := hz.ne'
  have e : p * (pxz * pyz / (p * pz)) = pxz * pyz / pz := by
    field_simp
    ring
  have h1 : 1 - pxz * pyz / (p * pz) <
      Real.log p + Real.log pz - Real.log pxz - Real.log pyz := by linarith
  calc p - pxz * pyz / pz = p * (1 - pxz * pyz / (p * pz)) := by rw [mul_sub, mul_one, e]
    _ < _ := mul_lt_mul_of_pos_left h1 hp'

theorem gibbs_term_eq_zero {p pz pxz pyz : ℝ} (hp : 0 ≤ p) (hpz : p ≤ pz) (hpxz : p ≤ pxz)
    (hpyz : p ≤ pyz) (h : p * pz = pxz * pyz) :
    p * (Real.log p + Real.log pz - Real.log pxz - Real.log pyz) = 0 := by
  rcases hp.lt_or_eq with hp' | hp'
  · have hz := lt_of_lt_of_le hp' hpz
    have hxz := lt_of_lt_of_le hp' hpxz
    have hyz := lt_of_lt_of_le hp' hpyz
    have e : Real.log p + Real.log pz = Real.log pxz + Real.log pyz := by
      rw [← Real.log_mul hp'.ne' hz.ne', ← Real.log_mul hxz.ne' hyz.ne', h]
    rw [show Real.log p + Real.log pz - Real.log pxz - Real.log pyz = 0 by linarith, mul_zero]
  · rw [← hp', zero_mul]

/-  `Σ_{a,b,c} p(a,c) p(b,c) / p(c) = Σ_ω μ(ω)`. -/

theorem sum_indep_part (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    ∑ t : A × B × C, prb μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
        prb μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / prb μ Z t.2.2 = ∑ ω, μ ω := by
  have hc : ∀ c, ∑ a, ∑ b, prb μ (fun ω => (X ω, Z ω)) (a, c) *
      prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c = prb μ Z c := by
    intro c
    have e1 : ∑ a, ∑ b, prb μ (fun ω => (X ω, Z ω)) (a, c) *
        prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c =
        (∑ a, prb μ (fun ω => (X ω, Z ω)) (a, c)) *
          (∑ b, prb μ (fun ω => (Y ω, Z ω)) (b, c)) / prb μ Z c := by
      rw [Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_div]
    rw [e1, sum_prb_pair, sum_prb_pair, mul_self_div_self]
  calc ∑ t : A × B × C, prb μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
        prb μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / prb μ Z t.2.2
      = ∑ a, ∑ b, ∑ c, prb μ (fun ω => (X ω, Z ω)) (a, c) *
          prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ a, ∑ c, ∑ b, prb μ (fun ω => (X ω, Z ω)) (a, c) *
          prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, prb μ (fun ω => (X ω, Z ω)) (a, c) *
          prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c := Finset.sum_comm
    _ = ∑ c, prb μ Z c := Finset.sum_congr rfl (fun c _ => hc c)
    _ = ∑ ω, μ ω := sum_prb μ Z

omit [Fintype A] [Fintype B] [Fintype C] in
/- The summand in I(X;Y|Z) is bounded below by p − p_{xz} p_{yz} / p_z. -/
theorem cmi_term_bound (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (t : A × B × C) :
    prb μ (fun ω => (X ω, Y ω, Z ω)) t - prb μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
        prb μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / prb μ Z t.2.2 ≤
      prb μ (fun ω => (X ω, Y ω, Z ω)) t * cmiTerm μ X Y Z t :=
  gibbs_term (prb_nonneg μ hμ _ _)
    (prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by rw [← h]))
    (prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by rw [← h]))
    (prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by rw [← h]))
    (prb_nonneg μ hμ _ _) (prb_nonneg μ hμ _ _) (prb_nonneg μ hμ _ _)

/- K_S ≥ 0. -/

/- Paper: Proposition 210 "Properties of conditional relevance" (Section 2.15). -/
theorem cmi_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    0 ≤ cmi μ X Y Z := by
  rw [cmi_eq_sum]
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ univ) => cmi_term_bound μ hμ X Y Z t)
  rw [Finset.sum_sub_distrib, sum_prb, sum_indep_part, sub_self] at hsum
  exact hsum

/- K_S = 0 precisely when S and Y are conditionally independent given (N, C). -/

/- Paper: Proposition 210 "Properties of conditional relevance" (Section 2.15). -/
theorem cmi_eq_zero_iff (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cmi μ X Y Z = 0 ↔ CondIndep μ X Y Z := by
  constructor
  · intro h0
    rw [cmi_eq_sum] at h0
    have hsum : ∑ t : A × B × C, (prb μ (fun ω => (X ω, Y ω, Z ω)) t * cmiTerm μ X Y Z t -
        (prb μ (fun ω => (X ω, Y ω, Z ω)) t - prb μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
          prb μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / prb μ Z t.2.2)) = 0 := by
      rw [Finset.sum_sub_distrib, h0, Finset.sum_sub_distrib, sum_prb, sum_indep_part,
        sub_self, sub_zero]
    have hnn : ∀ t ∈ (univ : Finset (A × B × C)),
        0 ≤ prb μ (fun ω => (X ω, Y ω, Z ω)) t * cmiTerm μ X Y Z t -
          (prb μ (fun ω => (X ω, Y ω, Z ω)) t - prb μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
            prb μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / prb μ Z t.2.2) :=
      fun t _ => sub_nonneg.mpr (cmi_term_bound μ hμ X Y Z t)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    intro a b c
    have hzt := hz (a, b, c) (mem_univ _)
    have hpz : prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) ≤ prb μ Z c :=
      prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2)
    have hpxz : prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) ≤
        prb μ (fun ω => (X ω, Z ω)) (a, c) :=
      prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2.2⟩)
    have hpyz : prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) ≤
        prb μ (fun ω => (Y ω, Z ω)) (b, c) :=
      prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact h.2)
    by_cases hp : prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = 0
    · have hq : prb μ (fun ω => (X ω, Z ω)) (a, c) * prb μ (fun ω => (Y ω, Z ω)) (b, c) /
          prb μ Z c = 0 := by
        have hzt' : prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * cmiTerm μ X Y Z (a, b, c) -
            (prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) - prb μ (fun ω => (X ω, Z ω)) (a, c) *
              prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c) = 0 := hzt
        rw [hp] at hzt'
        linarith
      rw [hp, zero_mul]
      rcases div_eq_zero_iff.mp hq with h | h
      · exact h.symm
      · have hxz0 : prb μ (fun ω => (X ω, Z ω)) (a, c) = 0 := by
          refine le_antisymm ?_ (prb_nonneg μ hμ _ _)
          rw [← h]
          exact prb_le_of_imp μ hμ _ _ _ _ (fun ω h' => by
            simp only [Prod.mk.injEq] at h'
            exact h'.2)
        rw [hxz0, zero_mul]
    · by_contra hne
      have hp' : 0 < prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) :=
        lt_of_le_of_ne (prb_nonneg μ hμ _ _) (Ne.symm hp)
      have hlt := gibbs_term_strict hp' hpz hpxz hpyz hne
      have hzt' : prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * cmiTerm μ X Y Z (a, b, c) -
          (prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) - prb μ (fun ω => (X ω, Z ω)) (a, c) *
            prb μ (fun ω => (Y ω, Z ω)) (b, c) / prb μ Z c) = 0 := hzt
      have e : cmiTerm μ X Y Z (a, b, c) =
          Real.log (prb μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c)) + Real.log (prb μ Z c) -
            Real.log (prb μ (fun ω => (X ω, Z ω)) (a, c)) -
            Real.log (prb μ (fun ω => (Y ω, Z ω)) (b, c)) := rfl
      rw [e] at hzt'
      linarith
  · intro hci
    rw [cmi_eq_sum]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    exact gibbs_term_eq_zero (prb_nonneg μ hμ _ _)
      (prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by rw [← h]))
      (prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by rw [← h]))
      (prb_le_of_imp μ hμ _ _ _ _ (fun ω h => by rw [← h]))
      (hci t.1 t.2.1 t.2.2)

/- K_S = 0 if S is a function of (N, C). -/

/- Paper: Proposition 210 "Properties of conditional relevance" (Section 2.15). -/
theorem cmi_eq_zero_of_fun (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (g : C → A)
    (hX : ∀ ω, X ω = g (Z ω)) : cmi μ X Y Z = 0 := by
  unfold cmi
  have h1 : ent μ (fun ω => (X ω, Z ω)) = ent μ Z := ent_congr μ (fun ω ω' => by
    simp only [Prod.mk.injEq, hX]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h], h⟩)
  have h2 : ent μ (fun ω => (X ω, Y ω, Z ω)) = ent μ (fun ω => (Y ω, Z ω)) :=
    ent_congr μ (fun ω ω' => by
      simp only [Prod.mk.injEq, hX]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by rw [h.2], h⟩)
  rw [h1, h2]
  ring

/- Data processing for the observation Y' = φ(Y, Z): I(S; Y' | Z) ≤ I(S; Y | Z). -/

/- Paper: Proposition 210 "Properties of conditional relevance" (Section 2.15). -/
theorem cmi_data_processing (hμ : ∀ ω, 0 ≤ μ ω) {B' : Type*} [Fintype B'] [DecidableEq B']
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (φ : B → C → B') :
    cmi μ X (fun ω => φ (Y ω) (Z ω)) Z ≤ cmi μ X Y Z := by
  have hW := cmi_nonneg μ hμ X Y (fun ω => (φ (Y ω) (Z ω), Z ω))
  unfold cmi at hW ⊢
  have e1 : ent μ (fun ω => (Y ω, φ (Y ω) (Z ω), Z ω)) = ent μ (fun ω => (Y ω, Z ω)) :=
    ent_congr μ (fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, by rw [h1, h3], h3⟩)
  have e2 : ent μ (fun ω => (X ω, Y ω, φ (Y ω) (Z ω), Z ω)) =
      ent μ (fun ω => (X ω, Y ω, Z ω)) :=
    ent_congr μ (fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h0, h1, -, h3⟩
        exact ⟨h0, h1, h3⟩
      · rintro ⟨h0, h1, h3⟩
        exact ⟨h0, h1, by rw [h1, h3], h3⟩)
  linarith [hW, e1, e2]

section Chain

variable {Sg : Type*} [Fintype Sg] [DecidableEq Sg]

/- The first i patterns (S₀, …, S_{i−1}). -/

def pre (S : ℕ → Ω → Sg) (i : ℕ) (ω : Ω) : Fin i → Sg := fun j => S j ω

omit [Fintype Ω] [Fintype Sg] [DecidableEq Sg] in
theorem pre_succ_eq_iff (S : ℕ → Ω → Sg) (i : ℕ) (ω ω' : Ω) :
    pre S (i + 1) ω = pre S (i + 1) ω' ↔ pre S i ω = pre S i ω' ∧ S i ω = S i ω' := by
  simp only [pre, funext_iff]
  constructor
  · intro h
    exact ⟨fun j => h ⟨j.val, by omega⟩, h ⟨i, by omega⟩⟩
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j.val < i
    · exact h1 ⟨j.val, hj⟩
    · have hji : j.val = i := by omega
      rw [hji]
      exact h2

/- Chain rule K_{S_all} = Σ_i I(S_i; Y | N, C, S_1, …, S_{i−1}); pattern independence is not required. -/

/- Paper: Proposition 210 "Properties of conditional relevance" (Section 2.15). -/
theorem cmi_chain (S : ℕ → Ω → Sg) (Y : Ω → B) (Z : Ω → C) (m : ℕ) :
    cmi μ (pre S m) Y Z = ∑ i ∈ range m, cmi μ (S i) Y (fun ω => (Z ω, pre S i ω)) := by
  induction m with
  | zero =>
    have hs : ∀ ω ω', pre S 0 ω = pre S 0 ω' := fun ω ω' => funext (fun j => j.elim0)
    have h1 : ent μ (fun ω => (pre S 0 ω, Z ω)) = ent μ Z :=
      ent_congr μ (fun ω ω' => by simp [hs ω ω'])
    have h2 : ent μ (fun ω => (pre S 0 ω, Y ω, Z ω)) = ent μ (fun ω => (Y ω, Z ω)) :=
      ent_congr μ (fun ω ω' => by simp [hs ω ω'])
    unfold cmi
    rw [h1, h2, range_zero, sum_empty]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold cmi
    have e1 : ent μ (fun ω => (pre S (m + 1) ω, Z ω)) =
        ent μ (fun ω => (S m ω, Z ω, pre S m ω)) :=
      ent_congr μ (fun ω ω' => by
        simp only [Prod.mk.injEq, pre_succ_eq_iff]
        tauto)
    have e2 : ent μ (fun ω => (pre S m ω, Z ω)) = ent μ (fun ω => (Z ω, pre S m ω)) :=
      ent_congr μ (fun ω ω' => by
        simp only [Prod.mk.injEq]
        tauto)
    have e3 : ent μ (fun ω => (pre S (m + 1) ω, Y ω, Z ω)) =
        ent μ (fun ω => (S m ω, Y ω, Z ω, pre S m ω)) :=
      ent_congr μ (fun ω ω' => by
        simp only [Prod.mk.injEq, pre_succ_eq_iff]
        tauto)
    have e4 : ent μ (fun ω => (pre S m ω, Y ω, Z ω)) =
        ent μ (fun ω => (Y ω, Z ω, pre S m ω)) :=
      ent_congr μ (fun ω ω' => by
        simp only [Prod.mk.injEq]
        tauto)
    linarith [e1, e2, e3, e4]

end Chain

theorem prb_comp {W V' : Type*} [Fintype W] [DecidableEq W] [DecidableEq V'] (Wv : Ω → W)
    (F : W → V') (v : V') :
    prb μ (fun ω => F (Wv ω)) v = ∑ w ∈ univ.filter (fun w => F w = v), prb μ Wv w := by
  unfold prb
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => F (Wv ω) = v))
    (t := univ.filter (fun w => F w = v)) (g := Wv) (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact hω)]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  simp only [mem_filter, mem_univ, true_and] at hw
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨by rw [h]; exact hw, h⟩

omit [Fintype B] in
theorem prb_joint {W V' : Type*} [Fintype W] [DecidableEq W] [DecidableEq V'] (Wv : Ω → W)
    (Y : Ω → B) (F : W → V') (v : V') (b : B) :
    prb μ (fun ω => (Y ω, F (Wv ω))) (b, v) =
      ∑ w ∈ univ.filter (fun w => F w = v), prb μ (fun ω => (Wv ω, Y ω)) (w, b) := by
  unfold prb
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => (Y ω, F (Wv ω)) = (b, v)))
    (t := univ.filter (fun w => F w = v)) (g := Wv) (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω ⊢
      exact hω.2)]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  simp only [mem_filter, mem_univ, true_and] at hw
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    exact ⟨h3, h1⟩
  · rintro ⟨h3, h1⟩
    exact ⟨⟨h1, by rw [h3]; exact hw⟩, h3⟩

/- If the continuation law given prefix and context W depends only on (N, C) = ζ(W), then K_S = 0 for every pattern S = σ(W). -/

/- Paper: Proposition 210 "Properties of conditional relevance" (Section 2.15). -/
theorem demand_zero_of_kernel (hμ : ∀ ω, 0 ≤ μ ω) {W : Type*} [Fintype W] [DecidableEq W]
    (Wv : Ω → W) (σ : W → A) (ζ : W → C) (Y : Ω → B) (κ : C → B → ℝ)
    (hk : ∀ w b, prb μ (fun ω => (Wv ω, Y ω)) (w, b) = prb μ Wv w * κ (ζ w) b) :
    cmi μ (fun ω => σ (Wv ω)) Y (fun ω => ζ (Wv ω)) = 0 := by
  rw [cmi_eq_zero_iff μ hμ]
  intro a b c
  beta_reduce
  have hp : prb μ (fun ω => (σ (Wv ω), Y ω, ζ (Wv ω))) (a, b, c) =
      κ c b * ∑ w ∈ univ.filter (fun w => σ w = a ∧ ζ w = c), prb μ Wv w := by
    have h1 := prb_joint μ Wv Y (fun w => (σ w, ζ w)) (a, c) b
    have e : prb μ (fun ω => (σ (Wv ω), Y ω, ζ (Wv ω))) (a, b, c) =
        prb μ (fun ω => (Y ω, (σ (Wv ω), ζ (Wv ω)))) (b, (a, c)) := by
      unfold prb
      congr 1
      ext ω
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      tauto
    rw [e, h1, Finset.mul_sum]
    have hset : univ.filter (fun w => (σ w, ζ w) = (a, c)) =
        univ.filter (fun w => σ w = a ∧ ζ w = c) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    rw [hset]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [hk, hw.2]
    ring
  have hxz : prb μ (fun ω => (σ (Wv ω), ζ (Wv ω))) (a, c) =
      ∑ w ∈ univ.filter (fun w => σ w = a ∧ ζ w = c), prb μ Wv w := by
    rw [prb_comp μ Wv (fun w => (σ w, ζ w)) (a, c)]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  have hyz : prb μ (fun ω => (Y ω, ζ (Wv ω))) (b, c) = κ c b * prb μ (fun ω => ζ (Wv ω)) c := by
    rw [prb_joint μ Wv Y ζ c b, prb_comp μ Wv ζ c, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [hk, hw]
    ring
  rw [hp, hxz, hyz]
  ring

end Information

/- A finite separating family of text contexts. -/

section Separating

variable {Q Cls Ctx Txt Lw : Type*} [Fintype Q] [DecidableEq Cls] [DecidableEq Ctx]

/- Context c separates classes κ and κ' if they have manifestations with different continuation laws in c. -/

/- Paper: Definition 211 "Functionally complete language" (Section 2.15). -/
def Distinguishes (M : Cls → Set Txt) (law : Ctx → Txt → Lw) (c : Ctx) (κ κ' : Cls) : Prop :=
  ∃ x ∈ M κ, ∃ x' ∈ M κ', law c x ≠ law c x'

omit [DecidableEq Cls] [DecidableEq Ctx] in
theorem distinguishes_symm {M : Cls → Set Txt} {law : Ctx → Txt → Lw} {c : Ctx} {κ κ' : Cls}
    (h : Distinguishes M law c κ κ') : Distinguishes M law c κ' κ := by
  obtain ⟨x, hx, x', hx', hne⟩ := h
  exact ⟨x', hx', x, hx, Ne.symm hne⟩

/- A structure is demanded by the language when every two distinct classes of one type are separated by a text context of positive mass. -/

/- Paper: Definition 211 "Functionally complete language" (Section 2.15). -/
def Demanded (K : Q → Finset Cls) (M : Cls → Set Txt) (law : Ctx → Txt → Lw) (ν : Ctx → ℝ) :
    Prop :=
  ∀ q, ∀ κ ∈ K q, ∀ κ' ∈ K q, κ ≠ κ' → ∃ c, 0 < ν c ∧ Distinguishes M law c κ κ'

/- For a demanded structure, there is a family of at most Σ_q k_q(k_q − 1)/2 positive-mass text contexts whose continuation laws separate all classes. -/

/- Paper: Proposition 212 "Finite separating system of text contexts" (Section 2.15). -/
theorem separating_system (K : Q → Finset Cls) (M : Cls → Set Txt) (law : Ctx → Txt → Lw)
    (ν : Ctx → ℝ) (hdem : Demanded K M law ν) :
    ∃ F : Finset Ctx, F.card ≤ ∑ q, (K q).card * ((K q).card - 1) / 2 ∧ (∀ c ∈ F, 0 < ν c) ∧
      ∀ q, ∀ κ ∈ K q, ∀ κ' ∈ K q, κ ≠ κ' → ∃ c ∈ F, Distinguishes M law c κ κ' := by
  classical
  have hpair : ∀ q, ∀ P ∈ (K q).powersetCard 2, ∃ c, 0 < ν c ∧
      ∀ κ ∈ P, ∀ κ' ∈ P, κ ≠ κ' → Distinguishes M law c κ κ' := by
    intro q P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hx : x ∈ K q := hP.1 (by simp)
    have hy : y ∈ K q := hP.1 (by simp)
    obtain ⟨c, hc, hd⟩ := hdem q x hx y hy hxy
    refine ⟨c, hc, fun κ hκ κ' hκ' hne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hκ hκ'
    rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
    · exact absurd rfl hne
    · exact hd
    · exact distinguishes_symm hd
    · exact absurd rfl hne
  choose sel hsel using hpair
  refine ⟨univ.biUnion (fun q => ((K q).powersetCard 2).attach.image (fun P => sel q P.1 P.2)),
    ?_, ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun q _ => ?_))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach, Finset.card_powersetCard, Nat.choose_two_right]
  · intro c hc
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and] at hc
    obtain ⟨q, -, P, rfl⟩ := hc
    exact (hsel q P.1 P.2).1
  · intro q κ hκ κ' hκ' hne
    have hP : ({κ, κ'} : Finset Cls) ∈ (K q).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hκ
      · exact hκ'
    refine ⟨sel q _ hP, ?_, (hsel q _ hP).2 κ (by simp) κ' (by simp) hne⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨q, mem_univ q, ⟨_, hP⟩, rfl⟩

omit [Fintype Q] [DecidableEq Cls] [DecidableEq Ctx] in
/- Under functional completeness, result classes of the declared tuples belong to the classes of the output type, and the continuation laws in the separating family identify them. The undefined class ⊥, when declared, is one of these classes. -/


/- Paper: Proposition 212 "Finite separating system of text contexts" (Section 2.15). -/
theorem results_determined (K : Q → Finset Cls) (M : Cls → Set Txt) (law : Ctx → Txt → Lw)
    (F : Finset Ctx)
    (hF : ∀ q, ∀ κ ∈ K q, ∀ κ' ∈ K q, κ ≠ κ' → ∃ c ∈ F, Distinguishes M law c κ κ')
    {Tup : Type*} (res : Tup → Cls) (q : Q) (hres : ∀ t, res t ∈ K q) (t t' : Tup)
    (hsame : ∀ c ∈ F, ∀ x ∈ M (res t), ∀ x' ∈ M (res t'), law c x = law c x') :
    res t = res t' := by
  by_contra hne
  obtain ⟨c, hc, x, hx, x', hx', hlaw⟩ := hF q (res t) (hres t) (res t') (hres t') hne
  exact hlaw (hsame c hc x hx x' hx')

end Separating

end

end LTIntRelease.LTInt.P01R

