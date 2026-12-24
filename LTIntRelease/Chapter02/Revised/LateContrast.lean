/- Language and semantic patterns.
In the paper: Section 2.12; Appendix G.3.
Related paper statements: Lemma 193, Proposition 828. -/
import Mathlib

/- Late contrast. A law on strings of length H over finite alphabet α is given by weights Q : List α → ℝ; other lengths are irrelevant. Sums over strings of length n are recursive in the first symbol. The proof inducts on H using the total-variation chain inequality, an analytic counterpart of maximal coupling. The nonnegative bounds d j majorize the one-step distances D_j(u) on histories of positive probability under both laws. -/

namespace LTIntRelease.LTInt.P01R

noncomputable section

open Finset

section LateContrast

variable {α : Type*} [Fintype α]

/- Sum over strings of fixed length. -/

/- Sum over strings of length n. -/

def wsum : ℕ → (List α → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => ∑ a, wsum n (fun w => F (a :: w))

theorem wsum_add (n : ℕ) (F G : List α → ℝ) :
    wsum n (fun w => F w + G w) = wsum n F + wsum n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => ih _ _)

theorem wsum_mul (n : ℕ) (c : ℝ) (F : List α → ℝ) :
    wsum n (fun w => c * F w) = c * wsum n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => ih _)

theorem wsum_div (n : ℕ) (c : ℝ) (F : List α → ℝ) :
    wsum n (fun w => F w / c) = wsum n F / c := by
  simp only [div_eq_inv_mul]
  exact wsum_mul n c⁻¹ F

theorem wsum_mono (n : ℕ) {F G : List α → ℝ} (h : ∀ w, F w ≤ G w) : wsum n F ≤ wsum n G := by
  induction n generalizing F G with
  | zero => exact h []
  | succ n ih => exact Finset.sum_le_sum (fun a _ => ih (fun w => h (a :: w)))

theorem wsum_zero (n : ℕ) : wsum n (fun _ : List α => (0 : ℝ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wsum, ih, Finset.sum_const_zero]

theorem wsum_nonneg (n : ℕ) {F : List α → ℝ} (h : ∀ w, 0 ≤ F w) : 0 ≤ wsum n F := by
  have := wsum_mono n (F := fun _ => (0 : ℝ)) (G := F) h
  rwa [wsum_zero] at this

/- The total-variation chain inequality. -/

/- One chain-rule step: total variation decomposes into mass variation and variation of normalized measures weighted by the smaller mass. -/

theorem chain_step (n : ℕ) {F F' : List α → ℝ} (hF : ∀ w, 0 ≤ F w) (hF' : ∀ w, 0 ≤ F' w) :
    wsum n (fun w => |F w - F' w|) ≤
      |wsum n F - wsum n F'| + min (wsum n F) (wsum n F') *
        wsum n (fun w => |F w / wsum n F - F' w / wsum n F'|) := by
  obtain ⟨s, hs⟩ : ∃ s, wsum n F = s := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', wsum n F' = s' := ⟨_, rfl⟩
  rw [hs, hs']
  have hs0 : 0 ≤ s := hs ▸ wsum_nonneg n hF
  have hs0' : 0 ≤ s' := hs' ▸ wsum_nonneg n hF'
  have hsum : wsum n (fun w => |F w - F' w|) ≤ s + s' := by
    have := wsum_mono n (F := fun w => |F w - F' w|) (G := fun w => F w + F' w)
      (fun w => by
        show |F w - F' w| ≤ F w + F' w
        rw [abs_le]
        constructor <;> linarith [hF w, hF' w])
    rwa [wsum_add, hs, hs'] at this
  rcases hs0.lt_or_eq with hpos | hzero
  · rcases hs0'.lt_or_eq with hpos' | hzero'
    · have hne := hpos.ne'
      have hne' := hpos'.ne'
      rcases le_total s' s with hle | hle
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hpt : ∀ w, |F w - F' w| ≤ (s - s') * (F w / s) + s' * |F w / s - F' w / s'| := by
          intro w
          have e : F w - F' w = (s - s') * (F w / s) + s' * (F w / s - F' w / s') := by
            field_simp
            ring
          rw [e]
          calc |(s - s') * (F w / s) + s' * (F w / s - F' w / s')|
              ≤ |(s - s') * (F w / s)| + |s' * (F w / s - F' w / s')| := abs_add_le _ _
            _ = (s - s') * (F w / s) + s' * |F w / s - F' w / s'| := by
                rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) (div_nonneg (hF w) hpos.le)),
                  abs_mul, abs_of_nonneg hpos'.le]
        have := wsum_mono n hpt
        rw [wsum_add, wsum_mul, wsum_mul, wsum_div, hs, div_self hne, mul_one] at this
        exact this
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have hpt : ∀ w, |F w - F' w| ≤ (s' - s) * (F' w / s') + s * |F w / s - F' w / s'| := by
          intro w
          have e : F w - F' w = -((s' - s) * (F' w / s')) + s * (F w / s - F' w / s') := by
            field_simp
            ring
          rw [e]
          calc |-((s' - s) * (F' w / s')) + s * (F w / s - F' w / s')|
              ≤ |-((s' - s) * (F' w / s'))| + |s * (F w / s - F' w / s')| := abs_add_le _ _
            _ = (s' - s) * (F' w / s') + s * |F w / s - F' w / s'| := by
                rw [abs_neg,
                  abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) (div_nonneg (hF' w) hpos'.le)),
                  abs_mul, abs_of_nonneg hpos.le]
        have := wsum_mono n hpt
        rw [wsum_add, wsum_mul, wsum_mul, wsum_div, hs', div_self hne', mul_one] at this
        exact this
    · rw [← hzero', min_eq_right hs0, zero_mul, add_zero, sub_zero, abs_of_nonneg hs0]
      linarith
  · rw [← hzero, min_eq_left hs0', zero_mul, add_zero, zero_sub, abs_neg, abs_of_nonneg hs0']
    linarith

/- Prefixes, one-step laws and total variation. -/

/- Mass of prefix u under a law on strings of length H. -/

def pmass (H : ℕ) (Q : List α → ℝ) (u : List α) : ℝ :=
  wsum (H - u.length) (fun w => Q (u ++ w))

/- One-step conditional law q(· | u). -/

def cond1 (H : ℕ) (Q : List α → ℝ) (u : List α) (a : α) : ℝ :=
  pmass H Q (u ++ [a]) / pmass H Q u

/- Total variation of laws on the alphabet. -/

def tvA (p p' : α → ℝ) : ℝ := (1 / 2) * ∑ a, |p a - p' a|

/- Total variation of laws on strings of length H. -/

def tvW (H : ℕ) (Q Q' : List α → ℝ) : ℝ := (1 / 2) * wsum H (fun w => |Q w - Q' w|)

/- D_j(u) is the distance between one-step laws after history u, where j = |u| + 1. -/

def Dstep (H : ℕ) (Q Q' : List α → ℝ) (u : List α) : ℝ := tvA (cond1 H Q u) (cond1 H Q' u)

theorem tvA_nonneg (p p' : α → ℝ) : 0 ≤ tvA p p' :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem pmass_nil (H : ℕ) (Q : List α → ℝ) : pmass H Q [] = wsum H Q := by
  simp [pmass]

theorem pmass_cons (H : ℕ) (Q : List α → ℝ) (a : α) (u : List α) :
    pmass (H + 1) Q (a :: u) = pmass H (fun w => Q (a :: w)) u := by
  simp only [pmass, List.length_cons, List.cons_append, Nat.add_sub_add_right]

theorem pmass_div (H : ℕ) (Q : List α → ℝ) (c : ℝ) (u : List α) :
    pmass H (fun w => Q w / c) u = pmass H Q u / c := by
  unfold pmass
  exact wsum_div _ c _

theorem cond1_cons (H : ℕ) (Q : List α → ℝ) (a : α) {c : ℝ} (hc : c ≠ 0) (u : List α) :
    cond1 H (fun w => Q (a :: w) / c) u = cond1 (H + 1) Q (a :: u) := by
  funext b
  unfold cond1
  rw [List.cons_append, pmass_div, pmass_div, ← pmass_cons H Q a (u ++ [b]),
    ← pmass_cons H Q a u, div_div_div_cancel_right₀ hc]

theorem Dstep_cons (H : ℕ) (Q Q' : List α → ℝ) (a : α) {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (u : List α) :
    Dstep H (fun w => Q (a :: w) / c) (fun w => Q' (a :: w) / c') u =
      Dstep (H + 1) Q Q' (a :: u) := by
  unfold Dstep
  rw [cond1_cons H Q a hc u, cond1_cons H Q' a hc' u]

theorem cond1_nil (H : ℕ) (Q : List α → ℝ) (h1 : wsum (H + 1) Q = 1) (a : α) :
    cond1 (H + 1) Q [] a = wsum H (fun w => Q (a :: w)) := by
  unfold cond1
  rw [List.nil_append, pmass_nil, h1, div_one]
  simp [pmass]

/- Sum the chain-rule step over the first symbol. -/

theorem sum_bound (m m' X : α → ℝ) (S : ℝ) (hS : 0 ≤ S) (hm1 : ∑ a, m a = 1)
    (hX : ∀ a, X a ≤ |m a - m' a| + 2 * min (m a) (m' a) * S) :
    (1 / 2) * ∑ a, X a ≤ (1 / 2) * ∑ a, |m a - m' a| + S := by
  have h1 : ∑ a, X a ≤ ∑ a, |m a - m' a| + 2 * S * ∑ a, min (m a) (m' a) := by
    calc ∑ a, X a ≤ ∑ a, (|m a - m' a| + 2 * min (m a) (m' a) * S) :=
          Finset.sum_le_sum (fun a _ => hX a)
      _ = ∑ a, |m a - m' a| + 2 * S * ∑ a, min (m a) (m' a) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun a _ => by ring)
  have h2 : ∑ a, min (m a) (m' a) ≤ 1 := by
    rw [← hm1]
    exact Finset.sum_le_sum (fun a _ => min_le_left _ _)
  nlinarith [h1, h2, hS]

/- The late-contrast estimate. -/

/- TV(Q, Q') ≤ Σ_{j=1}^H max_u D_j(u), where the maxima are over histories of positive probability under both laws; d j are any nonnegative upper bounds for D_{j+1}(u) on histories of length j. -/

/- Paper: Lemma 193 "Late contrast" (Section 2.12). -/
theorem late_contrast : ∀ (H : ℕ) (Q Q' : List α → ℝ), (∀ w, 0 ≤ Q w) → (∀ w, 0 ≤ Q' w) →
    wsum H Q = 1 → wsum H Q' = 1 → ∀ d : ℕ → ℝ, (∀ j, 0 ≤ d j) →
    (∀ u : List α, u.length < H → 0 < pmass H Q u → 0 < pmass H Q' u →
      Dstep H Q Q' u ≤ d u.length) →
    tvW H Q Q' ≤ ∑ j ∈ range H, d j := by
  intro H
  induction H with
  | zero =>
    intro Q Q' _ _ h1 h1' d _ _
    have e1 : Q [] = 1 := h1
    have e2 : Q' [] = 1 := h1'
    simp [tvW, wsum, e1, e2]
  | succ H ih =>
    intro Q Q' hQ hQ' h1 h1' d hd0 hd
    have hS0 : 0 ≤ ∑ j ∈ range H, d (j + 1) := Finset.sum_nonneg (fun j _ => hd0 _)
    have hstep : ∀ a, wsum H (fun w => |Q (a :: w) - Q' (a :: w)|) ≤
        |wsum H (fun w => Q (a :: w)) - wsum H (fun w => Q' (a :: w))| +
          2 * min (wsum H (fun w => Q (a :: w))) (wsum H (fun w => Q' (a :: w))) *
            ∑ j ∈ range H, d (j + 1) := by
      intro a
      have hc := chain_step H (F := fun w => Q (a :: w)) (F' := fun w => Q' (a :: w))
        (fun w => hQ _) (fun w => hQ' _)
      beta_reduce at hc
      refine hc.trans (add_le_add_left ?_ _)
      obtain ⟨m, hm⟩ : ∃ m, wsum H (fun w => Q (a :: w)) = m := ⟨_, rfl⟩
      obtain ⟨m', hm'⟩ : ∃ m', wsum H (fun w => Q' (a :: w)) = m' := ⟨_, rfl⟩
      rw [hm, hm']
      have hm0 : 0 ≤ m := hm ▸ wsum_nonneg H (fun w => hQ _)
      have hm0' : 0 ≤ m' := hm' ▸ wsum_nonneg H (fun w => hQ' _)
      rcases (le_min hm0 hm0').lt_or_eq with hmin | hmin
      · have hpos : 0 < m := lt_of_lt_of_le hmin (min_le_left _ _)
        have hpos' : 0 < m' := lt_of_lt_of_le hmin (min_le_right _ _)
        have hIH := ih (fun w => Q (a :: w) / m) (fun w => Q' (a :: w) / m')
          (fun w => div_nonneg (hQ _) hpos.le) (fun w => div_nonneg (hQ' _) hpos'.le)
          (by rw [wsum_div, hm, div_self hpos.ne'])
          (by rw [wsum_div, hm', div_self hpos'.ne'])
          (fun j => d (j + 1)) (fun j => hd0 _)
          (fun u hu hp hp' => by
            rw [Dstep_cons H Q Q' a hpos.ne' hpos'.ne' u]
            rw [pmass_div, ← pmass_cons] at hp hp'
            exact hd (a :: u) (by simp only [List.length_cons]; omega)
              ((div_pos_iff_of_pos_right hpos).mp hp) ((div_pos_iff_of_pos_right hpos').mp hp'))
        unfold tvW at hIH
        beta_reduce at hIH
        have h2 : wsum H (fun w => |Q (a :: w) / m - Q' (a :: w) / m'|) ≤
            2 * ∑ j ∈ range H, d (j + 1) := by
          linarith
        calc min m m' * wsum H (fun w => |Q (a :: w) / m - Q' (a :: w) / m'|)
            ≤ min m m' * (2 * ∑ j ∈ range H, d (j + 1)) :=
              mul_le_mul_of_nonneg_left h2 hmin.le
          _ = 2 * min m m' * ∑ j ∈ range H, d (j + 1) := by ring
      · rw [← hmin]
        simp
    have hb := sum_bound (fun a => wsum H (fun w => Q (a :: w)))
      (fun a => wsum H (fun w => Q' (a :: w)))
      (fun a => wsum H (fun w => |Q (a :: w) - Q' (a :: w)|)) _ hS0 h1 hstep
    beta_reduce at hb
    have hDnil : Dstep (H + 1) Q Q' [] =
        (1 / 2) * ∑ a, |wsum H (fun w => Q (a :: w)) - wsum H (fun w => Q' (a :: w))| := by
      unfold Dstep tvA
      simp only [cond1_nil H Q h1, cond1_nil H Q' h1']
    have hD0 : Dstep (H + 1) Q Q' [] ≤ d 0 := by
      have hp : 0 < pmass (H + 1) Q [] := by rw [pmass_nil, h1]; norm_num
      have hp' : 0 < pmass (H + 1) Q' [] := by rw [pmass_nil, h1']; norm_num
      exact hd [] (by simp) hp hp'
    rw [Finset.sum_range_succ']
    show (1 / 2) * ∑ a, wsum H (fun w => |Q (a :: w) - Q' (a :: w)|) ≤ _
    linarith [hb, hDnil, hD0]

/- If TV(Q,Q') ≥ d, there is a step j ≤ H and a length-(j − 1) history u of positive probability under both laws with D_j(u) ≥ d/H. For d ≤ 0 the empty history suffices. -/

/- Paper: Lemma 193 "Late contrast" (Section 2.12);
   Proposition 828 "At which step the responses diverge" (Appendix G.3). -/
theorem late_contrast_exists (H : ℕ) (hH : 1 ≤ H) (Q Q' : List α → ℝ) (hQ : ∀ w, 0 ≤ Q w)
    (hQ' : ∀ w, 0 ≤ Q' w) (h1 : wsum H Q = 1) (h1' : wsum H Q' = 1) {dd : ℝ}
    (hTV : dd ≤ tvW H Q Q') :
    ∃ u : List α, u.length < H ∧ 0 < pmass H Q u ∧ 0 < pmass H Q' u ∧
      dd / H ≤ Dstep H Q Q' u := by
  by_contra hcon
  push_neg at hcon
  set U : Set (List α) := {u | u.length < H ∧ 0 < pmass H Q u ∧ 0 < pmass H Q' u} with hU
  have hUfin : U.Finite := (List.finite_length_lt α H).subset (fun u hu => hu.1)
  have hnil : 0 < pmass H Q [] := by rw [pmass_nil, h1]; norm_num
  have hnil' : 0 < pmass H Q' [] := by rw [pmass_nil, h1']; norm_num
  have hUne : U.Nonempty := ⟨[], by simp only [List.length_nil]; omega, hnil, hnil'⟩
  obtain ⟨u0, hu0, hmax⟩ := Set.exists_max_image U (Dstep H Q Q') hUfin hUne
  have hc0 : 0 ≤ Dstep H Q Q' u0 := tvA_nonneg _ _
  have hclt : Dstep H Q Q' u0 < dd / H := hcon u0 hu0.1 hu0.2.1 hu0.2.2
  have hbound := late_contrast H Q Q' hQ hQ' h1 h1' (fun _ => Dstep H Q Q' u0) (fun _ => hc0)
    (fun u hu hp hp' => hmax u ⟨hu, hp, hp'⟩)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHne := hHpos.ne'
  have : (H : ℝ) * Dstep H Q Q' u0 < dd := by
    calc (H : ℝ) * Dstep H Q Q' u0 < H * (dd / H) := mul_lt_mul_of_pos_left hclt hHpos
      _ = dd := by field_simp
  linarith

/- If first-symbol laws agree and H > 1, there is a history of length at least one with D_j(u) ≥ d/(H − 1). -/

/- Paper: Lemma 193 "Late contrast" (Section 2.12);
   Proposition 828 "At which step the responses diverge" (Appendix G.3). -/
theorem late_contrast_exists_late (H : ℕ) (hH : 2 ≤ H) (Q Q' : List α → ℝ) (hQ : ∀ w, 0 ≤ Q w)
    (hQ' : ∀ w, 0 ≤ Q' w) (h1 : wsum H Q = 1) (h1' : wsum H Q' = 1)
    (hfirst : cond1 H Q [] = cond1 H Q' []) {dd : ℝ} (hdd : 0 < dd) (hTV : dd ≤ tvW H Q Q') :
    ∃ u : List α, 1 ≤ u.length ∧ u.length < H ∧ 0 < pmass H Q u ∧ 0 < pmass H Q' u ∧
      dd / (H - 1) ≤ Dstep H Q Q' u := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨K, rfl⟩ : ∃ K, H = K + 1 := ⟨H - 1, by omega⟩
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKne := hK.ne'
  have hdiv : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
  rw [hdiv] at hcon
  set U : Set (List α) :=
    {u | 1 ≤ u.length ∧ u.length < K + 1 ∧ 0 < pmass (K + 1) Q u ∧ 0 < pmass (K + 1) Q' u}
    with hU
  have hUfin : U.Finite := (List.finite_length_lt α (K + 1)).subset (fun u hu => hu.2.1)
  obtain ⟨c, hc0, hclt, hcU⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < dd / K ∧ ∀ u ∈ U, Dstep (K + 1) Q Q' u ≤ c := by
    rcases U.eq_empty_or_nonempty with hE | hne
    · refine ⟨0, le_rfl, div_pos hdd hK, fun u hu => ?_⟩
      rw [hE] at hu
      exact absurd hu (Set.not_mem_empty u)
    · obtain ⟨u0, hu0, hmax⟩ := Set.exists_max_image U (Dstep (K + 1) Q Q') hUfin hne
      exact ⟨Dstep (K + 1) Q Q' u0, tvA_nonneg _ _,
        hcon u0 hu0.1 hu0.2.1 hu0.2.2.1 hu0.2.2.2, hmax⟩
  have hbound := late_contrast (K + 1) Q Q' hQ hQ' h1 h1' (fun j => if j = 0 then 0 else c)
    (fun j => by
      show 0 ≤ if j = 0 then (0 : ℝ) else c
      split_ifs
      · exact le_rfl
      · exact hc0)
    (fun u hu hp hp' => by
      show Dstep (K + 1) Q Q' u ≤ if u.length = 0 then 0 else c
      split_ifs with hj
      · have hu0 : u = [] := List.length_eq_zero_iff.mp hj
        subst hu0
        simp [Dstep, tvA, hfirst]
      · exact hcU u ⟨Nat.one_le_iff_ne_zero.mpr hj, hu, hp, hp'⟩)
  rw [Finset.sum_range_succ'] at hbound
  simp only [Nat.add_one_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, add_zero] at hbound
  have : (K : ℝ) * c < dd := by
    calc (K : ℝ) * c < K * (dd / K) := mul_lt_mul_of_pos_left hclt hK
      _ = dd := by field_simp
  linarith

end LateContrast

end

end LTIntRelease.LTInt.P01R

