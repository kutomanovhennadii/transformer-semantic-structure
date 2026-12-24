/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Lemma 83. -/
import LTIntRelease.Support.LTabs.A07.Core

open Set
open scoped ENNReal
noncomputable section
namespace LTIntRelease.LTabs.A07

def rho {H : Type*} [MetricSpace H] (E : Set H) (h : H) : ℝ≥0∞ :=
  ⨅ k : {k : H // k ∉ E}, ENNReal.ofReal (dist h k.1)

theorem rho_ge_iff {H : Type*} [MetricSpace H] (E : Set H) (h : H) (r : ℝ) :
    ENNReal.ofReal r ≤ rho E h ↔ ∀ k, k ∉ E → r ≤ dist h k := by
  constructor
  · intro hr k hk
    apply (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
    exact hr.trans
      (iInf_le (fun k : {k : H // k ∉ E} => ENNReal.ofReal (dist h k.1)) ⟨k,hk⟩)
  · intro hr
    apply le_iInf
    intro k
    exact ENNReal.ofReal_le_ofReal (hr k.1 k.2)

theorem rho_ball_iff {H : Type*} [MetricSpace H] (E : Set H) (h : H) (r : ℝ) :
    Metric.ball h r ⊆ E ↔ ENNReal.ofReal r ≤ rho E h := by
  rw [rho_ge_iff]
  constructor
  · intro hb k hk
    by_contra hn
    apply hk
    apply hb
    simpa [Metric.mem_ball, dist_comm] using (lt_of_not_ge hn)
  · intro hr k hk
    by_contra hn
    have hle := hr k hn
    have hlt : dist h k < r := by simpa [Metric.mem_ball, dist_comm] using hk
    exact (not_lt_of_ge hle) hlt

theorem rho_univ {H : Type*} [MetricSpace H] (h : H) : rho Set.univ h = ∞ := by
  unfold rho
  simp

theorem rho_le_of_outside {H : Type*} [MetricSpace H] (E : Set H) (h k : H)
    (hk : k ∉ E) : rho E h ≤ ENNReal.ofReal (dist h k) :=
  iInf_le (fun k : {k : H // k ∉ E} => ENNReal.ofReal (dist h k.1)) ⟨k,hk⟩

theorem rho_mono {H : Type*} [MetricSpace H] (E F : Set H) (h : H)
    (hs : E ⊆ F) : rho E h ≤ rho F h := by
  apply le_iInf
  intro k
  exact rho_le_of_outside E h k.1 (fun hk => k.2 (hs hk))

theorem rho_finite {H : Type*} [MetricSpace H] (E : Set H) (h : H)
    (hn : ∃ k, k ∉ E) : rho E h ≠ ∞ := by
  obtain ⟨k,hk⟩ := hn
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rho_le_of_outside E h k hk)

theorem rho_pos_iff {H : Type*} [MetricSpace H] (E : Set H) (h : H) :
    0 < rho E h ↔ h ∈ interior E := by
  constructor
  · intro hp
    have hex : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ rho E h := by
      by_cases ht : rho E h = ∞
      · exact ⟨1,by norm_num,by simp [ht]⟩
      · exact ⟨(rho E h).toReal, ENNReal.toReal_pos (ne_of_gt hp) ht,
          ENNReal.ofReal_le_of_le_toReal le_rfl⟩
    obtain ⟨r,hr,hb⟩ := hex
    exact interior_maximal ((rho_ball_iff E h r).mpr hb) Metric.isOpen_ball
      (Metric.mem_ball_self hr)
  · intro hi
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior h hi
    have hle := (rho_ball_iff E h r).mp (hb.trans interior_subset)
    exact lt_of_lt_of_le (by simpa using (ENNReal.ofReal_pos.mpr hr)) hle

theorem rho_closed_at_witness {H : Type*} [MetricSpace H] (E : Set H) (h : H)
    (r : ℝ) (hr : 0 ≤ r) (he : rho E h = ENNReal.ofReal r) :
    (∃ k ∈ Metric.closedBall h r, k ∉ E) ↔ ∃ k, k ∉ E ∧ dist h k = r := by
  constructor
  · rintro ⟨k,hk,hne⟩
    have hl := (rho_ge_iff E h r).mp he.ge k hne
    have hu : dist h k ≤ r := by simpa [Metric.mem_closedBall, dist_comm] using hk
    exact ⟨k,hne,le_antisymm hu hl⟩
  · rintro ⟨k,hne,hk⟩
    exact ⟨k,by simp [Metric.mem_closedBall, dist_comm, hk],hne⟩

theorem rho_lipschitz_real {H : Type*} [MetricSpace H] (E : Set H)
    (hn : ∃ k, k ∉ E) (x y : H) :
    |(rho E x).toReal - (rho E y).toReal| ≤ dist x y := by
  have hfin (h : H) := rho_finite E h hn
  have step (h g : H) : (rho E h).toReal - dist h g ≤ (rho E g).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (hfin g)).mp
    apply (rho_ge_iff E g _).mpr
    intro k hk
    have hle := (rho_ge_iff E h (rho E h).toReal).mp
      (ENNReal.ofReal_le_of_le_toReal le_rfl) k hk
    linarith [dist_triangle h g k]
  have h1 := step x y
  have h2 := step y x
  rw [dist_comm y x] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem strict_rho_le_choice {H A : Type*} [MetricSpace H] (D : H → A)
    (s : H → A → ℝ) (hg : Greedy D s) (h : H) (a : A) :
    rho (strictRegion s a) h ≤ rho (choiceRegion D a) h :=
  rho_mono _ _ h (strict_choice D s hg a)

/- Paper: Lemma 83 "Change of margins" (Section 1.6). -/
theorem margin_delta {A : Type*} (z w : A → ℝ) (a b : A) :
    margin w a b = margin z a b + (w a - z a) - (w b - z b) := by
  unfold margin; ring

/- Paper: Lemma 83 "Change of margins" (Section 1.6). -/
theorem strict_after_pair_bound {A : Type*} (z w : A → ℝ) (a : A)
    (hb : ∀ b, b ≠ a → |margin w a b - margin z a b| < margin z a b) :
    ∀ b, b ≠ a → w b < w a := by
  intro b hne
  have h := abs_lt.mp (hb b hne)
  unfold margin at h; linarith

/- Paper: Lemma 83 "Change of margins" (Section 1.6). -/
theorem margin_after_uniform_bound {A : Type*} (z w : A → ℝ) (a : A) (e : ℝ)
    (hb : ∀ b, |w b - z b| ≤ e) :
    ∀ b, margin z a b - 2*e ≤ margin w a b := by
  intro b
  have ha := abs_le.mp (hb a)
  have hc := abs_le.mp (hb b)
  unfold margin; linarith

/- Paper: Lemma 83 "Change of margins" (Section 1.6). -/
theorem minMargin_after_uniform_bound {A : Type*} [Fintype A] [DecidableEq A]
    (z w : A → ℝ) (a : A) (hn : (competitors a).Nonempty) (e : ℝ)
    (hb : ∀ b, |w b - z b| ≤ e) :
    minMargin z a hn - 2*e ≤ minMargin w a hn := by
  apply le_minMargin
  intro b hne
  have h := minMargin_le z a b hn hne
  have h' := margin_after_uniform_bound z w a e hb b
  linarith

theorem strict_score_ball {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty)
    (hp : 0 < minMargin z a hn) :
    Metric.ball z (minMargin z a hn / 2) ⊆ strictRegion id a := by
  intro w hw
  have hr : 0 < minMargin z a hn / 2 := by linarith
  have hdist : dist w z < minMargin z a hn / 2 := hw
  have hb := (dist_pi_lt_iff hr).mp hdist
  intro b hne
  have ha := abs_lt.mp (by simpa [Real.dist_eq] using hb a :
    |w a - z a| < minMargin z a hn / 2)
  have hc := abs_lt.mp (by simpa [Real.dist_eq] using hb b :
    |w b - z b| < minMargin z a hn / 2)
  have hm := minMargin_le z a b hn hne
  unfold margin at hm
  change w b < w a
  linarith

theorem strict_score_exact {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℝ) (a : A) (hn : (competitors a).Nonempty)
    (hp : 0 < minMargin z a hn) :
    rho (strictRegion id a) z = ENNReal.ofReal (minMargin z a hn / 2) := by
  apply le_antisymm
  · obtain ⟨b,hb,he⟩ := minMargin_attained z a hn
    let r := minMargin z a hn / 2
    let w : A → ℝ := fun c => if c = a then z c - r else if c = b then z c + r else z c
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hwa : w a = z a - r := by simp [w]
    have hwb : w b = z b + r := by simp [w, hb]
    have ht : w a = w b := by unfold margin at he; dsimp [r] at *; linarith
    have hout : w ∉ strictRegion id a := by
      intro hh
      have hlt := hh b hb
      change w b < w a at hlt
      linarith
    have hd : dist z w ≤ r := by
      apply (dist_pi_le_iff hr).mpr
      intro c
      rw [Real.dist_eq]
      by_cases ha : c = a
      · subst c; rw [hwa]; rw [show z a - (z a - r) = r by ring, abs_of_nonneg hr]
      · by_cases hc : c = b
        · subst c; rw [hwb]; rw [show z b - (z b + r) = -r by ring, abs_neg, abs_of_nonneg hr]
        · simp [w, ha, hc, hr]
    exact (rho_le_of_outside _ _ _ hout).trans (ENNReal.ofReal_le_ofReal hd)
  · exact (rho_ball_iff _ _ _).mp (strict_score_ball z a hn hp)

theorem pair_radius_safe {H A : Type*} [MetricSpace H]
    (s : H → A → ℝ) (a : A) (h : H) (L : A → ℝ) (r : ℝ)
    (hs : h ∈ strictRegion s a)
    (hL : ∀ b, 0 ≤ L b)
    (hb : ∀ k b, b ≠ a → |margin (s k) a b - margin (s h) a b| ≤ L b * dist h k)
    (hr : ∀ b, b ≠ a → L b * r ≤ margin (s h) a b) :
    Metric.ball h r ⊆ strictRegion s a := by
  intro k hk b hne
  have hd : dist h k < r := by simpa [Metric.mem_ball, dist_comm] using hk
  have hbound := abs_le.mp (hb k b hne)
  have hpos := hs b hne
  change s k b < s k a
  by_cases hz : L b = 0
  · rw [hz,zero_mul] at hbound; unfold margin at hbound; linarith
  · have hlt := mul_lt_mul_of_pos_left hd (lt_of_le_of_ne (hL b) (Ne.symm hz))
    have hh := hr b hne
    unfold margin at hbound hh
    linarith

theorem pair_radius_bound {H A : Type*} [MetricSpace H] (s : H → A → ℝ)
    (a : A) (h : H) (L : A → ℝ) (r : ℝ) (hs : h ∈ strictRegion s a)
    (hL : ∀ b, 0 ≤ L b)
    (hb : ∀ k b, b ≠ a → |margin (s k) a b - margin (s h) a b| ≤ L b * dist h k)
    (hr : ∀ b, b ≠ a → L b * r ≤ margin (s h) a b) :
    ENNReal.ofReal r ≤ rho (strictRegion s a) h :=
  (rho_ball_iff _ _ _).mp (pair_radius_safe s a h L r hs hL hb hr)

theorem score_common_shift {A : Type*} (z : A → ℝ) (c : ℝ) (a b : A) :
    margin (fun k => z k + c) a b = margin z a b := by
  unfold margin; ring

end LTIntRelease.LTabs.A07
