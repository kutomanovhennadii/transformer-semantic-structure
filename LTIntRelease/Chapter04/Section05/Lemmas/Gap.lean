/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 394, items 1 to 3: the
probabilistic gap). They are not statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Definitions

namespace LTIntRelease.LTInt.Ch4
open Finset
noncomputable section

section KL

variable {Out : Type*} [Fintype Out]

theorem mul_log_div_ge {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (h0 : r = 0 → p = 0) :
    p - r ≤ p * Real.log (p / r) := by
  rcases hp.eq_or_lt with h | hp'
  · rw [← h]
    simpa using hr
  · have hr' : 0 < r := lt_of_le_of_ne hr fun h => hp'.ne' (h0 h.symm)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hp' hr')
    rw [inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hp'.le
    calc p - r = p * (1 - r / p) := by field_simp
      _ ≤ p * Real.log (p / r) := h2

theorem mul_log_div_gt {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (h0 : r = 0 → p = 0) (hne : p ≠ r) :
    p - r < p * Real.log (p / r) := by
  rcases hp.eq_or_lt with h | hp'
  · rw [← h]
    have : r ≠ 0 := fun h' => hne (by rw [← h, h'])
    have : 0 < r := lt_of_le_of_ne hr (Ne.symm this)
    simpa using this
  · have hr' : 0 < r := lt_of_le_of_ne hr fun h => hp'.ne' (h0 h.symm)
    have hx : r / p ≠ 1 := by
      intro h
      apply hne
      field_simp at h
      linarith
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hr' hp') hx
    have h3 : Real.log (p / r) = - Real.log (r / p) := by
      rw [← Real.log_inv, inv_div]
    have h2 := mul_lt_mul_of_pos_left h1 hp'
    rw [h3]
    calc p - r = - (p * (r / p - 1)) := by field_simp
      _ < - (p * Real.log (r / p)) := by linarith
      _ = p * -Real.log (r / p) := by ring

theorem kl_sum_nonneg {p q : Out → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ y, q y = 0 → p y = 0) :
    0 ≤ ∑ y, p y * Real.log (p y / q y) := by
  have := Finset.sum_le_sum (fun y (_ : y ∈ univ) => mul_log_div_ge (hp.1 y) (hq.1 y) (h y))
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at this
  exact this

theorem kl_sum_pos {p q : Out → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ y, q y = 0 → p y = 0)
    (hne : ∃ y, p y ≠ q y) : 0 < ∑ y, p y * Real.log (p y / q y) := by
  obtain ⟨y0, hy0⟩ := hne
  have := Finset.sum_lt_sum (fun y (_ : y ∈ univ) => mul_log_div_ge (hp.1 y) (hq.1 y) (h y))
    ⟨y0, mem_univ _, mul_log_div_gt (hp.1 y0) (hq.1 y0) (h y0) hy0⟩
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at this
  exact this

theorem klDiv_of_abs {p q : Out → ℝ} (h : ∀ y, q y = 0 → p y = 0) :
    klDiv p q = ENNReal.ofReal (∑ y, p y * Real.log (p y / q y)) := by
  unfold klDiv
  rw [if_pos h]

theorem klDiv_of_not_abs {p q : Out → ℝ} (h : ¬ ∀ y, q y = 0 → p y = 0) : klDiv p q = ⊤ := by
  unfold klDiv
  rw [if_neg h]

theorem mixLaw_isLaw {p p' : Out → ℝ} (hp : IsLaw p) (hp' : IsLaw p') : IsLaw (mixLaw p p') := by
  refine ⟨fun y => ?_, ?_⟩
  · unfold mixLaw
    linarith [hp.1 y, hp'.1 y]
  · unfold mixLaw
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hp'.2]
    norm_num

theorem mixLaw_abs_left {p p' : Out → ℝ} (hp : IsLaw p) (hp' : IsLaw p') :
    ∀ y, mixLaw p p' y = 0 → p y = 0 := by
  intro y h
  unfold mixLaw at h
  linarith [hp.1 y, hp'.1 y]

theorem mixLaw_abs_right {p p' : Out → ℝ} (hp : IsLaw p) (hp' : IsLaw p') :
    ∀ y, mixLaw p p' y = 0 → p' y = 0 := by
  intro y h
  unfold mixLaw at h
  linarith [hp.1 y, hp'.1 y]

theorem log_split {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) :
    Real.log (a / q) = Real.log (a / r) + Real.log (r / q) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

theorem mul_log_split {a r q : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hq0 : 0 ≤ q)
    (hq : q = 0 → a = 0) :
    a * Real.log (a / q) = a * Real.log (a / r) + a * Real.log (r / q) := by
  rcases ha.eq_or_lt with h | ha'
  · rw [← h]
    simp
  · have hq' : 0 < q := lt_of_le_of_ne hq0 fun h => ha'.ne' (hq h.symm)
    rw [← mul_add, log_split ha' hr hq']

theorem klDiv_mix_add_le {p p' q : Out → ℝ} (hp : IsLaw p) (hp' : IsLaw p') (hq : IsLaw q) :
    klDiv p (mixLaw p p') + klDiv p' (mixLaw p p') ≤ klDiv p q + klDiv p' q := by
  by_cases h : ∀ y, q y = 0 → p y = 0 ∧ p' y = 0
  · have h1 : ∀ y, q y = 0 → p y = 0 := fun y hy => (h y hy).1
    have h2 : ∀ y, q y = 0 → p' y = 0 := fun y hy => (h y hy).2
    have hr := mixLaw_isLaw hp hp'
    have hr1 := mixLaw_abs_left hp hp'
    have hr2 := mixLaw_abs_right hp hp'
    rw [klDiv_of_abs h1, klDiv_of_abs h2, klDiv_of_abs hr1, klDiv_of_abs hr2]
    have hC := kl_sum_nonneg hp hr hr1
    have hD := kl_sum_nonneg hp' hr hr2
    have hA := kl_sum_nonneg hp hq h1
    have hB := kl_sum_nonneg hp' hq h2
    rw [← ENNReal.ofReal_add hC hD, ← ENNReal.ofReal_add hA hB]
    apply ENNReal.ofReal_le_ofReal
    have hrq : ∀ y, q y = 0 → mixLaw p p' y = 0 := by
      intro y hy
      unfold mixLaw
      rw [(h y hy).1, (h y hy).2]
      simp
    have hterm : ∀ y, p y * Real.log (p y / q y) + p' y * Real.log (p' y / q y) =
        (p y * Real.log (p y / mixLaw p p' y) + p' y * Real.log (p' y / mixLaw p p' y)) +
          2 * (mixLaw p p' y * Real.log (mixLaw p p' y / q y)) := by
      intro y
      have hr0 : 0 ≤ mixLaw p p' y := hr.1 y
      have hsum : p y + p' y = 2 * mixLaw p p' y := by unfold mixLaw; ring
      by_cases hz : mixLaw p p' y = 0
      · have e1 : p y = 0 := hr1 y hz
        have e2 : p' y = 0 := hr2 y hz
        rw [e1, e2, hz]
        simp
      · have hrpos : 0 < mixLaw p p' y := lt_of_le_of_ne hr0 (Ne.symm hz)
        have s1 := mul_log_split (hp.1 y) hrpos (hq.1 y) (h1 y)
        have s2 := mul_log_split (hp'.1 y) hrpos (hq.1 y) (h2 y)
        rw [s1, s2]
        have : p y * Real.log (mixLaw p p' y / q y) + p' y * Real.log (mixLaw p p' y / q y) =
            2 * (mixLaw p p' y * Real.log (mixLaw p p' y / q y)) := by
          rw [← add_mul, hsum]
          ring
        linarith
    have hge : ∀ y, 2 * (mixLaw p p' y - q y) ≤
        2 * (mixLaw p p' y * Real.log (mixLaw p p' y / q y)) := by
      intro y
      have := mul_log_div_ge (hr.1 y) (hq.1 y) (hrq y)
      linarith
    have hsum0 : ∑ y, 2 * (mixLaw p p' y - q y) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hr.2, hq.2]
      simp
    have hnn : 0 ≤ ∑ y, 2 * (mixLaw p p' y * Real.log (mixLaw p p' y / q y)) := by
      calc (0 : ℝ) = ∑ y, 2 * (mixLaw p p' y - q y) := hsum0.symm
        _ ≤ _ := Finset.sum_le_sum fun y _ => hge y
    have hsplit : ∑ y, (p y * Real.log (p y / q y) + p' y * Real.log (p' y / q y)) =
        ∑ y, (p y * Real.log (p y / mixLaw p p' y) + p' y * Real.log (p' y / mixLaw p p' y)) +
          ∑ y, 2 * (mixLaw p p' y * Real.log (mixLaw p p' y / q y)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => hterm y
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsplit
    linarith
  · have hex : ∃ y, q y = 0 ∧ ¬ (p y = 0 ∧ p' y = 0) := by
      by_contra hcon
      apply h
      intro y hy
      by_contra hn
      exact hcon ⟨y, hy, hn⟩
    obtain ⟨y, hy, hn⟩ := hex
    by_cases hpy : p y = 0
    · have hp'y : p' y ≠ 0 := fun h' => hn ⟨hpy, h'⟩
      rw [klDiv_of_not_abs (fun hh => hp'y (hh y hy)), add_top]
      exact le_top
    · rw [klDiv_of_not_abs (fun hh => hpy (hh y hy)), top_add]
      exact le_top

theorem klDiv_mix_ne_top {p p' : Out → ℝ} (hp : IsLaw p) (hp' : IsLaw p') :
    klDiv p (mixLaw p p') + klDiv p' (mixLaw p p') ≠ ⊤ := by
  rw [klDiv_of_abs (mixLaw_abs_left hp hp'), klDiv_of_abs (mixLaw_abs_right hp hp')]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

theorem klDiv_mix_toReal_pos {p p' : Out → ℝ} (hp : IsLaw p) (hp' : IsLaw p')
    (hne : ∃ y, p y ≠ p' y) : 0 < (klDiv p (mixLaw p p') + klDiv p' (mixLaw p p')).toReal := by
  have hr := mixLaw_isLaw hp hp'
  have hr1 := mixLaw_abs_left hp hp'
  have hr2 := mixLaw_abs_right hp hp'
  rw [klDiv_of_abs hr1, klDiv_of_abs hr2,
    ← ENNReal.ofReal_add (kl_sum_nonneg hp hr hr1) (kl_sum_nonneg hp' hr hr2),
    ENNReal.toReal_ofReal (add_nonneg (kl_sum_nonneg hp hr hr1) (kl_sum_nonneg hp' hr hr2))]
  have h1 : 0 < ∑ y, p y * Real.log (p y / mixLaw p p' y) := by
    refine kl_sum_pos hp hr hr1 ?_
    obtain ⟨y, hy⟩ := hne
    refine ⟨y, fun h => hy ?_⟩
    unfold mixLaw at h
    linarith
  have h2 := kl_sum_nonneg hp' hr hr2
  linarith

end KL

section ProbGap

variable {D S C Out : Type*} [Fintype D] [Fintype C] [Fintype Out]

omit [Fintype D] [Fintype C] in
theorem probGap_le {P : D → S} {p : S → C → Out → ℝ} {s s' : S} (hs : s ∈ Set.range P)
    (hs' : s' ∈ Set.range P) (hne : s ≠ s') :
    probGap P p ≤ ⨆ c : C, (klDiv (p s c) (mixLaw (p s c) (p s' c)) +
      klDiv (p s' c) (mixLaw (p s c) (p s' c))).toReal := by
  unfold probGap
  refine csInf_le ⟨0, ?_⟩ ⟨s, s', hs, hs', hne, rfl⟩
  rintro t ⟨a, b, -, -, -, rfl⟩
  exact Real.iSup_nonneg fun c => ENNReal.toReal_nonneg

/-- Theorem 394, item 2. -/
theorem probGap_pos {P : D → S} {p : S → C → Out → ℝ} (hp : ∀ x c, IsLaw (p (P x) c))
    (h2 : ∃ x y, P x ≠ P y)
    (hsep : ∀ s ∈ Set.range P, ∀ s' ∈ Set.range P, s ≠ s' → ∃ c, p s c ≠ p s' c) :
    0 < probGap P p := by
  let T : Set ℝ := {t : ℝ | ∃ s s', s ∈ Set.range P ∧ s' ∈ Set.range P ∧ s ≠ s' ∧
    t = ⨆ c : C, (klDiv (p s c) (mixLaw (p s c) (p s' c)) +
      klDiv (p s' c) (mixLaw (p s c) (p s' c))).toReal}
  have hpg : probGap P p = sInf T := rfl
  have hfin : T.Finite := by
    have hsub : T ⊆ (fun ss : S × S => ⨆ c : C, (klDiv (p ss.1 c) (mixLaw (p ss.1 c) (p ss.2 c)) +
        klDiv (p ss.2 c) (mixLaw (p ss.1 c) (p ss.2 c))).toReal) ''
          (Set.range P ×ˢ Set.range P) := by
      rintro t ⟨s, s', hs, hs', -, rfl⟩
      exact ⟨(s, s'), ⟨hs, hs'⟩, rfl⟩
    exact (((Set.finite_range P).prod (Set.finite_range P)).image _).subset hsub
  obtain ⟨x, y, hxy⟩ := h2
  have hne : T.Nonempty := ⟨_, P x, P y, ⟨x, rfl⟩, ⟨y, rfl⟩, hxy, rfl⟩
  obtain ⟨s, s', hs, hs', hss, hmem⟩ := hne.csInf_mem hfin
  rw [hpg, hmem]
  obtain ⟨c0, hc0⟩ := hsep s hs s' hs' hss
  obtain ⟨xs, rfl⟩ := hs
  obtain ⟨xs', rfl⟩ := hs'
  have hpos := klDiv_mix_toReal_pos (hp xs c0) (hp xs' c0) (by
    by_contra hn
    push_neg at hn
    exact hc0 (funext hn))
  exact lt_of_lt_of_le hpos (le_ciSup (f := fun c : C =>
    (klDiv (p (P xs) c) (mixLaw (p (P xs) c) (p (P xs') c)) +
      klDiv (p (P xs') c) (mixLaw (p (P xs) c) (p (P xs') c))).toReal)
    (Set.finite_range _).bddAbove c0)

/-- Theorem 394, item 3. -/
theorem kl_threshold {Y : Type*} (P : D → S) (R : D → Y) (p : S → C → Out → ℝ)
    (Q : Y → C → Out → ℝ) (μ : D → C → ℝ) (m : ℝ) (hp : ∀ x c, IsLaw (p (P x) c))
    (hQ : ∀ x c, IsLaw (Q (R x) c)) (hm : 0 < m) (hμ : ∀ x c, m ≤ μ x c)
    (h : ∑ x, ∑ c, ENNReal.ofReal (μ x c) * klDiv (p (P x) c) (Q (R x) c) <
      ENNReal.ofReal (m * probGap P p)) : eqRel R ≤ eqRel P := by
  classical
  intro x x' hxx'
  have hR : R x = R x' := hxx'
  by_contra hne
  have hP : P x ≠ P x' := hne
  rcases isEmpty_or_nonempty C with hC | hC
  · have hle := probGap_le (p := p) (⟨x, rfl⟩ : P x ∈ Set.range P) ⟨x', rfl⟩ hP
    rw [Real.iSup_of_isEmpty] at hle
    have : m * probGap P p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hle
    rw [ENNReal.ofReal_of_nonpos this] at h
    exact not_lt_zero' h
  · obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
      (f := fun c : C => (klDiv (p (P x) c) (mixLaw (p (P x) c) (p (P x') c)) +
        klDiv (p (P x') c) (mixLaw (p (P x) c) (p (P x') c))).toReal)
    have hle := probGap_le (p := p) (⟨x, rfl⟩ : P x ∈ Set.range P) ⟨x', rfl⟩ hP
    rw [← hc] at hle
    have hmix := klDiv_mix_add_le (hp x c) (hp x' c) (hQ x c)
    have hB : klDiv (p (P x') c) (Q (R x) c) = klDiv (p (P x') c) (Q (R x') c) := by rw [hR]
    rw [hB] at hmix
    set A := klDiv (p (P x) c) (Q (R x) c)
    set B := klDiv (p (P x') c) (Q (R x') c)
    have hne_top := klDiv_mix_ne_top (hp x c) (hp x' c)
    have h1 : ENNReal.ofReal (probGap P p) ≤ A + B := by
      calc ENNReal.ofReal (probGap P p) ≤ ENNReal.ofReal
            (klDiv (p (P x) c) (mixLaw (p (P x) c) (p (P x') c)) +
              klDiv (p (P x') c) (mixLaw (p (P x) c) (p (P x') c))).toReal :=
            ENNReal.ofReal_le_ofReal hle
        _ = klDiv (p (P x) c) (mixLaw (p (P x) c) (p (P x') c)) +
              klDiv (p (P x') c) (mixLaw (p (P x) c) (p (P x') c)) :=
            ENNReal.ofReal_toReal hne_top
        _ ≤ A + B := hmix
    have h2 : ENNReal.ofReal (m * probGap P p) ≤
        ENNReal.ofReal (μ x c) * A + ENNReal.ofReal (μ x' c) * klDiv (p (P x') c) (Q (R x') c) := by
      rw [ENNReal.ofReal_mul hm.le]
      calc ENNReal.ofReal m * ENNReal.ofReal (probGap P p) ≤ ENNReal.ofReal m * (A + B) :=
            mul_le_mul_left' h1 _
        _ = ENNReal.ofReal m * A + ENNReal.ofReal m * B := mul_add _ _ _
        _ ≤ _ := by
          exact add_le_add
            (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hμ x c)) _)
            (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hμ x' c)) _)
    have hxne : x ≠ x' := fun hh => hP (by rw [hh])
    have h3 : ENNReal.ofReal (μ x c) * A + ENNReal.ofReal (μ x' c) *
        klDiv (p (P x') c) (Q (R x') c) ≤ ∑ x, ∑ c, ENNReal.ofReal (μ x c) *
          klDiv (p (P x) c) (Q (R x) c) := by
      have hx1 : ENNReal.ofReal (μ x c) * A ≤ ∑ c', ENNReal.ofReal (μ x c') *
          klDiv (p (P x) c') (Q (R x) c') :=
        Finset.single_le_sum (f := fun c' => ENNReal.ofReal (μ x c') *
          klDiv (p (P x) c') (Q (R x) c')) (fun _ _ => zero_le _) (mem_univ c)
      have hx2 : ENNReal.ofReal (μ x' c) * klDiv (p (P x') c) (Q (R x') c) ≤ ∑ c', ENNReal.ofReal
          (μ x' c') * klDiv (p (P x') c') (Q (R x') c') :=
        Finset.single_le_sum (f := fun c' => ENNReal.ofReal (μ x' c') *
          klDiv (p (P x') c') (Q (R x') c')) (fun _ _ => zero_le _) (mem_univ c)
      calc _ ≤ _ := add_le_add hx1 hx2
        _ = ∑ x'' ∈ ({x, x'} : Finset D), ∑ c', ENNReal.ofReal (μ x'' c') *
              klDiv (p (P x'') c') (Q (R x'') c') :=
            (Finset.sum_pair (f := fun x'' => ∑ c', ENNReal.ofReal (μ x'' c') *
              klDiv (p (P x'') c') (Q (R x'') c')) hxne).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact absurd (lt_of_lt_of_le h (h2.trans h3)) (lt_irrefl _)

end ProbGap

end
end LTIntRelease.LTInt.Ch4
