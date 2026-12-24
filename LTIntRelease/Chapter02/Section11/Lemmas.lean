/- Lemmas of Section 2.11 of the paper: "Identification and the Predictive Factor".
Auxiliary results for Theorem 181 (the adaptive choice of the midpoints), Proposition 185 (the example
language) and Proposition 186 (existence and uniqueness of the pseudoinverse and its estimate). The numbered statements are in `Section11.lean`. -/
import LTIntRelease.Chapter02.Section11.Definitions

set_option linter.unusedSectionVars false

namespace LTIntRelease.LTInt.Ch2
open Finset P01 P01R
open scoped NNReal Matrix
noncomputable section
universe u v w t x y

/-! ### Lemmas for Theorem 181 -/

section Identification181
variable {S : Type u} {T : Type v} [Fintype S] [Fintype T] [DecidableEq S]

theorem vec_eq_tot (K : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s) {x : S → ℝ} (hx : IsDist x)
    (t : T) : (x ᵥ* K) t = tot (x ᵥ* K) * fragOp K x t := by
  have hpos := tot_pos_of_dist K hK hx
  simp only [fragOp, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

theorem diag_zero (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s) (hL : ∀ s, 0 < rowSum L s)
    {x : S → ℝ} (hx : IsDist x) (he : fragOp K x = fragOp L x) (t : T) :
    crossForm K L t x x = 0 := by
  rw [crossForm_apply]
  have := (fragOp_eq_iff_cross K L (tot_pos_of_dist K hK hx) (tot_pos_of_dist L hL hx)).mp he t
  linarith

theorem eq_of_diag_zero (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s)
    (hL : ∀ s, 0 < rowSum L s) {x : S → ℝ} (hx : IsDist x) (h : ∀ t, crossForm K L t x x = 0) :
    fragOp K x = fragOp L x := by
  rw [fragOp_eq_iff_cross K L (tot_pos_of_dist K hK hx) (tot_pos_of_dist L hL hx)]
  intro t
  have := h t
  rw [crossForm_apply] at this
  linarith

theorem cross_sym_formula (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s)
    (hL : ∀ s, 0 < rowSum L s) {x y : S → ℝ} (hx : IsDist x) (hy : IsDist y)
    (hxe : fragOp K x = fragOp L x) (hye : fragOp K y = fragOp L y) (t : T) :
    crossForm K L t x y + crossForm K L t y x =
      (fragOp K x t - fragOp K y t) *
        (tot (x ᵥ* K) * tot (y ᵥ* L) - tot (x ᵥ* L) * tot (y ᵥ* K)) := by
  rw [crossForm_apply, crossForm_apply, vec_eq_tot K hK hx t, vec_eq_tot L hL hx t,
    vec_eq_tot K hK hy t, vec_eq_tot L hL hy t, ← hxe, ← hye]
  ring

theorem mid_cross (K L : Matrix S T ℝ) (x y : S → ℝ) (t : T) :
    crossForm K L t ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x + y)) =
      (1 / 4) * (crossForm K L t x x + (crossForm K L t x y + crossForm K L t y x) +
        crossForm K L t y y) := by
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  ring

theorem mid_agree_iff (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s)
    (hL : ∀ s, 0 < rowSum L s) {x y : S → ℝ} (hx : IsDist x) (hy : IsDist y)
    (hxe : fragOp K x = fragOp L x) (hye : fragOp K y = fragOp L y) :
    fragOp K ((1 / 2 : ℝ) • (x + y)) = fragOp L ((1 / 2 : ℝ) • (x + y)) ↔
      ∀ t, (fragOp K x t - fragOp K y t) *
        (tot (x ᵥ* K) * tot (y ᵥ* L) - tot (x ᵥ* L) * tot (y ᵥ* K)) = 0 := by
  constructor
  · intro h t
    have h0 := diag_zero K L hK hL (mid_isDist hx hy) h t
    rw [mid_cross, diag_zero K L hK hL hx hxe t, diag_zero K L hK hL hy hye t,
      cross_sym_formula K L hK hL hx hy hxe hye t] at h0
    linarith
  · intro h
    refine eq_of_diag_zero K L hK hL (mid_isDist hx hy) (fun t => ?_)
    rw [mid_cross, diag_zero K L hK hL hx hxe t, diag_zero K L hK hL hy hye t,
      cross_sym_formula K L hK hL hx hy hxe hye t]
    have := h t
    linarith

/-- If all pairs of base points with different answers have the cross factor zero, the operators agree. -/
theorem agree_of_ratio (K L : Matrix S T ℝ) (hK : ∀ s, 0 < rowSum K s)
    (hL : ∀ s, 0 < rowSum L s) (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) (hu1 : ∑ s, u s = 1) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hpts : ∀ i, fragOp K (basePt u η i) = fragOp L (basePt u η i))
    (hρ : ∀ i j, fragOp K (basePt u η i) ≠ fragOp K (basePt u η j) →
      tot (basePt u η i ᵥ* K) * tot (basePt u η j ᵥ* L) -
        tot (basePt u η i ᵥ* L) * tot (basePt u η j ᵥ* K) = 0) :
    ∀ π, IsDist π → fragOp K π = fragOp L π := by
  have hd : ∀ i, IsDist (basePt u η i) := basePt_isDist u hu hu1 hη0 hη1
  refine fragOp_identification_finite K L hK hL u hu hu1 hη0 hη1 hpts (fun i j => ?_)
  rw [mid_agree_iff K L hK hL (hd i) (hd j) (hpts i) (hpts j)]
  intro t
  by_cases hij : fragOp K (basePt u η i) = fragOp K (basePt u η j)
  · rw [hij, sub_self, zero_mul]
  · rw [hρ i j hij, mul_zero]

end Identification181

section Chooser
variable {S : Type u} [Fintype S] [DecidableEq S] {X : Type w}

open Classical in
/-- The pivot of the second kind: an index with an answer different from that of `i0`, if there is one. -/
def pivot1 (a : S → X) (i0 : S) : S := if h : ∃ i, a i ≠ a i0 then h.choose else i0

open Classical in
/-- The adaptive choice of the midpoints: from the answers `a` at the base points, `n - 1` pairs. -/
def chooser (a : S → X) : Finset (S × S) :=
  if h : Nonempty S then
    ((Finset.univ : Finset S).erase h.some).image
      (fun j => if a j ≠ a h.some then (h.some, j) else (pivot1 a h.some, j))
  else ∅

theorem chooser_spec (a : S → X) [Nonempty S] :
    ∃ i0 i1 : S, (∀ j, j ≠ i0 → a j ≠ a i0 → (i0, j) ∈ chooser a) ∧
      (∀ j, j ≠ i0 → a j = a i0 → (i1, j) ∈ chooser a) ∧
      ((∃ i, a i ≠ a i0) → a i1 ≠ a i0) := by
  classical
  have h : Nonempty S := inferInstance
  refine ⟨h.some, pivot1 a h.some, ?_, ?_, ?_⟩
  · intro j hj hne
    unfold chooser
    rw [dif_pos h]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, by simp [hne]⟩
  · intro j hj heq
    unfold chooser
    rw [dif_pos h]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, by simp [heq]⟩
  · intro hex
    unfold pivot1
    rw [dif_pos hex]
    exact hex.choose_spec

theorem chooser_card (a : S → X) (n : ℕ) (hn : Fintype.card S = n) : (chooser a).card ≤ n - 1 := by
  classical
  by_cases h : Nonempty S
  · unfold chooser
    rw [dif_pos h]
    calc _ ≤ ((Finset.univ : Finset S).erase h.some).card := Finset.card_image_le
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
  · unfold chooser
    rw [dif_neg h]
    simp

theorem tree_lemma (a : S → X) (c : S → ℝ)
    (hch : ∀ p ∈ chooser a, a p.1 ≠ a p.2 → c p.1 = c p.2) :
    ∀ i j, a i ≠ a j → c i = c j := by
  intro i j hij
  haveI : Nonempty S := ⟨i⟩
  obtain ⟨i0, i1, h1, h2, h3⟩ := chooser_spec a
  have hex : ∃ k, a k ≠ a i0 := by
    by_cases hi : a i = a i0
    · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  have hi1 := h3 hex
  have hi1ne : i1 ≠ i0 := fun h => hi1 (by rw [h])
  have hc1 : c i0 = c i1 := hch (i0, i1) (h1 i1 hi1ne hi1) (fun h => hi1 h.symm)
  have hall : ∀ k, c k = c i0 := by
    intro k
    by_cases hk : k = i0
    · rw [hk]
    · by_cases hak : a k = a i0
      · have hm := h2 k hk hak
        have e1 : c i1 = c k := hch (i1, k) hm (by show a i1 ≠ a k; rw [hak]; exact hi1)
        linarith
      · have e2 : c i0 = c k :=
          hch (i0, k) (h1 k hk hak) (by show a i0 ≠ a k; exact fun h => hak h.symm)
        linarith
  rw [hall i, hall j]

end Chooser

section Assembly181
variable {S : Type u} {T : Type v} [Fintype S] [Fintype T] [DecidableEq S]

theorem criterion_181 (K L : FragmentKernel S T) (hK : ∀ s, 0 < rowSum K.mat s)
    (hL : ∀ s, 0 < rowSum L.mat s) :
    (∀ π : S → ℝ, IsDist π → K.operator π = L.operator π) ↔
      (∃ c : ℝ, 0 < c ∧ K.mat = c • L.mat) ∨
        (∃ r : T → ℝ, IsDist r ∧ ∀ s, normRow K.mat s = r ∧ normRow L.mat s = r) := by
  have key := fragOp_identification K.mat L.mat hK hL
  constructor
  · intro h
    rcases key.mp h with h1 | ⟨r, hr⟩
    · exact Or.inl h1
    · by_cases hS : Nonempty S
      · obtain ⟨s0⟩ := hS
        refine Or.inr ⟨r, ⟨fun t => ?_, ?_⟩, hr⟩
        · rw [← (hr s0).1]
          simp only [normRow, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr (hK s0).le) (K.nonneg s0 t)
        · rw [← (hr s0).1]
          simp only [normRow, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum]
          exact inv_mul_cancel₀ (hK s0).ne'
      · refine Or.inl ⟨1, one_pos, ?_⟩
        ext s t
        exact absurd ⟨s⟩ hS
  · rintro (h1 | ⟨r, _, hr⟩)
    · exact key.mpr (Or.inl h1)
    · exact key.mpr (Or.inr ⟨r, hr⟩)

theorem points_181 [LinearOrder S] (u : S → ℝ) (η : ℝ) (hu : ∀ s, 0 < u s) (hu1 : ∑ s, u s = 1)
    (hη0 : 0 < η) (hη1 : η < 1) (K L : FragmentKernel S T) (hK : ∀ s, 0 < rowSum K.mat s)
    (hL : ∀ s, 0 < rowSum L.mat s)
    (hpts : ∀ i, K.operator (basePt u η i) = L.operator (basePt u η i))
    (hmid : ∀ i j, i < j → K.operator ((1 / 2 : ℝ) • (basePt u η i + basePt u η j)) =
      L.operator ((1 / 2 : ℝ) • (basePt u η i + basePt u η j))) :
    ∀ π : S → ℝ, IsDist π → K.operator π = L.operator π := by
  refine fragOp_identification_finite K.mat L.mat hK hL u (fun s => (hu s).le) hu1 hη0 hη1 hpts
    (fun i j => ?_)
  rcases lt_trichotomy i j with h | h | h
  · exact hmid i j h
  · subst h
    have e : (1 / 2 : ℝ) • (basePt u η i + basePt u η i) = basePt u η i := by
      rw [← two_smul ℝ (basePt u η i), smul_smul]
      norm_num
    rw [e]
    exact hpts i
  · rw [add_comm]
    exact hmid j i h

theorem adaptive_181 (n : ℕ) (hn : Fintype.card S = n) (u : S → ℝ) (η : ℝ) (hu : ∀ s, 0 < u s)
    (hu1 : ∑ s, u s = 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ch : (S → T → ℝ) → Finset (S × S), (∀ a, (ch a).card ≤ n - 1) ∧
      ∀ K L : FragmentKernel S T, (∀ s, 0 < rowSum K.mat s) → (∀ s, 0 < rowSum L.mat s) →
        (∀ i, K.operator (basePt u η i) = L.operator (basePt u η i)) →
        (∀ p ∈ ch (fun i => K.operator (basePt u η i)),
          K.operator ((1 / 2 : ℝ) • (basePt u η p.1 + basePt u η p.2)) =
            L.operator ((1 / 2 : ℝ) • (basePt u η p.1 + basePt u η p.2))) →
        ∀ π : S → ℝ, IsDist π → K.operator π = L.operator π := by
  refine ⟨fun a => chooser a, fun a => chooser_card a n hn, ?_⟩
  intro K L hK hL hpts hchk
  have hd : ∀ i, IsDist (basePt u η i) := basePt_isDist u (fun s => (hu s).le) hu1 hη0 hη1
  have hkpos : ∀ i, 0 < tot (basePt u η i ᵥ* K.mat) := fun i => tot_pos_of_dist K.mat hK (hd i)
  have hlpos : ∀ i, 0 < tot (basePt u η i ᵥ* L.mat) := fun i => tot_pos_of_dist L.mat hL (hd i)
  set a : S → T → ℝ := fun i => K.operator (basePt u η i) with ha
  set c : S → ℝ := fun i => tot (basePt u η i ᵥ* K.mat) / tot (basePt u η i ᵥ* L.mat) with hc
  have hch : ∀ p ∈ chooser a, a p.1 ≠ a p.2 → c p.1 = c p.2 := by
    intro p hp hne
    have hm := hchk p hp
    have hiff := (mid_agree_iff K.mat L.mat hK hL (hd p.1) (hd p.2) (hpts p.1) (hpts p.2)).mp hm
    obtain ⟨t, ht⟩ : ∃ t, fragOp K.mat (basePt u η p.1) t ≠ fragOp K.mat (basePt u η p.2) t := by
      by_contra hcon
      push_neg at hcon
      exact hne (funext hcon)
    have hD := (mul_eq_zero.mp (hiff t)).resolve_left (sub_ne_zero.mpr ht)
    show tot (basePt u η p.1 ᵥ* K.mat) / tot (basePt u η p.1 ᵥ* L.mat) =
      tot (basePt u η p.2 ᵥ* K.mat) / tot (basePt u η p.2 ᵥ* L.mat)
    rw [div_eq_div_iff (hlpos _).ne' (hlpos _).ne']
    linarith
  have htree := tree_lemma a c hch
  refine agree_of_ratio K.mat L.mat hK hL u (fun s => (hu s).le) hu1 hη0 hη1 hpts
    (fun i j hij => ?_)
  have h1 := htree i j hij
  have h2 : tot (basePt u η i ᵥ* K.mat) / tot (basePt u η i ᵥ* L.mat) =
      tot (basePt u η j ᵥ* K.mat) / tot (basePt u η j ᵥ* L.mat) := h1
  rw [div_eq_div_iff (hlpos _).ne' (hlpos _).ne'] at h2
  linarith

/-- The number of the points of item 2 of Theorem 181: `n` points `π_i` and the midpoints of the pairs
`i < j`, together `n(n+1)/2`. -/
theorem card_points_181 [LinearOrder S] (n : ℕ) (hn : Fintype.card S = n) :
    n + (univ.filter (fun p : S × S => p.1 < p.2)).card = n * (n + 1) / 2 := by
  have h1 : (univ.filter (fun p : S × S => p.1 < p.2)).card = ∑ i : S, ∑ j : S, if i < j then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have h2 : (∑ i : S, ∑ j : S, if j < i then 1 else 0) = ∑ i : S, ∑ j : S, if i < j then 1 else 0 :=
    Finset.sum_comm
  have h3 : (∑ i : S, ∑ j : S, if i = j then 1 else 0) = n := by
    simp [hn]
  have h4 : (∑ i : S, ∑ j : S, if i < j then 1 else 0) + (∑ i : S, ∑ j : S, if j < i then 1 else 0) +
      (∑ i : S, ∑ j : S, if i = j then 1 else 0) = n * n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h5 : ∀ i : S, ((∑ j : S, if i < j then 1 else 0) + (∑ j : S, if j < i then 1 else 0) +
        (∑ j : S, if i = j then 1 else 0)) = n := by
      intro i
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h6 : ∀ j : S, ((if i < j then 1 else 0) + (if j < i then 1 else 0) +
          (if i = j then 1 else 0)) = 1 := by
        intro j
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.not_lt, h.ne]
        · simp [h]
        · simp [h, h.not_lt, h.ne']
      rw [Finset.sum_congr rfl (fun j _ => h6 j)]
      simp [hn]
    rw [Finset.sum_congr rfl (fun i _ => h5 i)]
    simp [hn]
  rw [h2, h3, ← h1] at h4
  have h7 : n * (n + 1) = n * n + n := by ring
  omega

end Assembly181

/-! ### Lemmas for Proposition 185: the example language -/

/-- The three texts of the example: `[0, 2]`, `[1, 2]` and `[2]` over `Fin 3` with `EOS = 2`. -/
def exText : Fin 3 → List (Fin 3)
  | 0 => [0, 2]
  | 1 => [1, 2]
  | 2 => [2]

theorem exText_isText (i : Fin 3) : IsText (2 : Fin 3) 2 (exText i) := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The language with three equiprobable realizations and the texts `exText`. -/
def exLang : FiniteLanguage.{0, 0, 0} (Fin 3) (2 : Fin 3) 2 Unit Unit (fun _ => Unit) where
  one_le := by norm_num
  Ω := Fin 3
  fintypeΩ := inferInstance
  μ := fun _ => 1 / 3
  μ_pos := fun _ => by norm_num
  μ_sum := by simp [Fin.sum_univ_three]
  Y := fun i => ⟨exText i, exText_isText i⟩
  cfg := fun _ => ()
  ptype := fun _ => ()
  fill := fun _ => ()

theorem exP (x : List (Fin 3)) : exLang.P x =
    ((if x <+: [0, 2] then (1 : ℝ) else 0) + (if x <+: [1, 2] then 1 else 0) +
      (if x <+: [2] then 1 else 0)) / 3 := by
  unfold FiniteLanguage.P P01R.cylP P01R.cyl
  rw [Finset.sum_filter]
  change (∑ a : Fin 3, if x <+: exText a then (1 / 3 : ℝ) else 0) = _
  rw [Fin.sum_univ_three]
  simp only [exText]
  split_ifs <;> norm_num

theorem exP_nil : exLang.P [] = 1 := by
  rw [exP]; norm_num

theorem exP_two : exLang.P [2] = 1 / 3 := by
  rw [exP]; simp

theorem exP_zero_append (w : List (Fin 3)) :
    exLang.P ([0] ++ w) = (if w <+: [2] then (1 : ℝ) else 0) / 3 := by
  rw [exP]
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp

theorem exP_one_append (w : List (Fin 3)) :
    exLang.P ([1] ++ w) = (if w <+: [2] then (1 : ℝ) else 0) / 3 := by
  rw [exP]
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp

theorem ex_pos : ∀ x ∈ ({[], [0], [1]} : Finset (List (Fin 3))), 0 < exLang.P x := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rw [exP_nil]; norm_num
  · have := exP_zero_append []; simp at this; rw [this]; norm_num
  · have := exP_one_append []; simp at this; rw [this]; norm_num

/-- The predictive setting of the example: `X = {ε, [0], [1]}`, `𝒞 = {ε}`. -/
def exSetting : exLang.PredictiveSetting where
  X := {[], [0], [1]}
  𝒞 := {[]}
  pos := ex_pos
  adm := by
    intro c hc x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hc
    subst hc
    rw [List.append_nil]
    exact ex_pos x (Finset.mem_coe.mp hx)

theorem exCtx (x w : List (Fin 3)) :
    exLang.ctxLaw x [] w = exLang.P (x ++ w) / exLang.P x := by
  simp [FiniteLanguage.ctxLaw, FiniteLanguage.cont, FiniteLanguage.P, P01R.contP]

theorem exP_zero : exLang.P [0] = 1 / 3 := by
  have := exP_zero_append []
  simpa using this

theorem exP_one : exLang.P [1] = 1 / 3 := by
  have := exP_one_append []
  simpa using this

theorem example_185 :
    ∃ (L' : FiniteLanguage.{0, 0, 0} (Fin 3) (2 : Fin 3) 2 Unit Unit (fun _ => Unit))
        (T' : L'.PredictiveSetting),
      ∃ s : T'.X → Bool,
        (∃ x x' : T'.X, s x = s x' ∧ T'.S x ≠ T'.S x') ∧
        (∃ x x' : T'.X,
          ContextEquiv toySig (fun _ (b : Bool) => b) () (some (s x)) (some (s x')) ∧
            T'.S x ≠ T'.S x') ∧
        (∃ x x' : T'.X, T'.S x = T'.S x' ∧
          ¬ ContextEquiv toySig (fun _ (b : Bool) => b) () (some (s x)) (some (s x'))) := by
  have hX0 : ([] : List (Fin 3)) ∈ exSetting.X := by simp [exSetting]
  have hX1 : ([0] : List (Fin 3)) ∈ exSetting.X := by simp [exSetting]
  have hX2 : ([1] : List (Fin 3)) ∈ exSetting.X := by simp [exSetting]
  have hC : ([] : List (Fin 3)) ∈ exSetting.𝒞 := by simp [exSetting]
  have hne : exSetting.S ⟨[], hX0⟩ ≠ exSetting.S ⟨[0], hX1⟩ := by
    intro h
    have h' := congrFun (congrFun h ⟨[], hC⟩) [2]
    simp only [FiniteLanguage.PredictiveSetting.S] at h'
    rw [exCtx, exCtx] at h'
    have h1 : exLang.P ([0] ++ [2]) = 1 / 3 := by
      rw [exP_zero_append]; simp
    simp only [List.nil_append, List.append_nil] at h'
    rw [exP_two, exP_nil, h1, exP_zero] at h'
    norm_num at h'
  have heq : exSetting.S ⟨[0], hX1⟩ = exSetting.S ⟨[1], hX2⟩ := by
    funext c w
    obtain ⟨c, hc⟩ := c
    have hc' : c = [] := by simpa [exSetting] using hc
    subst hc'
    simp only [FiniteLanguage.PredictiveSetting.S]
    rw [exCtx, exCtx, exP_zero_append, exP_one_append, exP_zero, exP_one]
  have hne2 : exSetting.S ⟨[], hX0⟩ ≠ exSetting.S ⟨[1], hX2⟩ := fun h => hne (h.trans heq.symm)
  have hs : (if ([] : List (Fin 3)) = [0] then false else true) =
      if ([1] : List (Fin 3)) = [0] then false else true := by simp
  refine ⟨exLang, exSetting, fun a => if a.1 = [0] then false else true,
    ⟨⟨[], hX0⟩, ⟨[1], hX2⟩, hs, hne2⟩,
    ⟨⟨[], hX0⟩, ⟨[1], hX2⟩, (toy_contextEquiv_iff _ _).mpr hs, hne2⟩,
    ⟨⟨[0], hX1⟩, ⟨[1], hX2⟩, heq, ?_⟩⟩
  rw [toy_contextEquiv_iff]
  simp

/-! ### Lemmas for Proposition 186 -/

section Lin186
variable {𝒮 : Type u} [Fintype 𝒮] {ι : Type v} [Fintype ι] {m : ℕ}

theorem eucl_nonneg (v : 𝒮 → ℝ) : 0 ≤ eucl v := Real.sqrt_nonneg _

theorem wnorm_nonneg (ν : ι → ℝ) (z : ι → Fin m → ℝ) : 0 ≤ wnorm ν z := Real.sqrt_nonneg _

theorem eucl_smul (c : ℝ) (v : 𝒮 → ℝ) : eucl (c • v) = |c| * eucl v := by
  unfold eucl
  have : ∑ s, (c • v) s ^ 2 = c ^ 2 * ∑ s, v s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem wnorm_smul (ν : ι → ℝ) (c : ℝ) (z : ι → Fin m → ℝ) :
    wnorm ν (c • z) = |c| * wnorm ν z := by
  unfold wnorm
  have : ∑ i, ν i * ∑ j, (c • z) i j ^ 2 = c ^ 2 * ∑ i, ν i * ∑ j, z i j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem eucl_eq_zero {v : 𝒮 → ℝ} (h : eucl v = 0) : v = 0 := by
  unfold eucl at h
  have h0 : ∑ s, v s ^ 2 = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg (fun s _ => sq_nonneg (v s)))).mp h
  funext s
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (v s))).mp h0 s
    (Finset.mem_univ s)
  simpa using this

theorem kmap_smul (K : ι → Matrix (Fin m) 𝒮 ℝ) (c : ℝ) (v : 𝒮 → ℝ) :
    kmap K (c • v) = c • kmap K v := by
  funext i
  simp [kmap, Matrix.mulVec_smul]

theorem kmap_sub (K : ι → Matrix (Fin m) 𝒮 ℝ) (v w : 𝒮 → ℝ) :
    kmap K (v - w) = kmap K v - kmap K w := by
  funext i
  simp [kmap, Matrix.mulVec_sub]

theorem wnorm_eq_prod (ν : ι → ℝ) (hν : ∀ c, 0 ≤ ν c) (z : ι → Fin m → ℝ) :
    wnorm ν z = Real.sqrt (∑ p : ι × Fin m, (Real.sqrt (ν p.1) * z p.1 p.2) ^ 2) := by
  unfold wnorm
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_pow, Real.sq_sqrt (hν c)]

theorem winner_eq_prod (ν : ι → ℝ) (hν : ∀ c, 0 ≤ ν c) (z w : ι → Fin m → ℝ) :
    winner ν z w =
      ∑ p : ι × Fin m, (Real.sqrt (ν p.1) * z p.1 p.2) * (Real.sqrt (ν p.1) * w p.1 p.2) := by
  unfold winner
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := Real.mul_self_sqrt (hν c)
  calc ν c * (z c i * w c i)
      = (Real.sqrt (ν c) * Real.sqrt (ν c)) * (z c i * w c i) := by rw [this]
    _ = _ := by ring

theorem winner_le (ν : ι → ℝ) (hν : ∀ c, 0 ≤ ν c) (z w : ι → Fin m → ℝ) :
    winner ν z w ≤ wnorm ν z * wnorm ν w := by
  rw [winner_eq_prod ν hν, wnorm_eq_prod ν hν, wnorm_eq_prod ν hν]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem wnorm_sq (ν : ι → ℝ) (hν : ∀ c, 0 ≤ ν c) (z : ι → Fin m → ℝ) :
    wnorm ν z ^ 2 = winner ν z z := by
  unfold wnorm winner
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun c _ =>
    mul_nonneg (hν c) (Finset.sum_nonneg (fun i _ => sq_nonneg _))))]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [sq]

theorem smin_le (ν : ι → ℝ) (K : ι → Matrix (Fin m) 𝒮 ℝ) (V : Submodule ℝ (𝒮 → ℝ))
    {v : 𝒮 → ℝ} (hv : v ∈ V) : smin ν K V * eucl v ≤ wnorm ν (kmap K v) := by
  by_cases h0 : eucl v = 0
  · rw [h0, mul_zero]
    exact wnorm_nonneg _ _
  · have hpos : 0 < eucl v := lt_of_le_of_ne (eucl_nonneg v) (Ne.symm h0)
    have hw : (eucl v)⁻¹ • v ∈ V := V.smul_mem _ hv
    have he : eucl ((eucl v)⁻¹ • v) = 1 := by
      rw [eucl_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    have hle : smin ν K V ≤ wnorm ν (kmap K ((eucl v)⁻¹ • v)) :=
      csInf_le ⟨0, by rintro t ⟨w, _, _, rfl⟩; exact wnorm_nonneg _ _⟩ ⟨_, hw, he, rfl⟩
    rw [kmap_smul, wnorm_smul, abs_of_pos (inv_pos.mpr hpos)] at hle
    calc smin ν K V * eucl v ≤ ((eucl v)⁻¹ * wnorm ν (kmap K v)) * eucl v :=
          mul_le_mul_of_nonneg_right hle hpos.le
      _ = wnorm ν (kmap K v) := by field_simp

theorem eucl_P_le (ν : ι → ℝ) (hν : ∀ c, 0 < ν c) (K : ι → Matrix (Fin m) 𝒮 ℝ)
    (V : Submodule ℝ (𝒮 → ℝ)) (hσ : 0 < smin ν K V) (P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ))
    (hP : IsMoorePenrose ν K V P) (z : ι → Fin m → ℝ) :
    eucl (P z) ≤ wnorm ν z / smin ν K V := by
  obtain ⟨hmem, hAPA, hPAP, hsa, -⟩ := hP
  have hν0 : ∀ c, 0 ≤ ν c := fun c => (hν c).le
  rw [le_div_iff₀ hσ]
  have h1 := smin_le ν K V (hmem z)
  have h2 : wnorm ν (kmap K (P z)) ≤ wnorm ν z := by
    have hX0 : 0 ≤ wnorm ν (kmap K (P z)) := wnorm_nonneg _ _
    have hsq : wnorm ν (kmap K (P z)) ^ 2 = winner ν (kmap K (P z)) (kmap K (P z)) :=
      wnorm_sq ν hν0 _
    have hstep : winner ν (kmap K (P z)) (kmap K (P z)) = winner ν z (kmap K (P z)) := by
      rw [hsa z (kmap K (P z)), hPAP z]
    have hcs : winner ν z (kmap K (P z)) ≤ wnorm ν z * wnorm ν (kmap K (P z)) :=
      winner_le ν hν0 _ _
    by_cases hX00 : wnorm ν (kmap K (P z)) = 0
    · rw [hX00]
      exact wnorm_nonneg _ _
    · have hXpos : 0 < wnorm ν (kmap K (P z)) := lt_of_le_of_ne hX0 (Ne.symm hX00)
      by_contra hlt
      push_neg at hlt
      nlinarith
  linarith

theorem P_left_inv (ν : ι → ℝ) (K : ι → Matrix (Fin m) 𝒮 ℝ) (V : Submodule ℝ (𝒮 → ℝ))
    (hσ : 0 < smin ν K V) (P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ)) (hP : IsMoorePenrose ν K V P)
    {v : 𝒮 → ℝ} (hv : v ∈ V) : P (kmap K v) = v := by
  obtain ⟨hmem, hAPA, -⟩ := hP
  have hw : P (kmap K v) - v ∈ V := V.sub_mem (hmem _) hv
  have h0 : kmap K (P (kmap K v) - v) = 0 := by rw [kmap_sub, hAPA v hv, sub_self]
  have h1 := smin_le ν K V hw
  rw [h0] at h1
  have hz : wnorm ν (0 : ι → Fin m → ℝ) = 0 := by simp [wnorm]
  rw [hz] at h1
  have hnn := eucl_nonneg (P (kmap K v) - v)
  have hle : eucl (P (kmap K v) - v) ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hσ hc
    linarith
  exact sub_eq_zero.mp (eucl_eq_zero (le_antisymm hle hnn))

theorem identifiability_aux (ν : ι → ℝ) (hν : ∀ c, 0 < ν c) (K : ι → Matrix (Fin m) 𝒮 ℝ)
    (V : Submodule ℝ (𝒮 → ℝ)) (hσ : 0 < smin ν K V) (P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ))
    (hP : IsMoorePenrose ν K V P) (R0 Rx : 𝒮 → ℝ) (hRx : Rx - R0 ∈ V) (q : ι → Fin m → ℝ) :
    eucl (R0 + P (q - kmap K R0) - Rx) ≤ wnorm ν (q - kmap K Rx) / smin ν K V ∧
      R0 + P (q - kmap K R0) - Rx = P (q - kmap K Rx) := by
  have hl := P_left_inv ν K V hσ P hP hRx
  have key : R0 + P (q - kmap K R0) - Rx = P (q - kmap K Rx) := by
    have e : q - kmap K R0 = (q - kmap K Rx) + kmap K (Rx - R0) := by
      rw [kmap_sub]
      abel
    rw [e, map_add, hl]
    abel
  exact ⟨by rw [key]; exact eucl_P_le ν hν K V hσ P hP _, key⟩

/-- The inner product `winner` as a bilinear map. -/
def wform (ν : ι → ℝ) : (ι → Fin m → ℝ) →ₗ[ℝ] (ι → Fin m → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (winner ν)
    (fun a b w => by simp only [winner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun c a w => by
      simp only [winner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun a w w' => by simp only [winner, Pi.add_apply, Finset.sum_add_distrib, mul_add])
    (fun c a w => by
      simp only [winner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- The map `𝖪` as a linear map. -/
def kmapL (K : ι → Matrix (Fin m) 𝒮 ℝ) : (𝒮 → ℝ) →ₗ[ℝ] (ι → Fin m → ℝ) :=
  LinearMap.pi fun c => (K c).mulVecLin

theorem winner_comm (ν : ι → ℝ) (z w : ι → Fin m → ℝ) : winner ν z w = winner ν w z := by
  unfold winner
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_congr rfl fun j _ => mul_comm (z i j) (w i j)]

theorem winner_sub_left (ν : ι → ℝ) (z z' w : ι → Fin m → ℝ) :
    winner ν (z - z') w = winner ν z w - winner ν z' w := by
  show wform ν (z - z') w = wform ν z w - wform ν z' w
  rw [map_sub, LinearMap.sub_apply]

/-- For `σ_min(𝖪|_V) > 0` the Moore--Penrose pseudoinverse of `𝖪|_V` exists and is unique. -/
theorem exists_unique_moorePenrose (ν : ι → ℝ) (hν : ∀ c, 0 < ν c) (K : ι → Matrix (Fin m) 𝒮 ℝ)
    (V : Submodule ℝ (𝒮 → ℝ)) (hσ : 0 < smin ν K V) :
    ∃! P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ), IsMoorePenrose ν K V P := by
  have hν0 : ∀ c, 0 ≤ ν c := fun c => (hν c).le
  let A : V →ₗ[ℝ] (ι → Fin m → ℝ) := kmapL K ∘ₗ V.subtype
  let B : LinearMap.BilinForm ℝ V := (wform ν).compl₁₂ A A
  have hinj : ∀ v ∈ V, winner ν (kmap K v) (kmap K v) = 0 → v = 0 := by
    intro v hv h
    have h1 := smin_le ν K V hv
    have h2 : wnorm ν (kmap K v) = 0 := by
      have h3 := wnorm_sq ν hν0 (kmap K v)
      rw [h] at h3
      exact pow_eq_zero_iff two_ne_zero |>.mp h3
    rw [h2] at h1
    have h4 : eucl v ≤ 0 := by
      by_contra hc
      push_neg at hc
      have := mul_pos hσ hc
      linarith
    exact eucl_eq_zero (le_antisymm h4 (eucl_nonneg v))
  have hB : B.Nondegenerate := by
    intro v hv
    have h0 : winner ν (kmap K (v : 𝒮 → ℝ)) (kmap K (v : 𝒮 → ℝ)) = 0 := hv v
    exact Subtype.ext (hinj v v.2 h0)
  let P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ) :=
    V.subtype ∘ₗ (B.toDual hB).symm.toLinearMap ∘ₗ (wform ν).compl₂ A
  have hmem : ∀ z, P z ∈ V := fun z => ((B.toDual hB).symm ((wform ν).compl₂ A z)).2
  have hchar : ∀ z, ∀ v ∈ V, winner ν (kmap K (P z)) (kmap K v) = winner ν z (kmap K v) := by
    intro z v hv
    have h := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) ((wform ν).compl₂ A z) ⟨v, hv⟩
    exact h
  have huniq : ∀ u ∈ V, ∀ u' ∈ V,
      (∀ v ∈ V, winner ν (kmap K u) (kmap K v) = winner ν (kmap K u') (kmap K v)) → u = u' := by
    intro u hu u' hu' h
    have hs : ∀ w, winner ν (kmap K (u - u')) w = winner ν (kmap K u) w - winner ν (kmap K u') w :=
      fun w => by rw [kmap_sub, winner_sub_left]
    have h0 : u - u' = 0 := hinj _ (V.sub_mem hu hu') (by
      rw [hs, h _ (V.sub_mem hu hu'), sub_self])
    exact sub_eq_zero.mp h0
  have hleft : ∀ v ∈ V, P (kmap K v) = v := fun v hv =>
    huniq _ (hmem _) v hv (fun w hw => hchar _ w hw)
  refine ⟨P, ⟨hmem, fun v hv => by rw [hleft v hv], fun z => hleft _ (hmem z), fun z w => ?_,
    fun v hv v' hv' => by rw [hleft v hv, hleft v' hv']⟩, ?_⟩
  · rw [winner_comm ν (kmap K (P z)) w, ← hchar w _ (hmem z),
      winner_comm ν (kmap K (P w)) (kmap K (P z)), hchar z _ (hmem w)]
  · intro P' hP'
    replace hP' : IsMoorePenrose ν K V P' := hP'
    refine LinearMap.ext fun z => huniq _ (hP'.1 z) _ (hmem z) (fun v hv => ?_)
    rw [hchar z v hv, hP'.2.2.2.1 z (kmap K v), P_left_inv ν K V hσ P' hP' hv]

end Lin186

end

end LTIntRelease.LTInt.Ch2
