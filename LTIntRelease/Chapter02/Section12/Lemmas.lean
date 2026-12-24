/- Lemmas of Section 2.12 of the paper: "Recognition of an Incomplete Pattern".
Auxiliary results for Theorems 190 and 191 (the link of Definition 187 with the residual masses of the
existing vocabulary, the padded prefixes, the example language of strict decrease) and for Lemma 193
(the multiplicative form of the late-contrast estimate). The numbered statements are in `Section12.lean`. -/
import LTIntRelease.Chapter02.Section12.Definitions
import LTIntRelease.Chapter02.Section09.Lemmas

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

/-! ### Lemmas for Theorems 190 and 191 -/

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

theorem cyl_nonempty_of_pos (x : List Sym) (hx : 0 < L.P x) : (L.cyl x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h' : P01R.cyl L.str x = ∅ := h
  have : L.P x = 0 := by
    unfold FiniteLanguage.P P01R.cylP
    rw [h']
    simp
  linarith

open Classical in
theorem occ_finsum (ω : L.Ω) (p : PT) :
    ∑ᶠ a : Fill p, (if L.occ ω = ⟨p, a⟩ then L.μ ω else 0) =
      if L.ptype ω = p then L.μ ω else 0 := by
  by_cases h : L.ptype ω = p
  · subst h
    rw [if_pos rfl, finsum_eq_single _ (L.fill ω)]
    · simp [FiniteLanguage.occ]
    · intro a ha
      rw [if_neg]
      intro h2
      apply ha
      simp only [FiniteLanguage.occ, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h2
      exact h2.symm
  · rw [if_neg h]
    have : ∀ a : Fill p, (if L.occ ω = ⟨p, a⟩ then L.μ ω else 0) = 0 := by
      intro a
      rw [if_neg]
      intro h2
      apply h
      simp only [FiniteLanguage.occ, Sigma.mk.inj_iff] at h2
      exact h2.1
    simp [this]

open Classical in
theorem occ_support_finite (ω : L.Ω) (p : PT) :
    (Function.support fun a : Fill p => if L.occ ω = ⟨p, a⟩ then L.μ ω else 0).Finite := by
  apply Set.Subsingleton.finite
  intro a ha a' ha'
  have h1 : L.occ ω = ⟨p, a⟩ := by
    by_contra h
    exact ha (if_neg h)
  have h2 : L.occ ω = ⟨p, a'⟩ := by
    by_contra h
    exact ha' (if_neg h)
  have := h1.symm.trans h2
  simpa [Sigma.mk.inj_iff] using this

open Classical in
theorem typeMass_eq_finsum (x : List Sym) (p : PT) :
    P01R.typeMass L.μ L.str L.ptype x p = ∑ᶠ a : Fill p, L.resMass x p a := by
  have h1 : ∀ a : Fill p, L.resMass x p a =
      ∑ ω ∈ L.cyl x, if L.occ ω = ⟨p, a⟩ then L.μ ω else 0 :=
    fun a => Finset.sum_filter _ _
  simp_rw [h1]
  rw [← sum_finsum_comm (L.cyl x) (fun ω a => if L.occ ω = ⟨p, a⟩ then L.μ ω else 0)
    (fun ω _ => occ_support_finite L ω p)]
  simp_rw [occ_finsum]
  unfold P01R.typeMass
  rw [Finset.sum_filter]
  rfl

open Classical in
theorem postType_eq (x : List Sym) (p : PT) :
    L.postType x p = P01R.postType L.μ L.str L.ptype x p := by
  unfold FiniteLanguage.postType P01R.postType
  rw [typeMass_eq_finsum]
  rfl

theorem resMass_mono (x y : List Sym) (p : PT) (a : Fill p) :
    L.resMass (x ++ y) p a ≤ L.resMass x p a := by
  classical
  unfold FiniteLanguage.resMass
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (P01R.cyl_append_subset L.str x y))
    (fun ω _ _ => L.μ_nonneg ω)

theorem possTypes_nonempty (x : List Sym) (hx : 0 < L.P x) : (L.possTypes x).Nonempty := by
  classical
  obtain ⟨ω, hω⟩ := L.cyl_nonempty_of_pos x hx
  refine ⟨L.ptype ω, L.fill ω, lt_of_lt_of_le (L.μ_pos ω) ?_⟩
  unfold FiniteLanguage.resMass
  exact Finset.single_le_sum (f := L.μ) (fun ω' _ => L.μ_nonneg ω')
    (Finset.mem_filter.mpr ⟨hω, rfl⟩)

theorem featSupp_nonempty {Z : Type w} [DecidableEq Z] (g : L.Ω → Z) (x : List Sym)
    (hx : 0 < L.P x) : (P01R.featSupp L.μ L.str g x).Nonempty := by
  obtain ⟨ω, hω⟩ := L.cyl_nonempty_of_pos x hx
  refine ⟨g ω, lt_of_lt_of_le (L.μ_pos ω) ?_⟩
  exact Finset.single_le_sum (f := L.μ) (fun ω' _ => L.μ_nonneg ω')
    (Finset.mem_filter.mpr ⟨hω, rfl⟩)

open Classical in
theorem le_resMass (x : List Sym) (p : PT) (a : Fill p) (ω : L.Ω) (hω : ω ∈ L.cyl x)
    (h : L.occ ω = ⟨p, a⟩) : L.μ ω ≤ L.resMass x p a := by
  unfold FiniteLanguage.resMass
  exact Finset.single_le_sum (f := L.μ) (fun ω' _ => L.μ_nonneg ω')
    (Finset.mem_filter.mpr ⟨hω, h⟩)

open Classical in
theorem resMass_eq_zero (x : List Sym) (p : PT) (a : Fill p)
    (h : ∀ ω ∈ L.cyl x, L.occ ω ≠ ⟨p, a⟩) : L.resMass x p a = 0 := by
  unfold FiniteLanguage.resMass
  apply Finset.sum_eq_zero
  intro ω hω
  exact absurd (Finset.mem_filter.mp hω).2 (h ω (Finset.mem_filter.mp hω).1)

end FiniteLanguage

namespace FiniteLanguage
variable {Sym : Type u}

theorem paddedPrefix_eq_iff (t : ℕ) (y y' : List Sym) :
    FiniteLanguage.paddedPrefix t y = FiniteLanguage.paddedPrefix t y' ↔
      y.take t = y'.take t := by
  have key : ∀ (l : List Sym) (k : ℕ),
      List.filterMap id ((l.map some) ++ List.replicate k none) = l := by
    intro l k
    have hk : List.filterMap id (List.replicate k (none : Option Sym)) = [] := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ] using ih
    induction l with
    | nil => simpa using hk
    | cons a l ih => simpa using ih
  constructor
  · intro h
    unfold FiniteLanguage.paddedPrefix at h
    have h2 := congrArg (List.filterMap id) h
    rwa [key, key] at h2
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_take] at hl
    unfold FiniteLanguage.paddedPrefix
    rw [h]
    congr 2
    omega

end FiniteLanguage

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

open Classical in
theorem cellAt_eq (t : ℕ) (ω : L.Ω) :
    L.cellAt t ω = P01R.cellOf (P01R.prefObs L.str) t ω := by
  ext ω'
  simp [FiniteLanguage.cellAt, P01R.cellOf, P01R.prefObs, paddedPrefix_eq_iff]

open Classical in
theorem postAt_eq (B : Finset L.Ω) (t : ℕ) (ω : L.Ω) :
    L.postAt B t ω = P01R.postAt L.μ L.str B t ω := by
  unfold FiniteLanguage.postAt P01R.postAt
  rw [cellAt_eq]

end FiniteLanguage

/-- The texts `[0, 0, 2]` and `[0, 1, 2]` of the example in which the set of fillings strictly decreases. -/
def exTextB : Bool → List (Fin 3)
  | false => [0, 0, 2]
  | true => [0, 1, 2]

theorem exTextB_isText (b : Bool) : IsText (2 : Fin 3) 3 (exTextB b) := by
  cases b <;> refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The language with two realizations, one type and the filling equal to the second symbol. -/
def exLangB : FiniteLanguage.{0, 0, 0} (Fin 3) (2 : Fin 3) 3 Unit Unit (fun _ => Bool) where
  one_le := by norm_num
  Ω := Bool
  fintypeΩ := inferInstance
  μ := fun _ => 1 / 2
  μ_pos := fun _ => by norm_num
  μ_sum := by simp [Fintype.sum_bool]
  Y := fun b => ⟨exTextB b, exTextB_isText b⟩
  cfg := fun _ => ()
  ptype := fun _ => ()
  fill := fun b => b

theorem exLangB_strict :
    ∃ (x' y' : List (Fin 3)) (p : Unit),
      0 < exLangB.P (x' ++ y') ∧ exLangB.admFill (x' ++ y') p ⊂ exLangB.admFill x' p := by
  classical
  refine ⟨[0], [0], (), ?_, ?_⟩
  · have hmem : false ∈ P01R.cyl exLangB.str ([0] ++ [0]) := by
      unfold P01R.cyl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[2], rfl⟩⟩
    unfold FiniteLanguage.P P01R.cylP
    exact lt_of_lt_of_le (exLangB.μ_pos false)
      (Finset.single_le_sum (f := exLangB.μ) (fun ω _ => exLangB.μ_nonneg ω) hmem)
  · refine ⟨fun a ha => ?_, fun h => ?_⟩
    · exact lt_of_lt_of_le ha (exLangB.resMass_mono [0] [0] () a)
    · have h1 : 0 < exLangB.resMass [0] () true := by
        have hc : true ∈ exLangB.cyl [0] := by
          show true ∈ P01R.cyl exLangB.str [0]
          unfold P01R.cyl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[1, 2], rfl⟩⟩
        exact lt_of_lt_of_le (exLangB.μ_pos true) (exLangB.le_resMass [0] () true true hc rfl)
      have h2 : 0 < exLangB.resMass ([0] ++ [0]) () true := h h1
      rw [exLangB.resMass_eq_zero] at h2
      · exact lt_irrefl _ h2
      · intro ω hω ho
        simp only [FiniteLanguage.occ, Sigma.mk.inj_iff, heq_eq_eq] at ho
        have hω' : ω = true := ho.2
        subst hω'
        have hc' : true ∈ P01R.cyl exLangB.str ([0] ++ [0]) := hω
        unfold P01R.cyl at hc'
        obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp hc'
        have ht' : [0] ++ [0] ++ t = [0, 1, 2] := ht
        simp at ht'

/-! ### Lemmas for Lemma 193 -/

section LateContrastLemmas
variable {α : Type u} [Fintype α]

theorem pmass_nonneg' (H : ℕ) {Q : List α → ℝ} (hQ : ∀ w, 0 ≤ Q w) (u : List α) :
    0 ≤ pmass H Q u := wsum_nonneg _ (fun w => hQ _)

theorem sum_pmass_succ (H : ℕ) (Q : List α → ℝ) (u : List α) (hu : u.length < H) :
    ∑ a, pmass H Q (u ++ [a]) = pmass H Q u := by
  obtain ⟨k, hk⟩ : ∃ k, H - u.length = k + 1 := ⟨H - u.length - 1, by omega⟩
  have e : ∀ a, pmass H Q (u ++ [a]) = wsum k (fun w => Q (u ++ a :: w)) := by
    intro a
    unfold pmass
    have : H - (u ++ [a]).length = k := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [this]
    simp only [List.append_assoc, List.singleton_append]
  rw [Finset.sum_congr rfl (fun a _ => e a)]
  unfold pmass
  rw [hk]
  rfl

theorem sum_cond1 (H : ℕ) (Q : List α → ℝ) (u : List α) (hu : u.length < H)
    (hp : 0 < pmass H Q u) : ∑ a, cond1 H Q u a = 1 := by
  unfold cond1
  rw [← Finset.sum_div, sum_pmass_succ H Q u hu, div_self hp.ne']

theorem cond1_nonneg (H : ℕ) {Q : List α → ℝ} (hQ : ∀ w, 0 ≤ Q w) (u : List α) (a : α) :
    0 ≤ cond1 H Q u a :=
  div_nonneg (pmass_nonneg' H hQ _) (pmass_nonneg' H hQ _)

theorem Dstep_le_one (H : ℕ) {Q Q' : List α → ℝ} (hQ : ∀ w, 0 ≤ Q w) (hQ' : ∀ w, 0 ≤ Q' w)
    (u : List α) (hu : u.length < H) (hp : 0 < pmass H Q u) (hp' : 0 < pmass H Q' u) :
    Dstep H Q Q' u ≤ 1 := by
  unfold Dstep tvA
  have h1 := sum_cond1 H Q u hu hp
  have h2 := sum_cond1 H Q' u hu hp'
  have : ∑ a, |cond1 H Q u a - cond1 H Q' u a| ≤ ∑ a, (cond1 H Q u a + cond1 H Q' u a) :=
    Finset.sum_le_sum (fun a _ => by
      have := cond1_nonneg H hQ u a
      have := cond1_nonneg H hQ' u a
      rw [abs_le]
      constructor <;> linarith)
  rw [Finset.sum_add_distrib, h1, h2] at this
  linarith

theorem sum_bound_mult (m m' X : α → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm1 : ∑ a, m a = 1) (hm1' : ∑ a, m' a = 1)
    (hX : ∀ a, X a ≤ |m a - m' a| + 2 * min (m a) (m' a) * (1 - θ)) :
    (1 / 2) * ∑ a, X a ≤ 1 - θ * (1 - (1 / 2) * ∑ a, |m a - m' a|) := by
  have hmin : ∀ a, 2 * min (m a) (m' a) = m a + m' a - |m a - m' a| := by
    intro a
    rcases le_total (m a) (m' a) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hsmin : 2 * ∑ a, min (m a) (m' a) = 2 - ∑ a, |m a - m' a| := by
    calc 2 * ∑ a, min (m a) (m' a) = ∑ a, 2 * min (m a) (m' a) := by rw [Finset.mul_sum]
      _ = ∑ a, (m a + m' a - |m a - m' a|) := Finset.sum_congr rfl (fun a _ => hmin a)
      _ = 2 - ∑ a, |m a - m' a| := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hm1, hm1']; ring
  have h1 : ∑ a, X a ≤ ∑ a, |m a - m' a| + (1 - θ) * (2 * ∑ a, min (m a) (m' a)) := by
    calc ∑ a, X a ≤ ∑ a, (|m a - m' a| + 2 * min (m a) (m' a) * (1 - θ)) :=
          Finset.sum_le_sum (fun a _ => hX a)
      _ = ∑ a, |m a - m' a| + (1 - θ) * (2 * ∑ a, min (m a) (m' a)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hsmin] at h1
  nlinarith [h1]

/-- The multiplicative form of the late-contrast estimate. -/
theorem late_contrast_mult : ∀ (H : ℕ) (Q Q' : List α → ℝ), (∀ w, 0 ≤ Q w) → (∀ w, 0 ≤ Q' w) →
    wsum H Q = 1 → wsum H Q' = 1 → ∀ d : ℕ → ℝ, (∀ j, j < H → 0 ≤ d j ∧ d j ≤ 1) →
    (∀ u : List α, u.length < H → 0 < pmass H Q u → 0 < pmass H Q' u →
      Dstep H Q Q' u ≤ d u.length) →
    tvW H Q Q' ≤ 1 - ∏ j ∈ range H, (1 - d j) := by
  intro H
  induction H with
  | zero =>
    intro Q Q' _ _ h1 h1' d _ _
    have e1 : Q [] = 1 := h1
    have e2 : Q' [] = 1 := h1'
    simp [tvW, wsum, e1, e2]
  | succ H ih =>
    intro Q Q' hQ hQ' h1 h1' d hd hD
    have hθ0 : 0 ≤ ∏ j ∈ range H, (1 - d (j + 1)) :=
      Finset.prod_nonneg (fun j hj => by
        have := (hd (j + 1) (by have := Finset.mem_range.mp hj; omega)).2
        linarith)
    have hθ1 : ∏ j ∈ range H, (1 - d (j + 1)) ≤ 1 :=
      Finset.prod_le_one (fun j hj => by
        have := (hd (j + 1) (by have := Finset.mem_range.mp hj; omega)).2
        linarith)
        (fun j hj => by
        have := (hd (j + 1) (by have := Finset.mem_range.mp hj; omega)).1
        linarith)
    set θ := ∏ j ∈ range H, (1 - d (j + 1)) with hθ
    have hstep : ∀ a, wsum H (fun w => |Q (a :: w) - Q' (a :: w)|) ≤
        |wsum H (fun w => Q (a :: w)) - wsum H (fun w => Q' (a :: w))| +
          2 * min (wsum H (fun w => Q (a :: w))) (wsum H (fun w => Q' (a :: w))) * (1 - θ) := by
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
          (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega))
          (fun u hu hp hp' => by
            rw [Dstep_cons H Q Q' a hpos.ne' hpos'.ne' u]
            rw [pmass_div, ← pmass_cons] at hp hp'
            exact hD (a :: u) (by simp only [List.length_cons]; omega)
              ((div_pos_iff_of_pos_right hpos).mp hp) ((div_pos_iff_of_pos_right hpos').mp hp'))
        unfold tvW at hIH
        beta_reduce at hIH
        have h2 : wsum H (fun w => |Q (a :: w) / m - Q' (a :: w) / m'|) ≤ 2 * (1 - θ) := by
          linarith
        calc min m m' * wsum H (fun w => |Q (a :: w) / m - Q' (a :: w) / m'|)
            ≤ min m m' * (2 * (1 - θ)) :=
              mul_le_mul_of_nonneg_left h2 hmin.le
          _ = 2 * min m m' * (1 - θ) := by ring
      · rw [← hmin]
        simp
    have hb := sum_bound_mult (fun a => wsum H (fun w => Q (a :: w)))
      (fun a => wsum H (fun w => Q' (a :: w)))
      (fun a => wsum H (fun w => |Q (a :: w) - Q' (a :: w)|)) θ hθ0 hθ1 h1 h1' hstep
    beta_reduce at hb
    have hDnil : Dstep (H + 1) Q Q' [] =
        (1 / 2) * ∑ a, |wsum H (fun w => Q (a :: w)) - wsum H (fun w => Q' (a :: w))| := by
      unfold Dstep tvA
      simp only [cond1_nil H Q h1, cond1_nil H Q' h1']
    have hD0 : Dstep (H + 1) Q Q' [] ≤ d 0 := by
      have hp : 0 < pmass (H + 1) Q [] := by rw [pmass_nil, h1]; norm_num
      have hp' : 0 < pmass (H + 1) Q' [] := by rw [pmass_nil, h1']; norm_num
      exact hD [] (by simp) hp hp'
    have hprod : ∏ j ∈ range (H + 1), (1 - d j) = θ * (1 - d 0) :=
      Finset.prod_range_succ' (fun j => 1 - d j) H
    rw [hprod]
    show (1 / 2) * ∑ a, wsum H (fun w => |Q (a :: w) - Q' (a :: w)|) ≤ _
    rw [← hDnil] at hb
    have hd0 := (hd 0 (by omega)).2
    nlinarith [hb, hD0, hθ0]

/-- The Weierstrass product inequality. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hfa0 := h0 a (Finset.mem_insert_self a s)
    have hfa1 := h1 a (Finset.mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg hfa0 hS, mul_nonneg (sub_nonneg.mpr hfa1) (sub_nonneg.mpr ih')]

theorem prod_Icc_one {M : Type*} [CommMonoid M] (H : ℕ) (f : ℕ → M) :
    ∏ j ∈ Icc 1 H, f j = ∏ j ∈ range H, f (j + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

theorem maxDisc_nonneg (H : ℕ) (Q Q' : List α → ℝ) (j : ℕ) : 0 ≤ maxDisc H Q Q' j :=
  Real.sSup_nonneg (fun t ⟨u, _, _, _, ht⟩ => ht ▸ tvA_nonneg _ _)

theorem maxDisc_le_one (H : ℕ) {Q Q' : List α → ℝ} (hQ : ∀ w, 0 ≤ Q w) (hQ' : ∀ w, 0 ≤ Q' w)
    {j : ℕ} (hj : j ≤ H) : maxDisc H Q Q' j ≤ 1 :=
  Real.sSup_le (fun t ⟨u, hu, hp, hp', ht⟩ => ht ▸ Dstep_le_one H hQ hQ' u (by omega) hp hp')
    zero_le_one

theorem Dstep_le_maxDisc (H : ℕ) {Q Q' : List α → ℝ} (hQ : ∀ w, 0 ≤ Q w) (hQ' : ∀ w, 0 ≤ Q' w)
    (u : List α) (hu : u.length < H) (hp : 0 < pmass H Q u) (hp' : 0 < pmass H Q' u) :
    Dstep H Q Q' u ≤ maxDisc H Q Q' (u.length + 1) := by
  refine le_csSup ⟨1, ?_⟩ ⟨u, rfl, hp, hp', rfl⟩
  rintro t ⟨v, hv, hpv, hpv', rfl⟩
  exact Dstep_le_one H hQ hQ' v (by omega) hpv hpv'

theorem contrast_root (n : ℕ) (hn : 1 ≤ n) {M d : ℝ} (hM1 : M ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h : d ≤ 1 - (1 - M) ^ n) :
    1 - (1 - d) ^ ((1 : ℝ) / n) ≤ M ∧ d / n ≤ 1 - (1 - d) ^ ((1 : ℝ) / n) := by
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 - M) ^ n ≤ 1 - d := by linarith
  have h2 : 1 - M ≤ (1 - d) ^ ((1 : ℝ) / n) := by
    calc 1 - M = ((1 - M) ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hn0).symm
      _ ≤ (1 - d) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (by linarith) n) h1 (inv_nonneg.mpr hnpos.le)
      _ = (1 - d) ^ ((1 : ℝ) / n) := by rw [one_div]
  have h3 : (1 - d) ^ ((1 : ℝ) / n) ≤ 1 - d / n := by
    have hb := rpow_one_add_le_one_add_mul_self (s := -d) (by linarith) (p := (1 : ℝ) / n)
      (by positivity) (by rw [div_le_one hnpos]; exact_mod_cast hn)
    have e : (1 : ℝ) + -d = 1 - d := by ring
    have e2 : (1 : ℝ) / n * -d = -(d / n) := by ring
    rw [e, e2] at hb
    linarith
  exact ⟨by linarith, by linarith⟩

/-- The three items of Lemma 193 (the numbered statement is `late_contrast_lemma`). -/
theorem late_contrast_aux (H : ℕ) (hH : 1 ≤ H) (Q Q' : List α → ℝ)
    (hQ : ∀ w, 0 ≤ Q w) (hQ' : ∀ w, 0 ≤ Q' w) (h1 : wsum H Q = 1) (h1' : wsum H Q' = 1) :
    -- 1. the chain of inequalities
    (tvW H Q Q' ≤ 1 - ∏ j ∈ Icc 1 H, (1 - maxDisc H Q Q' j) ∧
      1 - ∏ j ∈ Icc 1 H, (1 - maxDisc H Q Q' j) ≤ ∑ j ∈ Icc 1 H, maxDisc H Q Q' j ∧
      ∑ j ∈ Icc 1 H, maxDisc H Q Q' j ≤
        H * (Icc 1 H).sup' (Finset.nonempty_Icc.mpr hH) (maxDisc H Q Q')) ∧
    -- 2. a common reachable history with a large discrepancy
    (∀ d : ℝ, 0 ≤ d → d ≤ tvW H Q Q' →
      ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ j ≤ H ∧ u.length = j - 1 ∧ 0 < pmass H Q u ∧
        0 < pmass H Q' u ∧ 1 - (1 - d) ^ ((1 : ℝ) / H) ≤ Dstep H Q Q' u ∧
        d / H ≤ 1 - (1 - d) ^ ((1 : ℝ) / H)) ∧
    -- 3. the first conditional laws coincide
    (cond1 H Q [] = cond1 H Q' [] → 2 ≤ H → ∀ d : ℝ, 0 ≤ d → d ≤ tvW H Q Q' →
      ∃ (j : ℕ) (u : List α), 2 ≤ j ∧ j ≤ H ∧ u.length = j - 1 ∧ 0 < pmass H Q u ∧
        0 < pmass H Q' u ∧ 1 - (1 - d) ^ ((1 : ℝ) / ((H : ℝ) - 1)) ≤ Dstep H Q Q' u ∧
        d / ((H : ℝ) - 1) ≤ 1 - (1 - d) ^ ((1 : ℝ) / ((H : ℝ) - 1))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [prod_Icc_one]
    exact late_contrast_mult H Q Q' hQ hQ' h1 h1' (fun j => maxDisc H Q Q' (j + 1))
      (fun j hj => ⟨maxDisc_nonneg _ _ _ _, maxDisc_le_one H hQ hQ' (by omega)⟩)
      (fun u hu hp hp' => Dstep_le_maxDisc H hQ hQ' u hu hp hp')
  · exact one_sub_prod_le_sum _ _ (fun j _ => maxDisc_nonneg _ _ _ _)
      (fun j hj => maxDisc_le_one H hQ hQ' (Finset.mem_Icc.mp hj).2)
  · calc ∑ j ∈ Icc 1 H, maxDisc H Q Q' j
        ≤ (Icc 1 H).card • (Icc 1 H).sup' (Finset.nonempty_Icc.mpr hH) (maxDisc H Q Q') :=
          Finset.sum_le_card_nsmul _ _ _
            (fun j hj => Finset.le_sup' (maxDisc H Q Q') hj)
      _ = H * (Icc 1 H).sup' (Finset.nonempty_Icc.mpr hH) (maxDisc H Q Q') := by
          rw [nsmul_eq_mul, Nat.card_Icc]
          simp
  · intro d hd0 hd
    set U : Set (List α) := {u | u.length < H ∧ 0 < pmass H Q u ∧ 0 < pmass H Q' u} with hU
    have hUfin : U.Finite := (List.finite_length_lt α H).subset (fun u hu => hu.1)
    have hnil : 0 < pmass H Q [] := by rw [pmass_nil, h1]; norm_num
    have hnil' : 0 < pmass H Q' [] := by rw [pmass_nil, h1']; norm_num
    have hUne : U.Nonempty := ⟨[], by simp only [List.length_nil]; omega, hnil, hnil'⟩
    obtain ⟨u0, hu0, hmax⟩ := Set.exists_max_image U (Dstep H Q Q') hUfin hUne
    have hM0 : 0 ≤ Dstep H Q Q' u0 := tvA_nonneg _ _
    have hM1 : Dstep H Q Q' u0 ≤ 1 := Dstep_le_one H hQ hQ' u0 hu0.1 hu0.2.1 hu0.2.2
    have hbound := late_contrast_mult H Q Q' hQ hQ' h1 h1' (fun _ => Dstep H Q Q' u0)
      (fun j _ => ⟨hM0, hM1⟩) (fun u hu hp hp' => hmax u ⟨hu, hp, hp'⟩)
    rw [Finset.prod_const, Finset.card_range] at hbound
    have hpow : 0 ≤ (1 - Dstep H Q Q' u0) ^ H := pow_nonneg (by linarith) H
    have hd1 : d ≤ 1 := by linarith
    obtain ⟨hr1, hr2⟩ := contrast_root H hH hM1 hd0 hd1 (hd.trans hbound)
    refine ⟨u0.length + 1, u0, by omega, by have := hu0.1; omega, by omega, hu0.2.1, hu0.2.2,
      hr1, hr2⟩
  · intro hfirst hH2 d hd0 hd
    obtain ⟨K, rfl⟩ : ∃ K, H = K + 1 := ⟨H - 1, by omega⟩
    have hK1 : 1 ≤ K := by omega
    have hcast : ((K + 1 : ℕ) : ℝ) - 1 = (K : ℝ) := by push_cast; ring
    rw [hcast]
    -- a first symbol of positive mass under both laws
    obtain ⟨a, ha, ha'⟩ : ∃ a : α, 0 < pmass (K + 1) Q [a] ∧ 0 < pmass (K + 1) Q' [a] := by
      have hsum := sum_pmass_succ (K + 1) Q [] (by simp)
      simp only [List.nil_append, pmass_nil, h1] at hsum
      have heq : ∀ a, pmass (K + 1) Q [a] = pmass (K + 1) Q' [a] := by
        intro a
        have := congrFun hfirst a
        simp only [cond1, List.nil_append, pmass_nil, h1, h1', div_one] at this
        exact this
      by_contra hcon
      push_neg at hcon
      have hle : ∀ a, pmass (K + 1) Q [a] ≤ 0 := fun a => by
        by_contra hpos
        push_neg at hpos
        have := hcon a hpos
        rw [← heq a] at this
        linarith
      have := Finset.sum_nonpos (s := (univ : Finset α)) (fun a _ => hle a)
      linarith
    set U : Set (List α) :=
      {u | 1 ≤ u.length ∧ u.length < K + 1 ∧ 0 < pmass (K + 1) Q u ∧ 0 < pmass (K + 1) Q' u}
      with hU
    have hUfin : U.Finite := (List.finite_length_lt α (K + 1)).subset (fun u hu => hu.2.1)
    have hUne : U.Nonempty :=
      ⟨[a], by simp only [List.length_singleton]; omega, by simp only [List.length_singleton]; omega,
        ha, ha'⟩
    obtain ⟨u0, hu0, hmax⟩ := Set.exists_max_image U (Dstep (K + 1) Q Q') hUfin hUne
    have hM0 : 0 ≤ Dstep (K + 1) Q Q' u0 := tvA_nonneg _ _
    have hM1 : Dstep (K + 1) Q Q' u0 ≤ 1 :=
      Dstep_le_one (K + 1) hQ hQ' u0 hu0.2.1 hu0.2.2.1 hu0.2.2.2
    have hbound := late_contrast_mult (K + 1) Q Q' hQ hQ' h1 h1'
      (fun j => if j = 0 then 0 else Dstep (K + 1) Q Q' u0)
      (fun j _ => by
        show 0 ≤ (if j = 0 then (0 : ℝ) else Dstep (K + 1) Q Q' u0) ∧
          (if j = 0 then (0 : ℝ) else Dstep (K + 1) Q Q' u0) ≤ 1
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨hM0, hM1⟩)
      (fun u hu hp hp' => by
        show Dstep (K + 1) Q Q' u ≤ if u.length = 0 then 0 else Dstep (K + 1) Q Q' u0
        split_ifs with hj
        · have hu0 : u = [] := List.length_eq_zero_iff.mp hj
          subst hu0
          simp [Dstep, tvA, hfirst]
        · exact hmax u ⟨Nat.one_le_iff_ne_zero.mpr hj, hu, hp, hp'⟩)
    have hprod : ∏ j ∈ range (K + 1), (1 - (if j = 0 then (0 : ℝ) else Dstep (K + 1) Q Q' u0)) =
        (1 - Dstep (K + 1) Q Q' u0) ^ K := by
      rw [Finset.prod_range_succ']
      simp
    rw [hprod] at hbound
    have hpow : 0 ≤ (1 - Dstep (K + 1) Q Q' u0) ^ K := pow_nonneg (by linarith) K
    have hd1 : d ≤ 1 := by linarith
    obtain ⟨hr1, hr2⟩ := contrast_root K hK1 hM1 hd0 hd1 (hd.trans hbound)
    refine ⟨u0.length + 1, u0, by have := hu0.1; omega, by have := hu0.2.1; omega, by omega,
      hu0.2.2.1, hu0.2.2.2, hr1, hr2⟩

end LateContrastLemmas

end

end LTIntRelease.LTInt.Ch2
