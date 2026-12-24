/- Helper lemmas of Section 2.14 of the paper: the explicit witness for the sharpness of the
threshold in Lemma 203, item 3, for every `m` in `(0, 1]`. The statements of the paper are in
`Section14.lean`. -/
import LTIntRelease.Chapter02.Section14.Definitions

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section

/-! ### Mixing a law with a point mass

The witness is built for `m = 1` on three outcomes and carried to every `m` in `(0, 1]` by replacing each
law `r` by `m r + (1 - m) δ`, where `δ` is the point mass at the outcome `0`: all distances are multiplied
by `m`. -/

/-- The point mass at the outcome `0` of the three-element outcome set. -/
def pointMass0 : Fin 3 → ℝ := fun o => if o = 0 then 1 else 0

theorem sum_pointMass0 : ∑ o, pointMass0 o = 1 := by
  simp [pointMass0, Fin.sum_univ_three]

theorem pointMass0_nonneg (o : Fin 3) : 0 ≤ pointMass0 o := by
  unfold pointMass0
  split_ifs <;> norm_num

/-- The law `m r + (1 - m) δ`, `δ` the point mass at `0`. -/
def mixLaw (m : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ := fun o => m * r o + (1 - m) * pointMass0 o

theorem tvO_mixLaw {m : ℝ} (hm : 0 ≤ m) (r s : Fin 3 → ℝ) :
    tvO (mixLaw m r) (mixLaw m s) = m * tvO r s := by
  have e : ∀ o, |mixLaw m r o - mixLaw m s o| = m * |r o - s o| := by
    intro o
    unfold mixLaw
    rw [show m * r o + (1 - m) * pointMass0 o - (m * s o + (1 - m) * pointMass0 o) =
      m * (r o - s o) by ring, abs_mul, abs_of_nonneg hm]
  unfold tvO
  simp only [e, ← Finset.mul_sum]
  ring

theorem isLawOn_mixLaw {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) {r : Fin 3 → ℝ} (hr : IsLawOn r) :
    IsLawOn (mixLaw m r) := by
  refine ⟨fun o => ?_, ?_⟩
  · have a1 : 0 ≤ m * r o := mul_nonneg h0 (hr.1 o)
    have a2 : 0 ≤ (1 - m) * pointMass0 o := mul_nonneg (by linarith) (pointMass0_nonneg o)
    unfold mixLaw
    linarith
  · unfold mixLaw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.2, sum_pointMass0]
    ring

/-- The system of laws on three objects and one context, the object `a` having the law `m B a + (1 - m) δ`. -/
def sysOf (m : ℝ) (B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Unit → Fin 3 → ℝ :=
  fun a _ => mixLaw m (B a)

theorem dmax_sysOf {m : ℝ} (hm : 0 ≤ m) (B : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    dmax (sysOf m B) a b = m * tvO (B a) (B b) := by
  rw [dmax_unit]
  exact tvO_mixLaw hm _ _

theorem tv_sysOf {m : ℝ} (hm : 0 ≤ m) (B B' : Fin 3 → Fin 3 → ℝ) (a : Fin 3) (c : Unit) :
    tvO (sysOf m B a c) (sysOf m B' a c) = m * tvO (B a) (B' a) :=
  tvO_mixLaw hm _ _

/-! ### The three systems for `m = 1` -/

/-- The common system `q` for `m = 1`. -/
def sharpQ : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 3 / 4 | 0, 1 => 1 / 4 | 0, 2 => 0
  | 1, 0 => 1 / 4 | 1, 1 => 1 / 2 | 1, 2 => 1 / 4
  | 2, 0 => 0 | 2, 1 => 1 / 4 | 2, 2 => 3 / 4

/-- The system `p` for `m = 1`: the classes are `{0, 1}` and `{2}`. -/
def sharpP : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 0, 2 => 0
  | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- The system `p'` for `m = 1`: the classes are `{0}` and `{1, 2}`. -/
def sharpP' : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 / 2 | 1, 2 => 1 / 2
  | 2, 0 => 0 | 2, 1 => 1 / 2 | 2, 2 => 1 / 2

theorem fin3_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem tvO_fin3 (f g : Fin 3 → ℝ) :
    tvO f g = (|f 0 - g 0| + |f 1 - g 1| + |f 2 - g 2|) / 2 := by
  unfold tvO
  rw [Fin.sum_univ_three]
  ring

theorem isLawOn_sharpQ (a : Fin 3) : IsLawOn (sharpQ a) := by
  refine ⟨fun o => ?_, ?_⟩
  · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases o with rfl | rfl | rfl <;>
      norm_num [sharpQ]
  · rw [Fin.sum_univ_three]
    rcases fin3_cases a with rfl | rfl | rfl <;> norm_num [sharpQ]

theorem isLawOn_sharpP (a : Fin 3) : IsLawOn (sharpP a) := by
  refine ⟨fun o => ?_, ?_⟩
  · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases o with rfl | rfl | rfl <;>
      norm_num [sharpP]
  · rw [Fin.sum_univ_three]
    rcases fin3_cases a with rfl | rfl | rfl <;> norm_num [sharpP]

theorem isLawOn_sharpP' (a : Fin 3) : IsLawOn (sharpP' a) := by
  refine ⟨fun o => ?_, ?_⟩
  · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases o with rfl | rfl | rfl <;>
      norm_num [sharpP']
  · rw [Fin.sum_univ_three]
    rcases fin3_cases a with rfl | rfl | rfl <;> norm_num [sharpP']

theorem tv_sharpQ_sharpP (a : Fin 3) : tvO (sharpQ a) (sharpP a) = 1 / 4 := by
  rw [tvO_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    norm_num [sharpQ, sharpP, abs_of_nonneg, abs_of_nonpos]

theorem tv_sharpQ_sharpP' (a : Fin 3) : tvO (sharpQ a) (sharpP' a) = 1 / 4 := by
  rw [tvO_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;>
    norm_num [sharpQ, sharpP', abs_of_nonneg, abs_of_nonpos]

theorem tv_sharpP_eq (a b : Fin 3) (h : a = 2 ↔ b = 2) : tvO (sharpP a) (sharpP b) = 0 := by
  rw [tvO_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | norm_num [sharpP, abs_of_nonneg, abs_of_nonpos]

theorem tv_sharpP_ne (a b : Fin 3) (h : ¬ (a = 2 ↔ b = 2)) : tvO (sharpP a) (sharpP b) = 1 := by
  rw [tvO_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd (by decide) h
    | norm_num [sharpP, abs_of_nonneg, abs_of_nonpos]

theorem tv_sharpP'_eq (a b : Fin 3) (h : a = 0 ↔ b = 0) : tvO (sharpP' a) (sharpP' b) = 0 := by
  rw [tvO_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | norm_num [sharpP', abs_of_nonneg, abs_of_nonpos]

theorem tv_sharpP'_ne (a b : Fin 3) (h : ¬ (a = 0 ↔ b = 0)) : tvO (sharpP' a) (sharpP' b) = 1 := by
  rw [tvO_fin3]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd (by decide) h
    | norm_num [sharpP', abs_of_nonneg, abs_of_nonpos]

/-- A system whose distance is `0` on the pairs on the same side of the point `k` and `m` on the other
pairs: the equivalence relation, its classes, and the gap. -/
theorem sharp_gap_pack {m : ℝ} (hm0 : 0 < m) (D : Fin 3 → Fin 3 → ℝ) (k : Fin 3)
    (hD0 : ∀ a b, (a = k ↔ b = k) → D a b = 0) (hD1 : ∀ a b, ¬ (a = k ↔ b = k) → D a b = m)
    (hk : ∃ a b : Fin 3, ¬ (a = k ↔ b = k)) :
    Equivalence (fun a b : Fin 3 => (a = k ↔ b = k)) ∧
      (∀ a b : Fin 3, (a = k ↔ b = k) ↔ D a b = 0) ∧
      ((∃ a b : Fin 3, ¬ (a = k ↔ b = k) ∧ D a b = m) ∧
        ∀ a b : Fin 3, ¬ (a = k ↔ b = k) → m ≤ D a b) := by
  refine ⟨⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩, fun a b => ?_, ?_, ?_⟩
  · by_cases h : (a = k ↔ b = k)
    · exact ⟨fun _ => hD0 a b h, fun _ => h⟩
    · exact ⟨fun h' => absurd h' h, fun h' => absurd (by rw [hD1 a b h] at h'; exact h') hm0.ne'⟩
  · obtain ⟨a, b, h⟩ := hk
    exact ⟨a, b, h, hD1 a b h⟩
  · intro a b h
    rw [hD1 a b h]

/-- The sharpness witness of Lemma 203, item 3, for every `m` in `(0, 1]`: the systems `p` and `p'`
with the common gap `m` and different partitions lie at distance at most `m / 4` from one system `q`. -/
theorem sharpness_witness (m : ℝ) (hm0 : 0 < m) (hm : m ≤ 1) :
    ∃ p p' q : Fin 3 → Unit → Fin 3 → ℝ,
      (∀ a c, IsLawOn (p a c)) ∧ (∀ a c, IsLawOn (p' a c)) ∧ (∀ a c, IsLawOn (q a c)) ∧
      (∀ a c, tvO (q a c) (p a c) ≤ m / 4) ∧ (∀ a c, tvO (q a c) (p' a c) ≤ m / 4) ∧
      ∃ r r' : Fin 3 → Fin 3 → Prop, Equivalence r ∧ Equivalence r' ∧
        (∀ a b, r a b ↔ dmax p a b = 0) ∧ (∀ a b, r' a b ↔ dmax p' a b = 0) ∧
        ((∃ a b, ¬ r a b ∧ dmax p a b = m) ∧ ∀ a b, ¬ r a b → m ≤ dmax p a b) ∧
        ((∃ a b, ¬ r' a b ∧ dmax p' a b = m) ∧ ∀ a b, ¬ r' a b → m ≤ dmax p' a b) ∧
        r ≠ r' := by
  have hm' : 0 ≤ m := hm0.le
  have hP := sharp_gap_pack hm0 (dmax (sysOf m sharpP)) 2
    (fun a b h => by rw [dmax_sysOf hm', tv_sharpP_eq a b h, mul_zero])
    (fun a b h => by rw [dmax_sysOf hm', tv_sharpP_ne a b h, mul_one]) ⟨0, 2, by decide⟩
  have hP' := sharp_gap_pack hm0 (dmax (sysOf m sharpP')) 0
    (fun a b h => by rw [dmax_sysOf hm', tv_sharpP'_eq a b h, mul_zero])
    (fun a b h => by rw [dmax_sysOf hm', tv_sharpP'_ne a b h, mul_one]) ⟨0, 1, by decide⟩
  refine ⟨sysOf m sharpP, sysOf m sharpP', sysOf m sharpQ,
    fun a c => isLawOn_mixLaw hm' hm (isLawOn_sharpP a),
    fun a c => isLawOn_mixLaw hm' hm (isLawOn_sharpP' a),
    fun a c => isLawOn_mixLaw hm' hm (isLawOn_sharpQ a), ?_, ?_,
    fun a b : Fin 3 => (a = 2 ↔ b = 2), fun a b : Fin 3 => (a = 0 ↔ b = 0),
    hP.1, hP'.1, hP.2.1, hP'.2.1, hP.2.2, hP'.2.2, ?_⟩
  · intro a c
    rw [tv_sysOf hm', tv_sharpQ_sharpP]
    linarith
  · intro a c
    rw [tv_sysOf hm', tv_sharpQ_sharpP']
    linarith
  · intro h
    have h1 : (fun a b : Fin 3 => (a = 2 ↔ b = 2)) 0 1 := by decide
    have h2 : ¬ (fun a b : Fin 3 => (a = 0 ↔ b = 0)) 0 1 := by decide
    rw [h] at h1
    exact h2 h1

end

end LTIntRelease.LTInt.Ch2
