/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Trace

namespace LTIntRelease.Literature
open scoped BigOperators
open LTIntRelease

-- General machinery, not an axiom of existence of a transformer.
theorem weighted_constant {I : Type} (s : Finset I) (z : I → ℝ)
    (hs : s.Nonempty) (v : ℝ) :
    (∑ j ∈ s, weight s z j * v) = v := by
  rw [← Finset.sum_mul, weight_sum s z hs, one_mul]

-- LT-07 A.2/A.3: arbitrary positional scores, but identical values.
noncomputable def normalizedValues {I : Type} {d : Nat}
    (s : I → Finset I) (z : I → I → ℝ) (v : I → Vec d)
    (i : I) : Vec d :=
  fun k => ∑ j ∈ s i, weight (s i) (z i) j * v j k

theorem constant_values {I : Type} {d : Nat}
    (s : I → Finset I) (z : I → I → ℝ)
    (hs : ∀ i, (s i).Nonempty) (v : Vec d) (i : I) :
    normalizedValues s z (fun _ => v) i = v := by
  funext k
  exact weighted_constant (s i) (z i) (hs i) (v k)

theorem clock_endpoint_bound (a b c e : ℝ)
    (ha : |b-a| ≤ e) (hc : |b-c| ≤ e) :
    (c-a)/2 ≤ e := by
  have h₁ := (abs_le.mp ha).2
  have h₂ := (abs_le.mp hc).1
  linarith

-- LT-03 A.1: exact decomposition admitting a pointwise
-- lower bound of the denominator instead of a false ratio of L²-norms.
theorem ratio_difference (a b c d : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    b/a - d/c = (b-d)/a + d*(c-a)/(a*c) := by
  field_simp [ha, hc] <;> ring

-- Squares of both sides of the putative inequality
-- for a two-point space with counting measure:
-- a=a_N=(3,4), b=(3,0), b_N=(0,0).
theorem ratio_l2_counterexample :
    ((3 : ℝ)/3)^2 + ((0 : ℝ)/4)^2 >
      (3^2+0^2 : ℝ)/(3^2+4^2) := by
  norm_num

-- LT-01 B.6: locally corrected formula for conditional
-- on a bounded range; not a full compilation of C-RASP.
noncomputable def gate (p v : ℝ) : ℝ := max 0 (v-p)

noncomputable def select01 (p u v : ℝ) : ℝ :=
  gate (1-p) u + gate p v

theorem select01_zero (u v : ℝ)
    (hu : u ≤ 1) (hv : 0 ≤ v) : select01 0 u v = v := by
  unfold select01 gate
  simp only [sub_zero]
  rw [max_eq_left (show u-1 ≤ 0 by linarith),
      max_eq_right hv, zero_add]

theorem select01_one (u v : ℝ)
    (hu : 0 ≤ u) (hv : v ≤ 1) : select01 1 u v = u := by
  unfold select01 gate
  simp only [sub_self, sub_zero]
  rw [max_eq_right hu,
      max_eq_left (show v-1 ≤ 0 by linarith), add_zero]

theorem printed_gate_counterexample :
    gate 0 1 + gate (-0) 1 ≠ (1 : ℝ) := by
  norm_num [gate]

-- LT-01/LT-06: a finite family of already given hypotheses.
-- Finiteness does not follow from boundedness of the real weights.
theorem finite_identification {P X Y : Type}
    (S : Finset P) (eval : P → X → Y)
    (f : X → Y) (size : X → Nat) :
    ∃ N : Nat, ∀ p ∈ S,
      (∀ x, size x ≤ N → eval p x = f x) →
      ∀ x, eval p x = f x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert p S hp ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases hgood : ∀ x, eval p x = f x
      · refine ⟨N, ?_⟩
        intro q hq hfit
        rcases Finset.mem_insert.mp hq with h | h
        · subst q
          exact hgood
        · exact hN q h hfit
      · push_neg at hgood
        obtain ⟨x, hx⟩ := hgood
        refine ⟨max N (size x), ?_⟩
        intro q hq hfit
        rcases Finset.mem_insert.mp hq with h | h
        · subst q
          exact False.elim (hx (hfit x (le_max_right N (size x))))
        · exact hN q h (fun y hy =>
            hfit y (le_trans hy (le_max_left N (size x))))

-- General passage from vector approximation to exact
-- nearest decoding. Does not assert existence of an approximator.
theorem half_gap_decode {T : Type} {d : Nat}
    (e : T → Vec d) (decode : Vec d → T)
    (w : Vec d) (t : T) (δ : ℝ)
    (hn : Nearest e decode)
    (sep : ∀ u, u ≠ t → δ ≤ euclideanDist (e t) (e u))
    (close : 2 * euclideanDist w (e t) < δ) :
    decode w = t := by
  have hs : euclideanDist (e t) (e t) = 0 := by
    simp [euclideanDist, distSq, normSq, dot]
  apply euclidean_margin T d e decode (e t) w t hn
  intro u hu
  rw [hs, sub_zero]
  exact lt_of_lt_of_le close (sep u hu)

-- S1: exact metric version at an arbitrary reference point.
theorem metric_margin_decode {T X : Type} [MetricSpace X]
    (e : T → X) (decode : X → T) (w₀ w : X) (t : T)
    (hn : ∀ v u, dist v (e (decode v)) ≤ dist v (e u))
    (hgap : ∀ u, u ≠ t → 2 * dist w w₀ <
      dist w₀ (e u) - dist w₀ (e t)) :
    decode w = t := by
  by_contra hwrong
  have h₁ := dist_triangle w w₀ (e t)
  have h₂ := dist_triangle w₀ w (e (decode w))
  rw [dist_comm w₀ w] at h₂
  linarith [hgap (decode w) hwrong, hn w t]

-- S1: a finite set of witnesses for every distinct pair,
-- including the empty family and an empty input type.
theorem finite_distinguish {X Y : Type} (F : Finset (X → Y)) :
    ∃ S : Finset X, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      ∃ x ∈ S, f x ≠ g x := by
  classical
  let pairs := (F.product F).filter (fun p => p.1 ≠ p.2)
  have hw : ∀ p : {p // p ∈ pairs}, ∃ x, p.val.1 x ≠ p.val.2 x := by
    intro p
    have hp := p.property
    change p.val ∈ (F.product F).filter (fun q => q.1 ≠ q.2) at hp
    have hne := (Finset.mem_filter.mp hp).2
    by_contra h
    apply hne
    funext x
    by_contra hx
    exact h ⟨x, hx⟩
  let witness : {p // p ∈ pairs} → X := fun p => Classical.choose (hw p)
  refine ⟨pairs.attach.image witness, ?_⟩
  intro f hf g hg hne
  have hp : (f, g) ∈ pairs := by
    change (f, g) ∈ (F.product F).filter (fun q => q.1 ≠ q.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, hne⟩
  let p : {p // p ∈ pairs} := ⟨(f, g), hp⟩
  refine ⟨witness p, Finset.mem_image.mpr ⟨p, by simp, rfl⟩, ?_⟩
  exact Classical.choose_spec (hw p)

-- A bound for the lengths of these witnesses, not an effective
-- or family-uniform length-complexity bound.
theorem finite_distinguish_length {A Y : Type} (F : Finset (List A → Y)) :
    ∃ S : Finset (List A), ∃ N : Nat,
      (∀ x ∈ S, x.length ≤ N) ∧
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∃ x ∈ S, f x ≠ g x) := by
  classical
  obtain ⟨S, hS⟩ := finite_distinguish F
  have hb : ∀ U : Finset (List A), ∃ N : Nat,
      ∀ x ∈ U, x.length ≤ N := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
        exact ⟨0, by simp⟩
    | @insert a U ha ih =>
        obtain ⟨N, hN⟩ := ih
        refine ⟨max a.length N, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · subst x
          exact le_max_left _ _
        · exact le_trans (hN x h) (le_max_right _ _)
  obtain ⟨N, hN⟩ := hb S
  exact ⟨S, N, hN, hS⟩

end LTIntRelease.Literature
