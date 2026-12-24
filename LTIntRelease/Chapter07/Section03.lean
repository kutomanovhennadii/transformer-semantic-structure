/- Chapter 7, Section 7.3 of the paper: "Complete live boundary and finite trials of proper groups". The
statements in the order of the paper.

Definitions 702 and 704 are `P06.mix`, `P06.Proper`, `P06.Row`, `P06.Covers`, `P06.Works` and `P06.Witness` in
`Chapter07/Core/Localization.lean`: a row is `r = (b, a, v, t)`, that is, the context, the donor, the recipient and
the target; the continuation `F b` returns `none` on an inadmissible input. Definition 705 lists the preconditions
of the experiment; the statements take from them only what their proofs use. -/
import LTIntRelease.Chapter07.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section
universe u v w z

/-! ### Theorem 706. Exact selection under arbitrary compatibilities -/

/-- Theorem 706 (Exact selection under arbitrary compatibilities).

`differences r.donor r.recipient` is `D_r`. The first part is the criterion of a witness, the second one is the
equivalent form of the condition on one forbidden row. -/
theorem exact_selection {I : Type u} [Fintype I] [DecidableEq I] {V : I → Type v} {B : Type w} {T : Type z}
    (F : B → (∀ i, V i) → Option T) (rows : Set (Row I V B T)) (Δ C : Set (Finset I)) (g : Finset I) :
    (Witness F rows Δ C g ↔
      (∀ d ∈ Δ, (g ∩ d).Nonempty) ∧
      (∀ r ∈ rows, ∀ H : Finset I, H ⊆ differences r.donor r.recipient →
        F r.context (mix H r.donor r.recipient) ≠ some r.target → g ∩ differences r.donor r.recipient ≠ H) ∧
      g ∈ C ∧ 0 < g.card ∧ g.card < Fintype.card I) ∧
    ∀ r ∈ rows, ∀ H : Finset I, H ⊆ differences r.donor r.recipient →
      (g ∩ differences r.donor r.recipient ≠ H ↔
        (∃ i ∈ H, i ∉ g) ∨ ∃ i ∈ differences r.donor r.recipient \ H, i ∈ g) := by
  have hcov : Covers Δ g ↔ ∀ d ∈ Δ, (g ∩ d).Nonempty :=
    forall₂_congr fun d _ => ⟨fun ⟨i, hi, hg⟩ => ⟨i, mem_inter.2 ⟨hg, hi⟩⟩,
      fun ⟨i, hi⟩ => ⟨i, (mem_inter.1 hi).2, (mem_inter.1 hi).1⟩⟩
  have hprop : Proper g ↔ 0 < g.card ∧ g.card < Fintype.card I := by
    refine and_congr card_pos.symm ⟨fun h => ?_, fun h e => ?_⟩
    · exact lt_of_le_of_ne (card_le_univ g) fun e => h ((card_eq_iff_eq_univ g).1 e)
    · rw [e, card_univ] at h
      exact lt_irrefl _ h
  refine ⟨?_, fun r _ H hH => ?_⟩
  · rw [n4_witness_exact, hcov, hprop]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h3, h4, h2, h1⟩
    · rintro ⟨h3, h4, h2, h1⟩
      exact ⟨h1, h2, h3, h4⟩
  · refine (forbidden_clause_iff hH).trans (or_congr Iff.rfl (exists_congr fun i => ?_))
    rw [mem_sdiff, and_assoc]

/-! ### Theorem 708. Consistent overlapping mixing -/

/-- Theorem 708 (Consistent overlapping mixing).

A configuration `x` assigns a value to every variable; `A v` is the domain of the dependencies of the port `v`, and
`G v` computes the port from this domain and from the common data `b`, so that `Z_v(x) = G_v(x|_{A_v}, b)`. `U j` are
the groups of the ports, `y j` is the natural donor of the group `j` (the group of the recipient is one of them, its
donor is the recipient itself), `z` is the assembled state: each port takes its value from the donor of a group that
contains it. The first part: at a common port the donors agree, so that the port is changed consistently. The second
part: the assembled state is the complete state of the natural configuration `x'`, and every continuation gives on
it the natural result. -/
theorem consistent_overlapping_mixing {Var : Type u} {W : Var → Type v} {Port : Type u} {S : Port → Type v}
    {Common : Type w} {Label : Type z} {J : Type u} (mass : (∀ i, W i) → ℝ) (label : (∀ i, W i) → Label)
    (A : Port → Set Var) (G : ∀ v, (∀ i : A v, W i) → Common → S v) (b : Common)
    (U : J → Set Port) (hU : ∀ v, ∃ j, v ∈ U j) (y : J → ∀ i, W i) (hy : ∀ j, 0 < mass (y j))
    (D : J → Set Var) (hD : ∀ j, ∀ v ∈ U j, A v ⊆ D j)
    (hcons : ∀ j l, ∀ i ∈ D j ∩ D l, y j i = y l i)
    (state : ∀ v, S v) (hstate : ∀ v, ∃ j, v ∈ U j ∧ state v = G v (fun i => y j i) b) (s : Label) :
    (∀ j l, ∀ v ∈ U j ∩ U l, G v (fun i => y j i) b = G v (fun i => y l i) b) ∧
    ∀ x' : ∀ i, W i, 0 < mass x' → label x' = s → (∀ j, ∀ i ∈ D j, x' i = y j i) →
      state = (fun v => G v (fun i => x' i) b) ∧
      ∀ {Y : Type z} (continuation : (∀ v, S v) → Option Y),
        continuation state = continuation fun v => G v (fun i => x' i) b := by
  have _ := hU
  have _ := hy
  refine ⟨fun j l v hv => ?_, fun x' _ _ hx => ?_⟩
  · exact congrArg (G v · b) (funext fun i => hcons j l i ⟨hD j v hv.1 i.2, hD l v hv.2 i.2⟩)
  · have h : state = fun v => G v (fun i => x' i) b := funext fun v => by
      obtain ⟨j, hj, e⟩ := hstate v
      rw [e]
      exact congrArg (G v · b) (funext fun i => (hx j i (hD j v hj i.2)).symm)
    exact ⟨h, fun K => congrArg K h⟩

/-! ### Proposition 709. Probabilistic natural closure -/

/-- `D = E_ν ‖Q - P‖²`: the mean squared error of the responses `Q u z` against the target signatures `P u`; `u` is
the label together with the recipient, `z` is the complete state. -/
def meanError {U : Type u} {Z : Type v} [Fintype U] [Fintype Z] {E : Type w} [NormedAddCommGroup E]
    (ν : U → Z → ℝ) (Q : U → Z → E) (P : U → E) : ℝ :=
  ∑ u, ∑ z, ν u z * ‖Q u z - P u‖ ^ 2

/-- The mean conditional total variation of the complete states for the common marginal `m` of the labels and of the
recipients. -/
def conditionalVariation {U : Type u} {Z : Type v} [Fintype U] [Fintype Z] (m : U → ℝ) (ν ν' : U → Z → ℝ) : ℝ :=
  ∑ u, m u * P04.totalVariation (fun z => ν u z / m u) fun z => ν' u z / m u

open Classical in
/-- Proposition 709 (Probabilistic natural closure).

`νM` and `νN` are the masses of the pairs (label and recipient `u`, complete state `z`). In item 1 the second
inequality concerns an observable law: `Q u z` and `P u` are observations of the laws `q u z` and `p u`, whose
distance does not exceed the sum norm, and `L_N` is the natural risk. In item 2 the coupling is conditional: it joins
the states with the same `u`; it is maximal, that is, no conditional coupling has a smaller mass of unequal states.
In item 3 `loss` is the normalized loss. -/
theorem probabilistic_natural_closure {U : Type u} {Z : Type v} [Fintype U] [Fintype Z] {E : Type w}
    [NormedAddCommGroup E] (Q : U → Z → E) (P : U → E) (νM νN νN' : U → Z → ℝ) (hM : ∀ u z, 0 ≤ νM u z)
    (hN : ∀ u z, 0 ≤ νN u z) (hN' : ∀ u z, 0 ≤ νN' u z) {c : ℝ} (hc : 0 ≤ c) :
    -- 1. domination by the natural measure
    ((∀ u z, νM u z ≤ c * νN u z) → meanError νM Q P ≤ c * meanError νN Q P ∧
      ∀ {O : Type z} [Fintype O] (p : U → O → ℝ) (q : U → Z → O → ℝ), (∀ u o, 0 ≤ p u o) →
        (∀ u z o, 0 < q u z o) → (∀ u, ∑ o, p u o = 1) → (∀ u z, ∑ o, q u z o = 1) →
        (∀ u z, ‖Q u z - P u‖ ≤ ∑ o, |q u z o - p u o|) →
        c * meanError νN Q P ≤ 2 * c * ∑ u, ∑ z, νN u z * P04.finiteKL (p u) (q u z)) ∧
    -- 2. and 3. a common marginal of the labels and of the recipients
    ∀ m : U → ℝ, (∀ u, 0 < m u) → (∀ u, ∑ z, νM u z = m u) → (∀ u, ∑ z, νN' u z = m u) →
      (∀ u z, νN' u z ≤ c * νN u z) →
      (∃ κ : ∀ u, P05.FiniteCoupling (νM u) (νN' u),
        (∑ u, ∑ z, ∑ z', if z = z' then 0 else (κ u).mass z z') = conditionalVariation m νM νN' ∧
        (∀ κ' : ∀ u, P05.FiniteCoupling (νM u) (νN' u), (∑ u, ∑ z, ∑ z', if z = z' then 0 else (κ u).mass z z') ≤
          ∑ u, ∑ z, ∑ z', if z = z' then 0 else (κ' u).mass z z') ∧
        ∀ dQ : ℝ, (∀ u z z', ‖Q u z - Q u z'‖ ≤ dQ) →
          ∑ u, ∑ z, ∑ z', (κ u).mass z z' * ‖Q u z - Q u z'‖ ^ 2 ≤ dQ ^ 2 * conditionalVariation m νM νN') ∧
      ∀ loss : U → Z → ℝ, (∀ u z, 0 ≤ loss u z ∧ loss u z ≤ 1) →
        ∑ u, ∑ z, νM u z * loss u z ≤ c * ∑ u, ∑ z, νN u z * loss u z + conditionalVariation m νM νN' := by
  refine ⟨fun hdom => ⟨?_, ?_⟩, ?_⟩
  · unfold meanError
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom u z) (sq_nonneg _)
  · intro O _ p q hp hq hp1 hq1 hobs
    rw [mul_comm 2 c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    unfold meanError
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) (hobs u z) 2).trans
      (law_distance_le (hp u) (hq u z) (hp1 u) (hq1 u z))
    calc νN u z * ‖Q u z - P u‖ ^ 2 ≤ νN u z * (2 * P04.finiteKL (p u) (q u z)) :=
          mul_le_mul_of_nonneg_left h1 (hN u z)
      _ = _ := by ring
  · intro m hm hM1 hN1 hdom
    have hTV : ∀ u, m u * P04.totalVariation (fun z => νM u z / m u) (fun z => νN' u z / m u) =
        (∑ z, |νM u z - νN' u z|) / 2 := fun u => by
      unfold P04.totalVariation
      have e : ∀ z, |νM u z / m u - νN' u z / m u| = |νM u z - νN' u z| / m u := fun z => by
        rw [← sub_div, abs_div, abs_of_pos (hm u)]
      rw [sum_congr rfl fun z _ => e z, ← sum_div]
      have := (hm u).ne'
      field_simp
      ring
    have hδ : conditionalVariation m νM νN' = ∑ u, (∑ z, |νM u z - νN' u z|) / 2 :=
      sum_congr rfl fun u _ => hTV u
    have heq : ∀ u, ∑ z, νM u z = ∑ z, νN' u z := fun u => (hM1 u).trans (hN1 u).symm
    refine ⟨?_, ?_⟩
    · choose κ hκ using fun u => (maximal_coupling (hM u) (hN' u) (heq u)).1
      have hκδ : (∑ u, ∑ z, ∑ z', if z = z' then 0 else (κ u).mass z z') = conditionalVariation m νM νN' := by
        rw [hδ]
        exact sum_congr rfl fun u _ => hκ u
      refine ⟨κ, hκδ, fun κ' => ?_, fun dQ hdQ => ?_⟩
      · rw [hκδ, hδ]
        exact sum_le_sum fun u _ => (maximal_coupling (hM u) (hN' u) (heq u)).2 (κ' u)
      · rw [← hκδ, mul_sum]
        refine sum_le_sum fun u _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun z' _ => ?_
        by_cases hz : z = z'
        · rw [if_pos hz, hz, sub_self, norm_zero, mul_zero]
          norm_num
        · rw [if_neg hz, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hdQ u z z') 2) ((κ u).nonneg z z')
    · intro loss hl
      have h1 : ∀ u, ∑ z, νM u z * loss u z ≤
          c * ∑ z, νN u z * loss u z + (∑ z, |νM u z - νN' u z|) / 2 := fun u => by
        rw [← half_mass (heq u), mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        have h2 := hdom u z
        have h3 : min (νM u z) (νN' u z) ≤ c * νN u z := (min_le_right _ _).trans h2
        have h4 : 0 ≤ νM u z - min (νM u z) (νN' u z) := sub_nonneg.2 (min_le_left _ _)
        have h5 := mul_le_mul_of_nonneg_right h3 (hl u z).1
        have h6 := mul_le_mul_of_nonneg_left (hl u z).2 h4
        nlinarith
      rw [hδ, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun u _ => h1 u

/-! ### Proposition 711. Finite certificate of a mandatory profile -/

/-- Proposition 711 (Finite certificate of a mandatory profile).

`N r` is the set of the natural complete states of the row `r`; `L_{r,n} = {i : n_i ≠ v_i}` and
`U_{r,n} = {i : n_i ≠ a_i}`. Item 2 describes the family of the groups with a natural witness on each mandatory row;
the last part: if the answers on the natural states are the targets, a proper group of this family is a witness. -/
theorem finite_certificate {I : Type u} [Fintype I] [DecidableEq I] {V : I → Type v} {B : Type w} {T : Type z}
    (rows : Set (Row I V B T)) (Δ C : Set (Finset I)) (N : Row I V B T → Set (∀ i, V i)) :
    -- 1. the interval of the groups that give one natural state
    (∀ r ∈ rows, ∀ n ∈ N r, ∀ g : Finset I, mix g r.donor r.recipient = n ↔
      differences n r.recipient ⊆ g ∧ g ⊆ univ \ differences n r.donor) ∧
    -- 2. the family of the groups with natural witnesses
    ({g | g ∈ C ∧ (∀ d ∈ Δ, (g ∩ d).Nonempty) ∧ ∀ r ∈ rows, ∃ n ∈ N r, mix g r.donor r.recipient = n} =
      C ∩ (⋂ d ∈ Δ, {g | (g ∩ d).Nonempty}) ∩
        ⋂ r ∈ rows, ⋃ n ∈ N r, {g | differences n r.recipient ⊆ g ∧ g ⊆ univ \ differences n r.donor}) ∧
    ∀ F : B → (∀ i, V i) → Option T, (∀ r ∈ rows, ∀ n ∈ N r, F r.context n = some r.target) →
      ∀ g ∈ C, (∀ d ∈ Δ, (g ∩ d).Nonempty) → (∀ r ∈ rows, ∃ n ∈ N r, mix g r.donor r.recipient = n) →
        0 < g.card → g.card < Fintype.card I → Witness F rows Δ C g := by
  have h1 : ∀ (r : Row I V B T) (n : ∀ i, V i) (g : Finset I), mix g r.donor r.recipient = n ↔
      differences n r.recipient ⊆ g ∧ g ⊆ univ \ differences n r.donor := by
    intro r n g
    constructor
    · rintro rfl
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_contra hg
        refine (mem_differences _ _ _).1 hi ?_
        show (if i ∈ g then _ else _) = _
        rw [if_neg hg]
      · refine mem_sdiff.2 ⟨mem_univ i, fun h => (mem_differences _ _ _).1 h ?_⟩
        show (if i ∈ g then _ else _) = _
        rw [if_pos hi]
    · rintro ⟨hL, hR⟩
      funext i
      show (if i ∈ g then _ else _) = _
      by_cases hg : i ∈ g
      · rw [if_pos hg]
        by_contra hne
        exact (mem_sdiff.1 (hR hg)).2 ((mem_differences _ _ _).2 fun e => hne e.symm)
      · rw [if_neg hg]
        by_contra hne
        exact hg (hL ((mem_differences _ _ _).2 fun e => hne e.symm))
  refine ⟨fun r _ n _ g => h1 r n g, ?_, ?_⟩
  · ext g
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, and_assoc, exists_prop, h1]
  · intro F hF g hC hΔ hN h0 h2
    refine ⟨⟨card_pos.1 h0, fun e => ?_⟩, hC, fun d hd => ?_, fun r hr => ?_⟩
    · rw [e, card_univ] at h2
      exact lt_irrefl _ h2
    · obtain ⟨i, hi⟩ := hΔ d hd
      exact ⟨i, (mem_inter.1 hi).2, (mem_inter.1 hi).1⟩
    · obtain ⟨n, hn, e⟩ := hN r hr
      rw [e]
      exact hF r hr n hn

end
end LTIntRelease.LTInt.Ch7
