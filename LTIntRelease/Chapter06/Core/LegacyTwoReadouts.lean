/- Formation and reuse of semantic structures.
Related numbered paper statements: 385. -/
import LTIntRelease.Chapter06.Core.LegacyFixedMinors

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {P U : Type} [Fintype P] [Fintype U] {d r o : ℕ}

/- Paper statement 385 (partial). -/
theorem semantic_signed_readouts
    (a b : Fin d) (out : Fin r ↪ Fin d) (report : Fin o ↪ Fin d)
    (eps : ℝ) (he : 0 < eps) (x : P → V d) (z : P → V r)
    (u : U → P) (hu : Function.Injective u) (T : P → V o) (Δ : U → V o)
    (ha : ∀ p, x p a = 1) (hb : Function.Injective (fun p => x p b))
    (hr : ∀ p k, x p (report k) = 0)
    (hfree : ∀ j, a ≠ out j ∧ b ≠ out j ∧ ∀ k, report k ≠ out j)
    (hzero : ∀ j, z (u j) = 0 → Δ j = 0) :
    ∀ σ : ℝ, ∃ t : ℝ, ∃ F, 0 < t ∧ semanticGated a (Fintype.card P + Fintype.card U) F ∧
      let R := fun v => t⁻¹ • semanticSelect report
        (semanticNorm eps he (semanticUpdate eps he F v))
      (∀ p, R (semanticNode out (x p) (z p)) = T p) ∧
      (∀ j, R (semanticNode out (x (u j)) 0) = T (u j) + σ • Δ j) := by
  intro σ
  let π : P ⊕ U → P := Sum.elim id u
  let val : P ⊕ U → V r := Sum.elim z (fun _ => 0)
  let X := fun i => semanticNode out (x (π i)) (val i)
  let Y : P ⊕ U → V o := Sum.elim T (fun j => T (u j) + σ • Δ j)
  have anc : ∀ i, X i a = 1 := by
    intro i
    simp [X,semanticNode,ha,semantic_insert_off out _ a (fun j => (hfree j).1)]
  have fresh : ∀ i k, X i (report k) = 0 := by
    intro i k
    simp [X,semanticNode,hr,semantic_insert_off out _ (report k) (fun j => (hfree j).2.2 k)]
  have agree : ∀ i j, X i = X j → Y i = Y j := by
    intro i j hij
    obtain ⟨hp,hz⟩ := (semantic_node_equal x b out (fun k => (hfree k).2.1)
      hb (π i) (π j) (val i) (val j)).mp hij
    cases i <;> cases j <;> simp only [π,val,Y,Sum.elim_inl,Sum.elim_inr,id_eq] at hp hz ⊢
    · rw [hp]
    · rw [hp] at hz ⊢; simp [hzero _ hz]
    · rw [← hp] at hz ⊢; simp [hzero _ hz.symm]
    · rw [hu hp]
  obtain ⟨t,F,ht,hF,hfit,_⟩ := semantic_vector_register a report eps he X Y anc fresh agree
  have h : ∀ i, t⁻¹ • semanticSelect report
      (semanticNorm eps he (semanticUpdate eps he F (X i))) = Y i :=
    fun i => by rw [hfit,inv_smul_smul₀ ht.ne']
  exact ⟨t,F,ht,by simpa using hF,fun p => h (.inl p),fun j => h (.inr j)⟩

/- Paper statement 385 (partial). -/
theorem semantic_indicator_differential [DecidableEq P]
    (t : ℝ) (ht : 0 < t) (B : P → P → ℝ)
    (hB : ∀ p j, B p j = if p = j then t else 0)
    (W D : P → V o) :
    ∃ A : P → V o, ∀ p k, HasDerivAt
      (fun u : ℝ => ∑ j, B p j * (W j k + u * A j k)) (D p k) 0 := by
  refine ⟨fun j k => D j k / t,fun p k => ?_⟩
  have eq : (fun u : ℝ => ∑ j, B p j * (W j k + u * (D j k / t))) =
      fun u => t*W p k + u * D p k := by
    funext u
    simp [hB,ite_mul]
    field_simp [ht.ne']
    ring
  rw [eq]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D p k)).const_add (t*W p k))

/- Paper statement 385 (partial). -/
theorem semantic_open_rank_sign {E : Type} [TopologicalSpace E]
    (U : Set E) (ho : IsOpen U) (w : E) (hw : w ∈ U)
    (m a j : E → ℝ) (hm : ContinuousAt m w) (ha : ContinuousAt a w)
    (hj : ContinuousAt j w) (hM : m w ≠ 0) (hA : 0 < a w)
    (σ : ℝ) (hJ : 0 < σ * j w) :
    ∃ W : Set E, IsOpen W ∧ w ∈ W ∧ W ⊆ U ∧
      ∀ x ∈ W, m x ≠ 0 ∧ 0 < a x ∧ σ * j w / 2 < σ * j x := by
  have hn : {x | m x ≠ 0} ∈ nhds w :=
    hm.eventually_ne hM
  have hpos : {x | 0 < a x} ∈ nhds w := ha (isOpen_Ioi.mem_nhds hA)
  have hs : {x | σ * j w / 2 < σ * j x} ∈ nhds w :=
    (continuousAt_const.mul hj) (isOpen_Ioi.mem_nhds (half_lt_self hJ))
  obtain ⟨W,hW,hWo,hwW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (ho.mem_nhds hw) (Filter.inter_mem hn (Filter.inter_mem hpos hs)))
  exact ⟨W,hWo,hwW,fun _ h => (hW h).1,fun _ h => (hW h).2⟩

end

end LTIntRelease.LTInt.P05

