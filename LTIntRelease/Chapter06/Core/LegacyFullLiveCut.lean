/- Formation and reuse of semantic structures.
Related numbered paper statements: 385. -/
import LTIntRelease.Chapter06.Core.LegacyMarkedPrefix

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

variable {X J T : Type} [Fintype X] {r d : ℕ}

def semanticDelete (μ : X → ℝ) (h : X → V r) (z : X → ℝ) (x : X) : ℝ :=
  z x - ∑ k, h x k * ∑ y, μ y * h y k * z y

/- Paper statement 385 (partial). -/
theorem semantic_one_role [Fintype T] [DecidableEq T] (μ : X → ℝ)
    (h : X → V r) (tok : X → T)
    (ho : ∀ k t, (∑ y, μ y * h y k * (if tok y = t then (1:ℝ) else 0)) = 0)
    (f : T → ℝ) (k : Fin r) : (∑ y, μ y * h y k * f (tok y)) = 0 := by
  calc
    _ = ∑ y, ∑ t, μ y * h y k * (if tok y = t then (1:ℝ) else 0) * f t := by
      simp [mul_ite,ite_mul]
    _ = 0 := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul,ho]; simp

/- Paper statement 385 (partial). -/
theorem semantic_full_deletion (μ : X → ℝ) (h : X → V r)
    (hh : ∀ i j, ∑ y, μ y * h y i * h y j = if i = j then 1 else 0)
    (Z : X → J → ℝ) (tag : J → Option (Fin r)) (s : ℝ)
    (old : ∀ j, tag j = none → ∀ k, (∑ y, μ y * h y k * Z y j) = 0)
    (marked : ∀ j k, tag j = some k → ∀ y, Z y j = s*h y k) :
    ∀ x j, semanticDelete μ h (fun y => Z y j) x =
      if (tag j).isSome then 0 else Z x j := by
  intro x j
  unfold semanticDelete
  cases ht : tag j with
  | none => simp [old j ht]
  | some b =>
    have hc : ∀ k, (∑ y, μ y * h y k * Z y j) =
        s * (if k = b then 1 else 0) := by
      intro k
      rw [← hh k b,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [marked j b ht y]
      ring
    simp_rw [hc]
    simp [marked j b ht,mul_ite,mul_comm]

/- Paper statement 385 (partial). -/
theorem semantic_fifth_both (out : Fin r ↪ Fin d) (x : V d)
    (i k : ℕ) (hk : k ≤ i) (v del : ℕ → V r) (s : ℝ) (y : V r)
    (hv : v k = s • y) (hd : del k = 0)
    (h0 : ∀ j ≤ i, j ≠ k → v j = 0)
    (hold : ∀ j ≤ i, j ≠ k → del j = v j) :
    x + semanticInsert out (semanticMean i v) =
      x + semanticInsert out ((s/Hardy.N i) • y) ∧
    x + semanticInsert out (semanticMean i del) = x := by
  rw [semantic_single_mean i k hk v h0,semantic_single_mean i k hk del
    (fun j hj hn => (hold j hj hn).trans (h0 j hj hn)),hv,hd,smul_smul]
  simp [div_eq_mul_inv,mul_comm]

def semanticNode (out : Fin r ↪ Fin d) (x : V d) (z : V r) : V d :=
  x + semanticInsert out z

/- Paper statement 385 (partial). -/
theorem semantic_node_equal {P : Type} (x : P → V d) (b : Fin d)
    (out : Fin r ↪ Fin d) (hb : ∀ k, b ≠ out k)
    (hx : Function.Injective (fun p => x p b)) (p p' : P) (z z' : V r) :
    semanticNode out (x p) z = semanticNode out (x p') z' ↔ p = p' ∧ z = z' := by
  constructor
  · intro he
    have hp : p = p' := hx (by
      simpa [semanticNode,semantic_insert_off out _ b hb] using congrFun he b)
    subst p'
    have he' : semanticInsert out z = semanticInsert out z' := add_left_cancel he
    exact ⟨rfl,funext (fun k => by simpa [semantic_read_insert] using congrFun he' (out k))⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem semantic_changed_collision (x : V d) (out : Fin r ↪ Fin d) (y : V r)
    (i : ℕ) (s : ℝ) (hs : 0 < s) :
    semanticNode out x ((s/Hardy.N i) • y) = semanticNode out x 0 ↔ y = 0 := by
  have hp := div_pos hs (Hardy.N_pos i)
  constructor
  · intro h
    have hh : semanticInsert out ((s/Hardy.N i) • y) = semanticInsert out 0 :=
      add_left_cancel h
    have hz : (s/Hardy.N i) • y = 0 := funext (fun k => by
      simpa only [semantic_read_insert] using congrFun hh (out k))
    exact (smul_eq_zero.mp hz).resolve_left hp.ne'
  · rintro rfl; simp [semanticNode]

end

end LTIntRelease.LTInt.P05

