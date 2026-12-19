/- Formation and reuse of semantic structures.
Related numbered paper statements: 379, 381. -/
import LTIntRelease.Chapter06.Core.LegacyActualPortPrice

import LTIntRelease.Chapter06.Core.LegacyExactResourceExchange

import LTIntRelease.Support.LTabs.A11.FiniteSpline

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal AnchorSimulation

open LTIntRelease.LTabs.A11 Finset Matrix

open scoped BigOperators

noncomputable section

/- Paper statement 381 (partial). -/
theorem resource_reserve_size (r q m : ℕ) :
    Fintype.card (Fin r ⊕ Fin r ⊕ Fin q ⊕ Fin m ⊕ Unit) = 2*r+q+m+1 ∧
    Fintype.card (Fin q × Fin r) = q*r ∧
    Fintype.card (Bool × Fin q × Fin r) = 2*(q*r) := by
  simp <;> omega

/- Paper statement 381 (partial). -/
theorem resource_context_products {r q m : ℕ}
    (B : Fin q → Matrix (Fin m) (Fin r) ℝ) (z : Fin r → ℝ)
    (c : Fin q) (b : Fin m) :
    let e := fun i => if i = c then (1:ℝ) else 0
    let g := fun i j => siluValue (e i)*z j - siluValue (-(e i))*z j
    (∑ i, ∑ j, B i b j * g i j) = (B c).mulVec z b := by
  intro e g
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · simp [g,e,resource_silu_product_exact,Matrix.mulVec,dotProduct]
  · intro i _ hi
    simp [g,e,resource_silu_product_exact,hi]

/- Paper statement 379 (partial). -/
theorem resource_internal_knots (x v : ℕ → ℝ) (t : ℝ) (h : x 0 ≤ t) (k : ℕ) :
    spline x v (k+1) t = v 0 + slope x v 0 * (t-x 0) +
      ∑ j ∈ range k, (slope x v (j+1)-slope x v j)*hinge (t-x (j+1)) := by
  induction k with
  | zero => simp [spline,previousSlope,hinge,max_eq_right (sub_nonneg.mpr h)]
  | succ k ih =>
    rw [spline,ih,Finset.sum_range_succ]
    simp [previousSlope,add_assoc]

/- Paper statements 379 (partial), 381 (partial). -/
theorem resource_operand_table {n d r : ℕ} (S : Work d → Fin r → ℝ)
    (x : Fin (n+2) → Work d) (hx : Function.Injective x) :
    ∃ (t : ℝ) (a b : Fin r → ℝ) (w : ℕ → Fin r → ℝ) (z : ℕ → ℝ),
      ∀ i j, S (x i) j = a j + b j * linearProjection t (x i) +
        ∑ k ∈ range n, w k j * hinge (linearProjection t (x i) - z k) := by
  obtain ⟨t,_,ht⟩ := bounded_projection x hx
  let u := fun i => linearProjection (t:ℝ) (x i)
  obtain ⟨π,hπ⟩ := sort_nodes u ht
  let f := u ∘ π
  let g := fun i => S (x (π i))
  let X := extendKnots f
  let Y := fun j k => extendValues g k j
  refine ⟨t,fun j => Y j 0 - slope X (Y j) 0 * X 0,fun j => slope X (Y j) 0,
    fun k j => slope X (Y j) (k+1)-slope X (Y j) k,fun k => X (k+1),?_⟩
  intro i j
  obtain ⟨l,rfl⟩ := π.surjective i
  have hlo : X 0 ≤ f l := by
    have h : X (0 : Fin (n+2)).val = f 0 := extendKnots_inside f 0
    exact h.trans_le (hπ.monotone (Fin.zero_le l))
  have he : spline X (Y j) (n+1) (f l) = g l j := finite_spline_nodes f g hπ l j
  rw [resource_internal_knots X (Y j) (f l) hlo n] at he
  change g l j = _ + _ * f l + ∑ k ∈ range n,
    (slope X (Y j) (k+1)-slope X (Y j) k)*hinge (f l - X (k+1))
  rw [← he]
  ring

variable {O X : Type} [Fintype O] [Fintype X] {r : ℕ}

/- Paper statement 381 (partial). -/
theorem resource_sufficient_profile {Θ Saved R H : Type} [Preorder R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (allowed : Θ → Prop) (old : Θ → Saved) (other : Θ → R)
    (cost : Θ → ℝ) (target : Θ → X → O → ℝ) (θ : Θ)
    (A : Matrix O (Fin r) ℝ) (μ : X → ℝ) (h : X → Fin r → ℝ)
    (base : X → O → ℝ)
    (orth : ∀ i j, ∑ x, μ x*h x i*h x j = if i=j then 1 else 0)
    (original : ∀ x, target θ x = base x + A.mulVec (h x))
    (install : Matrix (Fin r) (Fin r) ℝ → ((Fin r → ℝ) →ₗ[ℝ] (O → ℝ)) → Θ)
    (slot : ∀ (K : Matrix (Fin r) (Fin r) ℝ) (B : (Fin r → ℝ) →ₗ[ℝ] (O → ℝ)),
      Function.Injective K.mulVec →
      (∀ v w, resourceVectorNorm (B v-B w) ≤ resourceVectorNorm (v-w)) →
      allowed (install K B) ∧ old (install K B) = old θ ∧
      other (install K B) ≤ other θ ∧
      (∀ x, target (install K B) x = base x + B (K.mulVec (h x))) ∧
      cost (install K B) ≤ Real.sqrt (∑ x, μ x*resourceVectorSq (K.mulVec (h x))))
    (y del : H) (b C ρ : ℝ) (ha : 0 < ‖y‖) (energy : resourceMatrixEnergy A = ‖y‖^2)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hy : ‖y‖ ≤ b+ρ*C) (hd : ‖del‖ ≤ ρ*C)
    (bill : cost θ = b+C)
    (ideal : economicNoStrictImprovement allowed (fun t => (old t,target t)) other cost θ) :
    0 < economicDirected y del := by
  exact resource_actual_ideal_sign allowed (fun t => (old t,target t)) other cost θ
    y del b C ρ ha hρ hlt hy hd bill ideal (fun hp =>
      resource_exact_installation allowed old other cost target θ A μ h base orth
        original install slot ‖y‖ ρ ha energy hp hlt)

end

end LTIntRelease.LTInt.P05

