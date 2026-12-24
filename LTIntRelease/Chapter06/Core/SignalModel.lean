/- Formation and reuse of semantic structures.
In the paper: Sections 6.1, 6.2.
Related paper statements: Definition 557, Definition 559, Lemma 561, Lemma 562, Lemma 579. -/
import LTIntRelease.Chapter06.Core.FiniteSignal

import LTIntRelease.Chapter05.Core.LadderBridge

import LTIntRelease.Support.LTabs.A01.Differential

namespace LTIntRelease.LTInt.P05

open Finset Set Filter

open scoped BigOperators Topology

noncomputable section

section Risk

variable {X : Type*} [Fintype X]

variable {E H : Type*}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/- Paper: Definition 557 "Risk and the final state" (Section 6.1). -/
def prefixRisk (p : X → ℝ) (loss : X → H → ℝ)
    (suffix : X → E → H) (z : E) : ℝ :=
  ∑ x, p x * loss x (suffix x z)

-- Chain rule on the actual state table, not an assumed sensitivity formula.

theorem prefixRisk_derivative (p : X → ℝ) (loss : X → H → ℝ)
    (suffix : X → E → H) (z : E)
    (ds : X → E →L[ℝ] H) (dl : X → H →L[ℝ] ℝ)
    (hs : ∀ x, HasFDerivAt (suffix x) (ds x) z)
    (hl : ∀ x, HasFDerivAt (loss x) (dl x) (suffix x z)) :
    HasFDerivAt (prefixRisk p loss suffix)
      (∑ x, p x • (dl x).comp (ds x)) z := by
  exact LTIntRelease.LTInt.P04.weighted_risk_derivative z p
    (fun x q => loss x (suffix x q))
    (fun x => (dl x).comp (ds x))
    (fun x => (hl x).comp z (hs x))

theorem prefixRisk_direction (p : X → ℝ) (loss : X → H → ℝ)
    (suffix : X → E → H) (z v : E)
    (ds : X → E →L[ℝ] H) (dl : X → H →L[ℝ] ℝ)
    (hs : ∀ x, HasFDerivAt (suffix x) (ds x) z)
    (hl : ∀ x, HasFDerivAt (loss x) (dl x) (suffix x z)) :
    fderiv ℝ (prefixRisk p loss suffix) z v =
      ∑ x, p x * dl x (ds x v) := by
  rw [(prefixRisk_derivative p loss suffix z ds dl hs hl).fderiv]
  simp [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]

end Risk

section Causal

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V H : Type*}

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

def tableSingle (x : X) (v : V) : X → V :=
  fun k => if k = x then v else 0

/- Paper: Definition 559 "Sensitivity of the complete live boundary" (Section 6.1). -/
def CausalOn (R : X → X → Prop) (U : Set (X → V))
    (suffix : X → (X → V) → H) : Prop :=
  ∀ x y z, y ∈ U → z ∈ U →
    (∀ k, R k x → y k = z k) → suffix x y = suffix x z

/- Paper: Definition 559 "Sensitivity of the complete live boundary" (Section 6.1). -/
theorem forbidden_prefix_direction (R : X → X → Prop)
    (U : Set (X → V)) (ho : IsOpen U)
    (suffix : X → (X → V) → H)
    (hc : CausalOn R U suffix) (z : X → V) (hz : z ∈ U)
    (x k : X) (hn : ¬ R k x) (v : V)
    (ds : (X → V) →L[ℝ] H)
    (hd : HasFDerivAt (suffix x) ds z) :
    ds (tableSingle k v) = 0 := by
  let q := tableSingle k v
  let path : ℝ → (X → V) := fun t => z + t • q
  have hp : HasDerivAt path q 0 := by
    simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const q).const_add z
  have hp0 : path 0 = z := by simp [path]
  have hloc : ∀ᶠ t in 𝓝 (0:ℝ), path t ∈ U :=
    hp.continuousAt.eventually (by simpa [hp0] using ho.mem_nhds hz)
  have heq : (fun t => suffix x (path t)) =ᶠ[𝓝 (0:ℝ)]
      (fun _ => suffix x z) := by
    filter_upwards [hloc] with t ht
    apply hc x (path t) z ht hz
    intro j hj
    have hne : j ≠ k := by
      intro h
      exact hn (h ▸ hj)
    simp [path, q, tableSingle, hne]
  have hd' : HasFDerivAt (suffix x) ds (path 0) := by simpa [hp0] using hd
  have h1 := hd'.comp_hasDerivAt 0 hp
  have h2 : HasDerivAt (fun t => suffix x (path t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (suffix x z)).congr_of_eventuallyEq heq
  exact h1.unique h2

-- The exact directional version of (4.1), for arbitrary boundary coordinate
-- direction v. Identifying linear functionals by finite Hilbert duality gives
-- the transposed Jacobian vector form in the scientific theorem.

/- Paper: Definition 559 "Sensitivity of the complete live boundary" (Section 6.1);
   Lemma 561 "Summation over continuations" (Section 6.1). -/
theorem causalBoundary_chain (R : X → X → Prop) [DecidableRel R]
    (U : Set (X → V)) (ho : IsOpen U)
    (p : X → ℝ) (loss : X → H → ℝ)
    (suffix : X → (X → V) → H) (hc : CausalOn R U suffix)
    (z : X → V) (hz : z ∈ U) (k : X) (v : V)
    (ds : X → (X → V) →L[ℝ] H) (dl : X → H →L[ℝ] ℝ)
    (hs : ∀ x, HasFDerivAt (suffix x) (ds x) z)
    (hl : ∀ x, HasFDerivAt (loss x) (dl x) (suffix x z)) :
    fderiv ℝ (prefixRisk p loss suffix) z (tableSingle k v) =
      ∑ x ∈ univ.filter (fun x => R k x),
        p x * dl x (ds x (tableSingle k v)) := by
  rw [prefixRisk_direction p loss suffix z (tableSingle k v) ds dl hs hl]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hr : R k x
  · simp [hr]
  · rw [forbidden_prefix_direction R U ho suffix hc z hz x k hr v (ds x) (hs x)]
    simp [hr]

-- If all g's are zero then all actual sensitivities are zero. For the converse,
-- the separate maximal-prefix argument below uses the genuine length order.

/- Paper: Lemma 579 "Visibility criterion" (Section 6.2). -/
theorem maximal_prefix_nonzero {R : X → X → Prop} [DecidableRel R]
    (len : X → ℕ) (hrefl : ∀ x, R x x)
    (hstrict : ∀ x y, R x y → x ≠ y → len x < len y)
    (g : X → H →L[ℝ] ℝ) (J : X → X → V →L[ℝ] H)
    (hdiag : ∀ x, g x ≠ 0 → (g x).comp (J x x) ≠ 0)
    (hnz : ∃ x, g x ≠ 0) :
    ∃ k, (∑ x ∈ univ.filter (fun x => R k x),
      (g x).comp (J k x)) ≠ 0 := by
  classical
  let s := univ.filter (fun x => g x ≠ 0)
  have hne : s.Nonempty := by
    obtain ⟨x,hx⟩ := hnz
    exact ⟨x,by simp [s,hx]⟩
  have him : (s.image len).Nonempty := hne.image len
  obtain ⟨k,hks,hk⟩ := Finset.mem_image.mp
    (Finset.max'_mem (s.image len) him)
  have hgk : g k ≠ 0 := by simpa [s] using hks
  refine ⟨k,?_⟩
  have hsum :
      (∑ x ∈ univ.filter (fun x => R k x), (g x).comp (J k x)) =
        (g k).comp (J k k) := by
    apply Finset.sum_eq_single k
    · intro x hx hne
      have hr : R k x := (Finset.mem_filter.mp hx).2
      have hg : g x = 0 := by
        by_contra hxg
        have hxmem : x ∈ s := by simp [s,hxg]
        have hle := Finset.le_max' (s.image len) (len x)
          (Finset.mem_image.mpr ⟨x,hxmem,rfl⟩)
        rw [← hk] at hle
        exact (not_lt_of_ge hle) (hstrict k x hr (Ne.symm hne))
      simp [hg]
    · intro hknot
      exact (hknot (by simp [hrefl])).elim
  rw [hsum]
  exact hdiag k hgk

end Causal

section Realizations

variable {Ω A S I : Type*} [Fintype Ω] [Fintype A] [Fintype S]
  [DecidableEq A] [DecidableEq S]

/- Paper: Lemma 562 "Contribution of repetitions" (Section 6.1). -/
theorem gradient_by_realizations (μ : Ω → ℝ) (next : Ω → A)
    (grad : A → I → ℝ) :
    (fun i => ∑ ω, μ ω * grad (next ω) i) =
      fun i => ∑ a, classSum next μ a * grad a i := by
  funext i
  exact classSum_mul_right next μ (fun a => grad a i)

end Realizations

end

end LTIntRelease.LTInt.P05

