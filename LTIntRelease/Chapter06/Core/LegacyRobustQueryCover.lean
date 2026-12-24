/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 842. -/
import LTIntRelease.Chapter06.Core.LegacyAdaptiveQueries

import Mathlib

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Packing

variable {X Ω Q Y : Type*} [DecidableEq X] [PseudoMetricSpace Y]

def historyNear (fiber : Ω → Prop) (read : Ω → Q → Y)
    (r : ℝ) (a b : Q) : Prop :=
  ∀ w, fiber w → dist (read w a) (read w b) ≤ r

theorem history_query_pack (fiber : Ω → Prop) (read : Ω → Q → Y)
    (q : X → Q) (r : ℝ) (hr : 0 ≤ r) (s : Finset X) :
    ∃ P : Finset X, P ⊆ s ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        ∃ w, fiber w ∧ r < dist (read w (q x)) (read w (q y))) ∧
      (∀ x ∈ s, ∃ y ∈ P, historyNear fiber read r (q x) (q y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨P, hsub, hsep, hcov⟩ := ih
    by_cases hn : ∃ y ∈ P, historyNear fiber read r (q a) (q y)
    · refine ⟨P, ?_, hsep, ?_⟩
      · exact fun x hx => mem_insert_of_mem (hsub hx)
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hn
        · exact hcov x hx
    · have hnew : ∀ y ∈ P, ∃ w, fiber w ∧
          r < dist (read w (q a)) (read w (q y)) := by
        intro y hy
        have h : ¬ historyNear fiber read r (q a) (q y) :=
          fun h => hn ⟨y,hy,h⟩
        unfold historyNear at h
        push_neg at h
        exact h
      refine ⟨insert a P, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hsub hx)
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxP
        · rcases mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact hnew y hy
        · rcases mem_insert.mp hy with rfl | hy
          · obtain ⟨w,hw,h⟩ := hnew x hxP
            exact ⟨w,hw,by simpa only [dist_comm] using h⟩
          · exact hsep x hxP y hy hxy
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨x,mem_insert_self _ _,fun w _ => by simpa using hr⟩
        · obtain ⟨y,hy,h⟩ := hcov x hx
          exact ⟨y,mem_insert_of_mem hy,h⟩

-- Pointwise perturbation of the queries, tested on every world in the
-- SAME history. Actual q may be chosen at any fixed natural world.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem actual_history_pack_separation (fiber : Ω → Prop)
    (read : Ω → Q → Y) (q qhat : X → Q) (P : Finset X) (eps : ℝ)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      ∃ w, fiber w ∧ eps/2 < dist (read w (qhat x)) (read w (qhat y)))
    (hshift : ∀ x w, fiber w →
      dist (read w (q x)) (read w (qhat x)) ≤ eps/8) :
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      ∃ w, fiber w ∧ eps/4 < dist (read w (q x)) (read w (q y)) := by
  intro x hx y hy hxy
  obtain ⟨w,hw,h⟩ := hsep x hx y hy hxy
  refine ⟨w,hw,?_⟩
  have h1 := hshift x w hw
  have h2 := hshift y w hw
  have h3 := dist_triangle (read w (qhat x)) (read w (q x)) (read w (qhat y))
  have h4 := dist_triangle (read w (q x)) (read w (q y)) (read w (qhat y))
  rw [dist_comm (read w (qhat x)) (read w (q x))] at h3
  linarith

-- No separated table larger than a one-role alphabet can factor
-- through that role, even when the perturbation is evaluated elsewhere.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem robust_reconstruction_step (fiber : Ω → Prop)
    (read : Ω → Q → Y) (q qhat : X → Q) (P : Finset X)
    (assign : X → {x // x ∈ P}) (recon : Ω → Y → Y)
    (eps : ℝ) (heps : 0 < eps)
    (hshift : ∀ x w, fiber w →
      dist (read w (q x)) (read w (qhat x)) ≤ eps/8)
    (hcover : ∀ x,historyNear fiber read (eps/2) (qhat x) (qhat (assign x).val))
    (hcode : ∀ w, fiber w → ∀ k : {x // x ∈ P},
      dist (read w (qhat k.val)) (recon w (read w (qhat k.val))) ≤ eps/4) :
    ∀ w, fiber w → ∀ x,
      dist (read w (q x)) (recon w (read w (qhat (assign x).val))) < eps := by
  intro w hw x
  have h1 := hshift x w hw
  have h2 := hcover x w hw
  have h3 := hcode w hw (assign x)
  have h4 := dist_triangle (read w (q x)) (read w (qhat x))
    (recon w (read w (qhat (assign x).val)))
  have h5 := dist_triangle (read w (qhat x)) (read w (qhat (assign x).val))
    (recon w (read w (qhat (assign x).val)))
  linarith

end Packing

section Code

variable {Ω C X Q K : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

-- One index per representative; every reconstructed answer is decoded
-- from that index. The full table uses a finite alphabet K, not a
-- discretization hypothesis for the underlying real-valued transformer.

theorem robust_round_entropy (mu : Ω → ℝ) (hmu : ∀ w,0 ≤ mu w)
    (T : Ω → C) (S : Ω → X → K)
    (P : C → Finset X) (assign : ∀ t,X → {x // x ∈ P t})
    (cap : ℕ) (hcap : 0 < cap)
    (code : ∀ t,{x // x ∈ P t} → Ω → Fin cap)
    (decode : C → Fin cap → K)
    (hS : ∀ w x,S w x=decode (T w) (code (T w) (assign (T w) x) w))
    (c : ℝ) (hc : Real.log (cap:ℝ) ≤ c*Real.log 2) :
    conditionalEnt mu S T ≤ ∑ t,prb mu T t*((P t).card*c*Real.log 2) := by
  classical
  letI : Nonempty (Fin cap) := ⟨⟨0,hcap⟩⟩
  let D := fun t => {x // x ∈ P t} → Fin cap
  apply history_entropy_card_bound mu hmu S T D
    (fun t w k=>code t k w)
  · intro t w v hw hv he
    funext x
    rw [hS,hS,hw,hv]
    exact congrArg (decode t) (congrFun he (assign t x))
  · intro t
    dsimp [D]
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
    simp only [Fintype.card_coe]
    have H := mul_le_mul_of_nonneg_left hc
      (show 0≤((P t).card:ℝ) by positivity)
    nlinarith

end Code

end

end LTIntRelease.LTInt.P05

