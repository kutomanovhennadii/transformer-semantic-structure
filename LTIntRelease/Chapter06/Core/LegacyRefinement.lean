/- Formation and reuse of semantic structures.
Related numbered paper statements: 468. -/
import LTIntRelease.Chapter06.Core.LegacyRead

import Mathlib.Data.Fintype.EquivFin

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators

noncomputable section

section Refinement

variable {Q : Type*} [Fintype Q] (U Y : Q→Type*)
  [∀ q,Fintype (U q)] [∀ q,PseudoMetricSpace (Y q)]

variable (O : ∀ q,U q→Y q)

variable (Step : ∀ q t,(U q→U t)→Prop)

def contextApprox : ℕ→∀ q,U q→U q→Prop
  | 0,q,a,b => dist (O q a) (O q b)=0
  | n+1,q,a,b => contextApprox n q a b ∧
      ∀ t f,Step q t f→contextApprox n t (f a) (f b)

theorem contextApprox_refl (n : ℕ) (q : Q) (a : U q) :
    contextApprox U Y O Step n q a a := by
  induction n generalizing q with
  | zero => simp [contextApprox]
  | succ n ih => exact ⟨ih q a,fun t f _=>ih t (f a)⟩

theorem contextApprox_symm (n : ℕ) :
    ∀ q (a b : U q),contextApprox U Y O Step n q a b→
      contextApprox U Y O Step n q b a := by
  induction n with
  | zero =>
    intro q a b h
    simpa [contextApprox,dist_comm] using h
  | succ n ih =>
    intro q a b h
    exact ⟨ih q a b h.1,fun t f hf=>ih t (f a) (f b) (h.2 t f hf)⟩

theorem contextApprox_trans (n : ℕ) :
    ∀ q (a b c : U q),contextApprox U Y O Step n q a b→
      contextApprox U Y O Step n q b c→contextApprox U Y O Step n q a c := by
  induction n with
  | zero =>
    intro q a b c h1 h2
    change dist (O q a) (O q b)=0 at h1
    change dist (O q b) (O q c)=0 at h2
    change dist (O q a) (O q c)=0
    exact le_antisymm (by linarith [dist_triangle (O q a) (O q b) (O q c)]) dist_nonneg
  | succ n ih =>
    intro q a b c h1 h2
    exact ⟨ih q a b c h1.1 h2.1,
      fun t f hf=>ih t (f a) (f b) (f c) (h1.2 t f hf) (h2.2 t f hf)⟩

def contextApproxSetoid (n : ℕ) (q : Q) : Setoid (U q) where
  r := contextApprox U Y O Step n q
  iseqv := ⟨contextApprox_refl U Y O Step n q,
    fun h=>contextApprox_symm U Y O Step n q _ _ h,
    fun h1 h2=>contextApprox_trans U Y O Step n q _ _ _ h1 h2⟩

def contextClassCount (n : ℕ) (q : Q) : ℕ :=
  Nat.card (Quotient (contextApproxSetoid U Y O Step n q))

def contextTotalClassCount (n : ℕ) : ℕ :=
  ∑ q,contextClassCount U Y O Step n q

def contextStable (n : ℕ) : Prop :=
  ∀ q (a b : U q),contextApprox U Y O Step n q a b→
    contextApprox U Y O Step (n+1) q a b

def contextQuotientDrop (n : ℕ) (q : Q) :
    Quotient (contextApproxSetoid U Y O Step (n+1) q)→
      Quotient (contextApproxSetoid U Y O Step n q) :=
  Quotient.map id (fun _ _ h=>h.1)

theorem contextQuotientDrop_surj (n : ℕ) (q : Q) :
    Function.Surjective (contextQuotientDrop U Y O Step n q) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact ⟨Quotient.mk _ a,rfl⟩

theorem contextClassCount_le_states (n : ℕ) (q : Q) :
    contextClassCount U Y O Step n q≤Fintype.card (U q) := by
  letI : Fintype (Quotient (contextApproxSetoid U Y O Step n q)) := Fintype.ofFinite _
  unfold contextClassCount
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_surjective (Quotient.mk (contextApproxSetoid U Y O Step n q))
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact ⟨a,rfl⟩

theorem contextClassCount_mono_step (n : ℕ) (q : Q) :
    contextClassCount U Y O Step n q≤contextClassCount U Y O Step (n+1) q := by
  letI : Fintype (Quotient (contextApproxSetoid U Y O Step n q)) := Fintype.ofFinite _
  letI : Fintype (Quotient (contextApproxSetoid U Y O Step (n+1) q)) := Fintype.ofFinite _
  unfold contextClassCount
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ (contextQuotientDrop_surj U Y O Step n q)

theorem contextClassCount_strict_step (n : ℕ) (q : Q) (a b : U q)
    (h : contextApprox U Y O Step n q a b)
    (hne : ¬contextApprox U Y O Step (n+1) q a b) :
    contextClassCount U Y O Step n q<contextClassCount U Y O Step (n+1) q := by
  letI : Fintype (Quotient (contextApproxSetoid U Y O Step n q)) := Fintype.ofFinite _
  letI : Fintype (Quotient (contextApproxSetoid U Y O Step (n+1) q)) := Fintype.ofFinite _
  unfold contextClassCount
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _
    (contextQuotientDrop_surj U Y O Step n q)
  intro hinj
  have he : contextQuotientDrop U Y O Step n q
      (Quotient.mk (contextApproxSetoid U Y O Step (n+1) q) a)=
    contextQuotientDrop U Y O Step n q
      (Quotient.mk (contextApproxSetoid U Y O Step (n+1) q) b) :=
    Quotient.sound h
  exact hne (Quotient.exact (hinj he))

theorem contextTotalClassCount_strict (n : ℕ)
    (hn : ¬contextStable U Y O Step n) :
    contextTotalClassCount U Y O Step n<contextTotalClassCount U Y O Step (n+1) := by
  classical
  unfold contextStable at hn
  push_neg at hn
  obtain ⟨q,a,b,hab,hne⟩:=hn
  unfold contextTotalClassCount
  exact Finset.sum_lt_sum (fun q _=>contextClassCount_mono_step U Y O Step n q)
    ⟨q,mem_univ q,contextClassCount_strict_step U Y O Step n q a b hab hne⟩

theorem contextTotalClassCount_bound (n : ℕ) :
    contextTotalClassCount U Y O Step n≤∑ q,Fintype.card (U q) :=
  Finset.sum_le_sum (fun q _=>contextClassCount_le_states U Y O Step n q)

/- Paper statement 468 (partial). -/
theorem context_refinement_terminates :
    ∃ n≤∑ q,Fintype.card (U q),contextStable U Y O Step n := by
  classical
  by_contra hn
  push_neg at hn
  let N := ∑ q,Fintype.card (U q)
  have hg : ∀ m≤N+1,m≤contextTotalClassCount U Y O Step m := by
    intro m
    induction m with
    | zero => exact fun _=>Nat.zero_le _
    | succ m ih =>
      intro hm
      have hp := ih (by omega)
      have hs := contextTotalClassCount_strict U Y O Step m (hn m (by omega))
      omega
  have h := hg (N+1) le_rfl
  have hb := contextTotalClassCount_bound U Y O Step (N+1)
  change contextTotalClassCount U Y O Step (N+1)≤N at hb
  omega

theorem contextApprox_observed (n : ℕ) (q : Q) (a b : U q)
    (h : contextApprox U Y O Step n q a b) :
    dist (O q a) (O q b)=0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

theorem context_zero_implies_approx (n : ℕ) :
    ∀ q (a b : U q),contextPseudoDist U Y O Step q a b=0→
      contextApprox U Y O Step n q a b := by
  induction n with
  | zero =>
    intro q a b h
    exact (contextPseudoDist_zero_iff U Y O Step q a b).mp h q id
      (TypedContext.ident q)
  | succ n ih =>
    intro q a b h
    refine ⟨ih q a b h,?_⟩
    intro t f hf
    apply ih
    exact le_antisymm ((contextPseudoDist_step U Y O Step q t f hf a b).trans h.le)
      (contextPseudoDist_nonneg U Y O Step t (f a) (f b))

theorem stable_approx_all_contexts (n : ℕ) (hs : contextStable U Y O Step n)
    (q t : Q) (f : U q→U t) (hf : TypedContext U Step q t f) :
    ∀ a b,contextApprox U Y O Step n q a b→
      contextApprox U Y O Step n t (f a) (f b) := by
  induction hf with
  | ident q => exact fun a b h=>h
  | @pre q t v f g hfg hg ih =>
    intro a b h
    exact ih (f a) (f b) ((hs q a b h).2 t f hfg)

theorem stable_approx_eq_context_zero (n : ℕ) (hs : contextStable U Y O Step n)
    (q : Q) (a b : U q) :
    contextApprox U Y O Step n q a b↔contextPseudoDist U Y O Step q a b=0 := by
  constructor
  · intro h
    apply (contextPseudoDist_zero_iff U Y O Step q a b).mpr
    intro t f hf
    exact contextApprox_observed U Y O Step n t (f a) (f b)
      (stable_approx_all_contexts U Y O Step n hs q t f hf a b h)
  · exact context_zero_implies_approx U Y O Step n q a b

/- Paper statement 468 (partial). -/
theorem context_refinement_exact :
    ∃ n≤∑ q,Fintype.card (U q),∀ q (a b : U q),
      contextApprox U Y O Step n q a b↔contextPseudoDist U Y O Step q a b=0 := by
  obtain ⟨n,hn,hs⟩:=context_refinement_terminates U Y O Step
  exact ⟨n,hn,stable_approx_eq_context_zero U Y O Step n hs⟩

-- The independently established semantic gap is preserved by actual
-- operations, not merely by the exact zero-distance equivalence.

/- Paper statement 468 (partial). -/
theorem context_gap_step_preserves {L : Q→Type*} (label : ∀ q,U q→L q)
    (e γ : ℝ) (hgap : 4*e<γ)
    (heq : ∀ q a b,label q a=label q b→contextPseudoDist U Y O Step q a b≤2*e)
    (hne : ∀ q a b,label q a≠label q b→γ-2*e≤contextPseudoDist U Y O Step q a b)
    (q t : Q) (f : U q→U t) (hf : Step q t f) (a b : U q)
    (hab : label q a=label q b) : label t (f a)=label t (f b) := by
  by_contra h
  have hl := hne t (f a) (f b) h
  have hu := (contextPseudoDist_step U Y O Step q t f hf a b).trans (heq q a b hab)
  linarith

end Refinement

end

end LTIntRelease.LTInt.P05

