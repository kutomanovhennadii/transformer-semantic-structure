/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 842, Proposition 843. -/
import LTIntRelease.Chapter06.Core.LegacyVariableRole

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Novelty

variable {U V C : Type*} [Fintype U] [Fintype V] [Fintype C] [DecidableEq C]

-- A binary additive table cannot vary along both independent roles.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem additive_indicator_one_role (u0 : U) (v0 : V)
    (f : U→V→ℝ) (a : U→ℝ) (b : V→ℝ)
    (hf : ∀ u v,f u v=a u+b v)
    (h01 : ∀ u v,f u v=0 ∨ f u v=1) :
    (∀ u v,f u v=f u v0) ∨ (∀ u v,f u v=f u0 v) := by
  by_cases ha : ∀ u,a u=a u0
  · right
    intro u v
    rw [hf,hf,ha u]
  · left
    push_neg at ha
    obtain ⟨u,hu⟩ := ha
    have hb : ∀ v,b v=b v0 := by
      intro v
      by_contra hv
      have H00 := h01 u0 v0
      have H10 := h01 u v0
      have H01 := h01 u0 v
      have H11 := h01 u v
      simp only [hf] at H00 H10 H01 H11
      rcases H00 with H00|H00 <;> rcases H10 with H10|H10 <;>
        rcases H01 with H01|H01 <;> rcases H11 with H11|H11 <;>
        first | (exfalso; apply hu; linarith) | (exfalso; apply hv; linarith) | linarith
    intro u v
    rw [hf,hf,hb v]

def addressIndicator (pi : U→V→C) (s : C) (u : U) (v : V) : ℝ :=
  if pi u v=s then 1 else 0

-- A partition into nonempty row/column cylinders must use only one
-- orientation: cylinders in opposite orientations intersect.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem all_additive_indicators_role_bound
    (u0 : U) (v0 : V) (pi : U→V→C)
    (hsurj : ∀ s,∃ u v,pi u v=s)
    (hadd : ∀ s,∃ a : U→ℝ,∃ b : V→ℝ,
      ∀ u v,addressIndicator pi s u v=a u+b v) :
    Fintype.card C≤ max (Fintype.card U) (Fintype.card V) := by
  classical
  have hrole (s : C) :
      (∀ u v,addressIndicator pi s u v=addressIndicator pi s u v0) ∨
      (∀ u v,addressIndicator pi s u v=addressIndicator pi s u0 v) := by
    obtain ⟨a,b,hab⟩ := hadd s
    exact additive_indicator_one_role u0 v0 _ a b hab
      (fun u v=>by unfold addressIndicator; split_ifs <;> simp)
  by_cases hrow : ∀ s u v,addressIndicator pi s u v=addressIndicator pi s u v0
  · have hpi (u : U) (v : V) : pi u v=pi u v0 := by
      have H := hrow (pi u v) u v
      apply Classical.byContradiction
      intro h'; simp [addressIndicator,h',Ne.symm h'] at H
    have hsur : Function.Surjective (fun u=>pi u v0) := by
      intro s
      obtain ⟨u,v,h⟩ := hsurj s
      exact ⟨u,(hpi u v).symm.trans h⟩
    exact (Fintype.card_le_of_surjective _ hsur).trans (le_max_left _ _)
  · push_neg at hrow
    obtain ⟨s,u,v,hs⟩ := hrow
    have hscol := (hrole s).resolve_left (fun h=>hs (h u v))
    obtain ⟨us,vs,hvs⟩ := hsurj s
    have hsall (u : U) : pi u vs=s := by
      have H := (hscol u vs).trans (hscol us vs).symm
      apply Classical.byContradiction
      intro h'; simp [addressIndicator,hvs,h',Ne.symm h'] at H
    have hall (t : C) : ∀ u v,addressIndicator pi t u v=addressIndicator pi t u0 v := by
      rcases hrole t with ht|ht
      · by_cases he : t=s
        · simpa [he] using hscol
        · obtain ⟨ut,vt,hvt⟩ := hsurj t
          have H := (ht ut vs).trans (ht ut vt).symm
          simp [addressIndicator,hvt,hsall ut,he,Ne.symm he] at H
      · exact ht
    have hpi (u : U) (v : V) : pi u v=pi u0 v := by
      have H := hall (pi u v) u v
      apply Classical.byContradiction
      intro h'; simp [addressIndicator,h',Ne.symm h'] at H
    have hsur : Function.Surjective (fun v=>pi u0 v) := by
      intro s
      obtain ⟨u,v,h⟩ := hsurj s
      exact ⟨v,(hpi u v).symm.trans h⟩
    exact (Fintype.card_le_of_surjective _ hsur).trans (le_max_right _ _)

-- Equivalent to a nonzero joint contrast on the uniform product law.
-- The row/column mean formula is the full mixed projection.

def uniformMixedIndicator (pi : U→V→C) (s : C) (u : U) (v : V) : ℝ :=
  addressIndicator pi s u v -
  (∑ v',addressIndicator pi s u v')/(Fintype.card V:ℝ) -
  (∑ u',addressIndicator pi s u' v)/(Fintype.card U:ℝ) +
  (∑ u',∑ v',addressIndicator pi s u' v')/
    ((Fintype.card U:ℝ)*Fintype.card V)

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem excess_address_classes_joint_indicator
    (u0 : U) (v0 : V) (pi : U→V→C)
    (hsurj : ∀ s,∃ u v,pi u v=s)
    (hexcess : max (Fintype.card U) (Fintype.card V)<Fintype.card C) :
    ∃ s u v,uniformMixedIndicator pi s u v≠0 := by
  by_contra h
  push_neg at h
  apply (not_le_of_gt hexcess)
  apply all_additive_indicators_role_bound u0 v0 pi hsurj
  intro s
  refine ⟨fun u=>(∑ v',addressIndicator pi s u v')/(Fintype.card V:ℝ),
    fun v=>(∑ u',addressIndicator pi s u' v)/(Fintype.card U:ℝ)-
      (∑ u',∑ v',addressIndicator pi s u' v')/
        ((Fintype.card U:ℝ)*Fintype.card V),?_⟩
  intro u v
  have H := h s u v
  unfold uniformMixedIndicator at H
  linarith

end Novelty

section Resource

variable {Ω A R : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
  [Fintype R] [DecidableEq R]

variable (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (h1 : ∑ w,mu w=1)

include hmu h1

-- Entropy cannot increase under an exact finite code. Kernel inclusion
-- suffices, including a non-surjective code alphabet.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem exact_code_entropy {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (X : Ω→A) (code : Ω→K)
    (hker : ∀ w v,code w=code v→X w=X v) :
    ent mu X≤Real.log (Fintype.card K) := by
  have hj : ent mu (fun w=>(code w,X w))=ent mu code :=
    ent_congr mu (fun w v=>by
      simp only [Prod.mk.injEq]
      exact ⟨And.left,fun h=>⟨h,hker w v h⟩⟩)
  have H := conditionalEnt_nonneg mu hmu code X
  unfold conditionalEnt at H
  rw [hj] at H
  exact (sub_nonneg.mp H).trans (ent_card_bound mu hmu h1 code)

-- One later round, at a fixed history. A separate exact code is sent
-- for each of the k natural addresses. Queries are determined by the
-- same earlier common response and all earlier tables.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem later_address_round_entropy (k l : ℕ) (common : Ω→A)
    (S : ℕ→Ω→Fin k→R) {Q : Type*}
    (q : Fin k→A→(Fin l→Fin k→R)→Q)
    (read : Ω→Q→R)
    (hS : ∀ w x,S l w x=read w (q x (common w) (pre S l w)))
    (cap : ℕ) (hcap : 0<cap)
    (code : (A×(Fin l→Fin k→R))→Fin k→Ω→Fin cap)
    (hcode : ∀ t x w v,common w=t.1→pre S l w=t.2→
      common v=t.1→pre S l v=t.2→code t x w=code t x v→
        read w (q x t.1 t.2)=read v (q x t.1 t.2))
    (c : ℝ) (hc : Real.log (cap:ℝ)≤c*Real.log 2) :
    conditionalEnt mu (S l) (fun w=>(pre S l w,common w))≤
      (k:ℝ)*c*Real.log 2 := by
  classical
  let T := fun w=>(pre S l w,common w)
  letI : Nonempty (Fin cap) := ⟨⟨0,hcap⟩⟩
  have H := history_entropy_card_bound mu hmu (S l) T
    (fun _=>Fin k→Fin cap)
    (fun t w x=>code (t.2,t.1) x w)
    (by
      intro t w v hw hv he
      funext x
      have hw1 := congrArg Prod.fst hw
      have hw2 := congrArg Prod.snd hw
      have hv1 := congrArg Prod.fst hv
      have hv2 := congrArg Prod.snd hv
      rw [hS,hS]
      change common w=t.2 at hw2
      change common v=t.2 at hv2
      change pre S l w=t.1 at hw1
      change pre S l v=t.1 at hv1
      rw [hw1,hw2,hv1,hv2]
      exact hcode (t.2,t.1) x w v hw2 hw1 hv2 hv1 (congrFun he x))
    (fun _=>(k:ℝ)*c*Real.log 2)
    (by
      intro t
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
      have H := mul_le_mul_of_nonneg_left hc (show 0≤(k:ℝ) by positivity)
      dsimp only
      nlinarith)
  rw [← Finset.sum_mul,sum_prb,h1,one_mul] at H
  exact H

-- The bound in nats before division by ln 2. The exact current response is
-- common on the class; all later replies and the actual output follow
-- No independence assumption on bits on this reached history.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem actual_F3 (k J : ℕ)
    (B : ℕ→Ω→Bool) (current : Ω→Fin k→A) (common : Ω→A)
    (hcommon : ∀ w x,current w x=common w)
    (cap0 : ℕ) (hc0pos : 0<cap0) (code0 : Ω→Fin cap0)
    (hcode0 : ∀ w v,code0 w=code0 v→common w=common v)
    (c0 : ℝ) (hc0 : Real.log (cap0:ℝ)≤c0*Real.log 2)
    (S : ℕ→Ω→Fin k→R) (Q : ℕ→Type*)
    (q : ∀ l,Fin k→A→(Fin l→Fin k→R)→Q l)
    (read : ∀ l,Ω→Q l→R)
    (hS : ∀ l<J,∀ w x,S l w x=read l w (q l x (common w) (pre S l w)))
    (cap : ℕ→ℕ) (hcpos : ∀ l<J,0<cap l)
    (code : ∀ l,(A×(Fin l→Fin k→R))→Fin k→Ω→Fin (cap l))
    (hcode : ∀ l<J,∀ t x w v,common w=t.1→pre S l w=t.2→
      common v=t.1→pre S l v=t.2→code l t x w=code l t x v→
        read l w (q l x t.1 t.2)=read l v (q l x t.1 t.2))
    (c : ℕ→ℝ) (hc : ∀ l<J,Real.log (cap l:ℝ)≤c l*Real.log 2)
    (guess : ℕ→(A×(Fin J→Fin k→R))→Bool) :
    ent mu (pre B k) ≤
      (c0+(k:ℝ)*(∑ l∈range J,c l))*Real.log 2+
        ∑ i∈range k,binaryEntropyNats (prb mu
          (fun w=>decide (B i w≠guess i (common w,pre S J w))) true) := by
  classical
  letI : Nonempty (Fin cap0) := ⟨⟨0,hc0pos⟩⟩
  let obs := fun w=>(common w,pre S J w)
  have hA := (exact_code_entropy mu hmu h1 common code0 hcode0).trans (by simpa using hc0 : Real.log (Fintype.card (Fin cap0) : ℝ) ≤ _)
  have hsteps := Finset.sum_le_sum (s:=range J) (fun l hl=>
    later_address_round_entropy mu hmu h1 k l common S (q l) (read l)
      (hS l (mem_range.mp hl)) (cap l) (hcpos l (mem_range.mp hl))
      (code l) (hcode l (mem_range.mp hl)) (c l) (hc l (mem_range.mp hl)))
  rw [← conditionalEnt_sequence_chain mu common S J] at hsteps
  have hj : ent mu obs=ent mu (fun w=>(pre S J w,common w)) :=
    ent_congr mu (fun w v=>by simp only [obs,Prod.mk.injEq]; tauto)
  unfold conditionalEnt at hsteps
  rw [← hj] at hsteps
  have heq : (∑ l∈range J,(k:ℝ)*c l*Real.log 2)=
      (k:ℝ)*(∑ l∈range J,c l)*Real.log 2 := by
    rw [Finset.mul_sum,Finset.sum_mul]
  rw [heq] at hsteps
  have hupper : ent mu obs≤(c0+(k:ℝ)*(∑ l∈range J,c l))*Real.log 2 := by
    nlinarith
  have hf := bit_table_conditional_bound mu hmu h1 k B obs guess
  have hn := conditionalEnt_nonneg mu hmu obs (pre B k)
  have hswap : ent mu (fun w=>(obs w,pre B k w))=
      ent mu (fun w=>(pre B k w,obs w)) :=
    ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
  unfold conditionalEnt at hf hn
  rw [hswap] at hn
  linarith

end Resource

end

end LTIntRelease.LTInt.P05

