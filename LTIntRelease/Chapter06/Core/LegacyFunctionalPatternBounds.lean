/- Formation and reuse of semantic structures.
In the paper: Section 6.4; Appendix G.4.
Related paper statements: Proposition 605, Proposition 830, Proposition 831, Remark 832,
  Proposition 833. -/
import LTIntRelease.Chapter06.Core.LegacySemanticPhysicalWitness

import LTIntRelease.Chapter06.Core.LegacyPatternRank

import LTIntRelease.Chapter06.Core.LegacyEntropy

import LTIntRelease.Chapter06.Core.LegacyIndexActualFinalRisk

import LTIntRelease.Chapter05.Core.LadderInformation

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section RankReaction

variable {I E F G : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

-- With columns on a fixed orthonormal basis, the squared
-- Hilbert--Schmidt norm is the sum of their squared norms.

def semanticColumnNorm (f : I→F) : ℝ := Real.sqrt (∑ i,‖f i‖^2)

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem semantic_column_contraction (A : G→L[ℝ] F) (w : I→G) :
    semanticColumnNorm (fun i=>A (w i))≤
      ‖A‖*Real.sqrt (∑ i,‖w i‖^2) := by
  unfold semanticColumnNorm
  have H : (∑ i,‖A (w i)‖^2)≤‖A‖^2*(∑ i,‖w i‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (w i)) 2
  calc
    _≤Real.sqrt (‖A‖^2*(∑ i,‖w i‖^2)):=Real.sqrt_le_sqrt H
    _=_:=by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_norm]

/- Paper: Proposition 830 "Group intervention" (Appendix G.4). -/
theorem semantic_group_reaction_bound (a b : F) (ha : 0<‖a‖) :
    ‖a‖-‖b‖≤⟪(‖a‖⁻¹:ℝ) • a,a-b⟫_ℝ := by
  rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
  have H := real_inner_le_norm a b
  have h := mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (inv_nonneg.mpr ha.le)
  rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at h
  rw [mul_sub,show ‖a‖⁻¹*‖a‖^2=‖a‖ by field_simp [ha.ne']; ring]
  linarith

-- The columns are the fixed actual output contrast map.
-- Instantiate F as the weighted Hilbert direct sum for the columns.

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem semantic_rank_reaction_price (a b : F) (ha : 0<‖a‖)
    (B W : ℝ) (hb : ‖b‖≤B*W) :
    ‖a‖-B*W≤⟪(‖a‖⁻¹:ℝ) • a,a-b⟫_ℝ :=
  (sub_le_sub_left hb _).trans (semantic_group_reaction_bound a b ha)

end RankReaction

section Info

variable {Ω S Y Z X N : Type*} [Fintype Ω]
  [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
  [Fintype N] [DecidableEq N]

-- Actual chain-rule core; N contains the declared
-- independent context and other structural observations.

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4);
   Proposition 833 "Information about the role" (Appendix G.4). -/
theorem semantic_information_chain (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (s : Ω→S) (y : Ω→Y) (z : Ω→Z) (n : Ω→N) :
    cmi mu s y n≤cmi mu s z n+cmi mu s y (fun w=>(z w,n w)) := by
  have H := cmi_nonneg mu hmu s z (fun w=>(y w,n w))
  have he : cmi mu s y n+cmi mu s z (fun w=>(y w,n w))=
      cmi mu s z n+cmi mu s y (fun w=>(z w,n w)) := by
    unfold cmi
    have h1 : ent mu (fun w=>(z w,y w,n w))=
        ent mu (fun w=>(y w,z w,n w)) :=
      ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
    have h2 : ent mu (fun w=>(s w,z w,y w,n w))=
        ent mu (fun w=>(s w,y w,z w,n w)) :=
      ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
    rw [h1,h2]
    ring
  linarith

theorem semantic_conditional_factor_bound (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (s : Ω→S) (y : Ω→Y) (z : Ω→Z) (x : Ω→X) (n : Ω→N)
    (hs : ∀ w v,x w=x v→n w=n v→s w=s v)
    :
    cmi mu s y (fun w=>(z w,n w))≤
      conditionalEnt mu y (fun w=>(z w,n w))-
      conditionalEnt mu y (fun w=>(x w,z w,n w)) := by
  -- Conditioning on the complete text subsumes its declared factor.
  have hc := conditioning_reduces_ent mu hmu y x (fun w=>(s w,z w,n w))
  have h1 : ent mu (fun w=>(y w,x w,s w,z w,n w))=
      ent mu (fun w=>(y w,x w,z w,n w)) :=
    ent_congr mu (fun w v=>by
      simp only [Prod.mk.injEq]
      constructor
      · tauto
      · intro h
        exact ⟨h.1,h.2.1,hs w v h.2.1 h.2.2.2,h.2.2⟩)
  have h2 : ent mu (fun w=>(x w,s w,z w,n w))=
      ent mu (fun w=>(x w,z w,n w)) :=
    ent_congr mu (fun w v=>by
      simp only [Prod.mk.injEq]
      constructor
      · tauto
      · intro h
        exact ⟨h.1,hs w v h.1 h.2.2,h.2⟩)
  have h3 : ent mu (fun w=>(s w,y w,z w,n w))=
      ent mu (fun w=>(y w,s w,z w,n w)) :=
    ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
  unfold conditionalEnt cmi at *
  rw [h1,h2] at hc
  rw [h3]
  linarith

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4);
   Proposition 833 "Information about the role" (Appendix G.4). -/
theorem semantic_demand_risk_lower (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (s : Ω→S) (y : Ω→Y) (z : Ω→Z) (x : Ω→X) (n : Ω→N)
    (hs : ∀ w v,x w=x v→n w=n v→s w=s v)
    (Delta : ℝ)
    (hgap : conditionalEnt mu y (fun w=>(z w,n w))-
      conditionalEnt mu y (fun w=>(x w,z w,n w))≤Delta) :
    cmi mu s y n-Delta≤cmi mu s z n := by
  have h := semantic_information_chain mu hmu s y z n
  have H := semantic_conditional_factor_bound mu hmu s y z x n hs
  linarith

end Info

section Contrast

variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

theorem semantic_log_interval_bound (p q m : ℝ) (hm : 0< m)
    (hp : m≤p) (hq : m≤q) : |Real.log p-Real.log q|≤|p-q|/m := by
  have hpos : 0<p := hm.trans_le hp
  have hqpos : 0<q := hm.trans_le hq
  rcases le_total p q with h|h
  · have hl : Real.log p≤Real.log q := Real.log_le_log hpos h
    rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr h)]
    have H := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
    rw [Real.log_div hqpos.ne' hpos.ne'] at H
    have H' : q/p-1=(q-p)/p := by field_simp [hpos.ne']
    rw [H'] at H
    rw [neg_sub (p) q]
    exact (show -(Real.log p-Real.log q)≤(q-p)/p by linarith).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hm hp)
  · have hl : Real.log q≤Real.log p := Real.log_le_log hqpos h
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    have H := Real.log_le_sub_one_of_pos (div_pos hpos hqpos)
    rw [Real.log_div hpos.ne' hqpos.ne'] at H
    have H' : p/q-1=(p-q)/q := by field_simp [hqpos.ne']
    rw [H'] at H
    exact H.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hm hq)

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4);
   Remark 832 "Passing from the error of the law to the logits" (Appendix G.4). -/
theorem semantic_two_logit_contrast (p q : T→ℝ) (a b : T) (hab : a≠b)
    (m : ℝ) (hm : 0< m) (hpa : m≤p a) (hpb : m≤p b)
    (hqa : m≤q a) (hqb : m≤q b) :
    |(Real.log (q a)-Real.log (q b))-(Real.log (p a)-Real.log (p b))|≤
      2*LTIntRelease.LTInt.P04.totalVariation p q/m := by
  rw [show (Real.log (q a)-Real.log (q b))-(Real.log (p a)-Real.log (p b))=
    (Real.log (q a)-Real.log (p a))-(Real.log (q b)-Real.log (p b)) by ring]
  have H := (abs_sub _ _).trans (add_le_add
    (semantic_log_interval_bound (q a) (p a) m hm hqa hpa)
    (semantic_log_interval_bound (q b) (p b) m hm hqb hpb))
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a,b}:Finset T)⊆univ from subset_univ _)
    (fun i _ _=>abs_nonneg (p i-q i))
  rw [Finset.sum_pair hab] at hh
  unfold LTIntRelease.LTInt.P04.totalVariation
  rw [← add_div,abs_sub_comm (q a),abs_sub_comm (q b)] at H
  exact H.trans (div_le_div_of_nonneg_right (by linarith) hm.le)

end Contrast

section Threshold
-- A finite sequence of actual boundaries need not be monotone.

/- Paper: Proposition 605 "First formation" (Section 6.4);
   Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem semantic_last_threshold (d : ℕ→ℝ) (m : ℕ) (t : ℝ)
    (h0 : t<d 0) (hm : d m≤t) :
    ∃ l:ℕ,0<l ∧ l≤ m ∧ t<d (l-1) ∧ ∀ k,l≤k→k≤ m→d k≤t := by
  classical
  let S := (range (m+1)).filter (fun k=>t<d k)
  have hS : S.Nonempty := ⟨0,by simp [S,h0]⟩
  let k := S.max' hS
  have hk : k ∈ S := Finset.max'_mem S hS
  have hkm : k< m := by
    have H := mem_filter.mp hk
    have H' := mem_range.mp H.1
    by_contra! h
    have he : k=m := by omega
    rw [he] at H
    exact (not_lt_of_ge hm) H.2
  refine ⟨k+1,by omega,by omega,by simpa [S] using (mem_filter.mp hk).2,?_⟩
  intro j hj hjm
  apply le_of_not_gt
  intro h
  have H : j∈S := by simp [S,h,show j< m+1 by omega]
  have H' := Finset.le_max' S j H
  omega

end Threshold

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem semantic_contrast_projection_lower (f f0 y : E) (eps : ℝ)
    (hf : ⟪f0,f⟫_ℝ=‖f0‖^2) (he : ‖y-f‖≤eps) :
    ‖f0‖*(‖f0‖-eps)≤|⟪f0,y⟫_ℝ| := by
  have h := real_inner_le_norm f0 (f-y)
  rw [inner_sub_right,hf,norm_sub_rev] at h
  have h' := mul_le_mul_of_nonneg_left he (norm_nonneg f0)
  have hh := le_abs_self (⟪f0,y⟫_ℝ)
  nlinarith

end Inner

end

end LTIntRelease.LTInt.P05

