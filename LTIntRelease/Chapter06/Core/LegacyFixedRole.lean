/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Theorem 840. -/
import LTIntRelease.Chapter06.Core.LegacyVariableRole

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Fixed

variable {Ω U : Type*} [Fintype Ω] [Nonempty Ω]

variable {J : ℕ} {Y I : Fin J→Type*}

variable [∀ j,Fintype (I j)] [∀ j,PseudoMetricSpace (Y j)]

-- I j is the fixed set of role indices. In the three cases its
-- cardinality is 1, n, n respectively. No role tag is transmitted.

def fixedRoleCode (S : ∀ j,Ω→U×U→Y j) (cap : Fin J→ℕ)
    (quant : ∀ j,Y j→Fin (cap j)) (sample : ∀ j,I j→U×U)
    (w : Ω) : (j : Fin J)→I j→Fin (cap j) :=
  fun j i=>quant j (S j w (sample j i))

theorem fixed_role_code_equal (S : ∀ j,Ω→U×U→Y j)
    (cap : Fin J→ℕ) (quant : ∀ j,Y j→Fin (cap j))
    (sample : ∀ j,I j→U×U) (idx : ∀ j,U×U→I j)
    (hfactor : ∀ j w x,S j w x=S j w (sample j (idx j x)))
    (w v : Ω)
    (h : fixedRoleCode S cap quant sample w=fixedRoleCode S cap quant sample v) :
    ∀ j x,quant j (S j w x)=quant j (S j v x) := by
  intro j x
  rw [hfactor j w x,hfactor j v x]
  exact congrFun (congrFun h j) (idx j x)

open scoped Classical in

theorem fixed_role_log_card (cap : Fin J→ℕ) (hcap : ∀ j,0<cap j)
    (c : Fin J→ℝ) (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2) :
    Real.log (Fintype.card ((j : Fin J)→I j→Fin (cap j)))≤
      (∑ j:Fin J,(Fintype.card (I j):ℝ)*c j)*Real.log 2 := by
  classical
  simp only [Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_prod,Nat.cast_pow]
  rw [Real.log_prod]
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [Real.log_pow]
    have H := mul_le_mul_of_nonneg_left (hc j)
      (show 0≤(Fintype.card (I j):ℝ) by positivity)
    nlinarith
  · intro j hj
    have h := hcap j
    positivity

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem actual_T95_fixed_roles
    (S : ∀ j,Ω→U×U→Y j) (cap : Fin J→ℕ)
    (quant : ∀ j,Y j→Fin (cap j)) (sample : ∀ j,I j→U×U)
    (idx : ∀ j,U×U→I j)
    (hfactor : ∀ j w x,S j w x=S j w (sample j (idx j x)))
    (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (h1 : ∑ w,mu w=1)
    (m : ℕ) (hm : 0< m) (B : ℕ→Ω→Bool) (address : ℕ→U×U)
    (hunif : ∀ b : Fin m→Bool,prb mu (pre B m) b=1/(2:ℝ)^m)
    (hcap : ∀ j,0<cap j) (c : Fin J→ℝ)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (eps : Fin J→ℝ) (a : Ω→U×U→ℝ) (gamma E : ℝ) (hE : E≤1/2)
    (hcover : ∀ j w v x,quant j (S j w x)=quant j (S j v x) →
      dist (S j w x) (S j v x)≤2*eps j)
    (hstable : ∀ w v x,(∀ j,dist (S j w x) (S j v x)≤2*eps j) →
      |a w x-a v x|<gamma)
    (hmargin : (∑ i∈range m,prb mu
      (fun w=>decide ((if B i w then 1 else -1)*a w (address i)≤gamma)) true)/(m:ℝ)≤E) :
    (m:ℝ)*(1-binaryEntropyNats E/Real.log 2)≤
      ∑ j:Fin J,(Fintype.card (I j):ℝ)*c j := by
  classical
  let K := (j : Fin J)→I j→Fin (cap j)
  letI (j : Fin J) : Nonempty (Fin (cap j)) := ⟨⟨0,hcap j⟩⟩
  let code : Ω→K := fixedRoleCode S cap quant sample
  let rep (k : K) : Ω :=
    if h : ∃ w,code w=k then Classical.choose h else Classical.choice inferInstance
  have hr (w : Ω) : code (rep (code w))=code w := by
    dsimp [rep]
    rw [dif_pos (show ∃ v,code v=code w from ⟨w,rfl⟩)]
    exact Classical.choose_spec (show ∃ v,code v=code w from ⟨w,rfl⟩)
  let guess : ℕ→K→Bool := fun i k=>decide (0≤a (rep k) (address i))
  have hs (w : Ω) (i : ℕ)
      (hb : gamma<(if B i w then 1 else -1)*a w (address i)) :
      B i w=guess i (code w) := by
    have hh := hstable w (rep (code w)) (address i) (fun j=>
      hcover j w (rep (code w)) (address i)
        (fixed_role_code_equal S cap quant sample idx hfactor w (rep (code w))
          (hr w).symm j (address i)))
    have habs := abs_lt.mp hh
    cases h : B i w <;> simp [h,guess] at hb ⊢ <;> linarith
  have hb (i : ℕ) :
      prb mu (fun w=>decide (B i w≠guess i (code w))) true ≤
      prb mu (fun w=>decide ((if B i w then 1 else -1)*a w (address i)≤gamma)) true := by
    unfold prb
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq] at hw ⊢
      by_contra hn
      exact hw (hs w i (lt_of_not_ge hn))
    · exact fun w _ _=>hmu w
  have herr : (∑ i∈range m,prb mu
      (fun w=>decide (B i w≠guess i (code w))) true)/(m:ℝ)≤E :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>hb i))
      (by positivity)).trans hmargin
  have hlo := index_transcript_lower mu hmu h1 m hm B hunif code guess E hE herr
  have hhi := (ent_card_bound mu hmu h1 code).trans (fixed_role_log_card (I:=I) cap hcap c hc)
  exact hlo.trans ((div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hhi)

end Fixed

-- Inversion without assuming a new existence theorem about entropy.
-- r is the inverse value determined on [0,1/2].

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem T95_risk_threshold (m C d Delta r : ℝ) (hm : 0< m) (hd : 0<d)
    (hr : 0≤r ∧ r≤1/2) (hDelta : 0≤Delta)
    (hinv : binaryEntropyNats r=(1-C/m)*Real.log 2)
    (hinfo : Delta/d≤1/2 →
      m*(1-binaryEntropyNats (Delta/d)/Real.log 2)≤C) :
    d*r≤Delta := by
  by_contra hn
  have hlt : Delta/d<r := (div_lt_iff₀ hd).mpr (by linarith)
  have hD : 0≤Delta/d := div_nonneg hDelta hd.le
  have hi := hinfo (hlt.le.trans hr.2)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hstrict : binaryEntropyNats (Delta/d)<binaryEntropyNats r := by
    rw [binary_entropy_mathlib,binary_entropy_mathlib]
    apply Real.binEntropy_strictMonoOn _ _ hlt
    · exact ⟨hD,by simpa using hlt.le.trans hr.2⟩
    · simpa using hr
  have he : binaryEntropyNats (Delta/d)/Real.log 2<1-C/m := by
    apply (div_lt_iff₀ hl).mpr
    simpa [hinv] using hstrict
  have hh := mul_lt_mul_of_pos_left (show C/m<1-binaryEntropyNats (Delta/d)/Real.log 2 by linarith) hm
  have hh' : m*(C/m)=C := by field_simp [hm.ne']
  linarith

end

end LTIntRelease.LTInt.P05

