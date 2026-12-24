/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Theorem 840, Corollary 841. -/
import LTIntRelease.Chapter06.Core.LegacyIndexActualFinalRisk

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

variable {n J : ℕ} {Y : Fin J→Type*} [∀ j,NormedAddCommGroup (Y j)]

def indexPortBudget (n J : ℕ) (c : Fin J→ℝ) : ℝ :=
  ∑ j:Fin J,(Real.log 3/Real.log 2+(n:ℝ)*c j)

theorem index_port_budget_eq (n J : ℕ) (c : Fin J→ℝ) :
    indexPortBudget n J c=separationResource (n:ℝ) J c := by
  unfold indexPortBudget separationResource
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

-- The actual reader H is held fixed. S contains all its old-prefix
-- arguments. In the dense instantiation it is the exact flattened
-- transcript and H is denseIndexRebuiltLogits.

def indexPortLogits (H : (Fin n×Fin n)→(∀ j,Y j)→IndexFullToken n→ℝ)
    (S : ∀ j,IndexBits n→Fin n×Fin n→Y j) :
    IndexBits n→Fin n×Fin n→IndexFullToken n→ℝ :=
  fun B x=>H x (fun j=>S j B x)

open scoped Classical in

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem index_T95_actual_port_risk (hn : 0<n) (u0 : Fin n)
    (H : (Fin n×Fin n)→(∀ j,Y j)→IndexFullToken n→ℝ)
    (S : ∀ j,IndexBits n→Fin n×Fin n→Y j)
    (R eps : Fin J→ℝ) (gamma : ℝ) (hg : gamma<Real.log 3)
    (cap : Fin J→ℕ) (quant : ∀ j,Y j→Fin (cap j))
    (c : Fin J→ℝ) (hcap : ∀ j,0<cap j)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (hS : ∀ j B x,‖S j B x‖≤R j)
    (hcover : ∀ j a b,‖a‖≤R j→‖b‖≤R j→
      quant j a=quant j b→dist a b≤2*eps j)
    (hstable : ∀ x (a b : ∀ j,Y j),
      (∀ j,‖a j‖≤R j)→(∀ j,‖b j‖≤R j)→
      (∀ j,dist (a j) (b j)≤2*eps j)→
      |indexLogitContrast (H x a)-indexLogitContrast (H x b)|<gamma)
    (hE : indexFinalRisk n hn (indexPortLogits H S)/indexMarginPrice gamma≤1/2) :
    let E := indexFinalRisk n hn (indexPortLogits H S)/indexMarginPrice gamma
    let C := indexPortBudget n J c
    let p := prb (indexTableMass n) (fun B=>decide (sepWorld u0 S B)) true
    ((∀ B,sepWorld u0 S B)→((n*n:ℕ):ℝ)*(1-binaryEntropyNats E/Real.log 2)≤C) ∧
    (C<((n*n:ℕ):ℝ)→p≤ min 1 ((1+((n*n:ℕ):ℝ)*(binaryEntropyNats E/Real.log 2))/
      (((n*n:ℕ):ℝ)-C))) := by
  let z := indexPortLogits H S
  let a := fun B x=>indexLogitContrast (z B x)
  let E := indexFinalRisk n hn z/indexMarginPrice gamma
  have hmargin := index_final_risk_margin n hn z gamma hg
  have T := actual_T95_variable_roles u0 S cap quant
    (indexTableMass n) (index_table_mass_nonnegative n) (index_table_mass_total n)
    (n*n) (Nat.mul_pos hn hn) (indexEnumeratedBit n hn) (indexAddressAt n hn)
    (index_table_pre_uniform n hn) hcap c hc eps a gamma E hE
    (fun j B C x he=>hcover j _ _ (hS j B x) (hS j C x) he)
    (fun B C x he=>hstable x (fun j=>S j B x) (fun j=>S j C x)
      (fun j=>hS j B x) (fun j=>hS j C x) he)
    hmargin
  simpa [indexPortBudget,Fintype.card_fin] using T

-- A fixed positive risk threshold r is sufficient for a strict
-- comparison; the sharper inverse entropy bound remains packet 70.

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem index_T95_separate_risk_lower (hn : 0<n) (u0 : Fin n)
    (H : (Fin n×Fin n)→(∀ j,Y j)→IndexFullToken n→ℝ)
    (S : ∀ j,IndexBits n→Fin n×Fin n→Y j)
    (R eps : Fin J→ℝ) (gamma r : ℝ) (hg : gamma<Real.log 3)
    (hr : 0≤r ∧ r≤1/2)
    (cap : Fin J→ℕ) (quant : ∀ j,Y j→Fin (cap j))
    (c : Fin J→ℝ) (hcap : ∀ j,0<cap j)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (hS : ∀ j B x,‖S j B x‖≤R j)
    (hcover : ∀ j a b,‖a‖≤R j→‖b‖≤R j→
      quant j a=quant j b→dist a b≤2*eps j)
    (hstable : ∀ x (a b : ∀ j,Y j),
      (∀ j,‖a j‖≤R j)→(∀ j,‖b j‖≤R j)→
      (∀ j,dist (a j) (b j)≤2*eps j)→
      |indexLogitContrast (H x a)-indexLogitContrast (H x b)|<gamma)
    (hbudget : indexPortBudget n J c<
      ((n*n:ℕ):ℝ)*(1-binaryEntropyNats r/Real.log 2))
    (hsep : ∀ B,sepWorld u0 S B) :
    indexMarginPrice gamma*r≤ indexFinalRisk n hn (indexPortLogits H S) := by
  let Delta := indexFinalRisk n hn (indexPortLogits H S)
  let d := indexMarginPrice gamma
  let E := Delta/d
  have hd : 0<d := indexMarginPrice_pos gamma hg
  have hm : 0<((n*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hn hn
  by_contra h
  have hlt : E<r := (div_lt_iff₀ hd).mpr (by linarith)
  have h0 : 0≤E := div_nonneg (index_final_risk_nonnegative n hn _) hd.le
  have hE : E≤1/2 := hlt.le.trans hr.2
  have H' := index_T95_actual_port_risk hn u0 H S R eps gamma hg cap quant c
    hcap hc hS hcover hstable hE
  have hi := H'.1 hsep
  have hmono : binaryEntropyNats E≤binaryEntropyNats r := by
    rw [binary_entropy_mathlib,binary_entropy_mathlib]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by simpa only [one_div] using hE⟩
      ⟨hr.1, by simpa only [one_div] using hr.2⟩ hlt.le
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hdiv := div_le_div_of_nonneg_right hmono hlog.le
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) hm.le
  linarith

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem index_T97_actual_collective_gap (hn : 0<n) (u0 : Fin n)
    (H : (Fin n×Fin n)→(∀ j,Y j)→IndexFullToken n→ℝ)
    (S : ∀ j,IndexBits n→Fin n×Fin n→Y j)
    (R eps : Fin J→ℝ) (gamma r : ℝ) (hg : gamma<Real.log 3)
    (hr : 0≤r ∧ r≤1/2)
    (cap : Fin J→ℕ) (quant : ∀ j,Y j→Fin (cap j))
    (c : Fin J→ℝ) (hcap : ∀ j,0<cap j)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (hS : ∀ j B x,‖S j B x‖≤R j)
    (hcover : ∀ j a b,‖a‖≤R j→‖b‖≤R j→
      quant j a=quant j b→dist a b≤2*eps j)
    (hstable : ∀ x (a b : ∀ j,Y j),
      (∀ j,‖a j‖≤R j)→(∀ j,‖b j‖≤R j)→
      (∀ j,dist (a j) (b j)≤2*eps j)→
      |indexLogitContrast (H x a)-indexLogitContrast (H x b)|<gamma)
    (hbudget : indexPortBudget n J c<
      ((n*n:ℕ):ℝ)*(1-binaryEntropyNats r/Real.log 2))
    (hlow : indexFinalRisk n hn (indexPortLogits H S)< indexMarginPrice gamma*r) :
    (∃ B j,¬∃ role:Fin 3,roleSep u0 S j B role) ∧
      indexFinalRisk n hn (indexPortLogits H S)<
        indexFinalRisk n hn (indexPortLogits H (fun j B x=>collectivelySeparate u0 S B j x)) := by
  classical
  have lower := index_T95_separate_risk_lower hn u0 H S R eps gamma r hg hr
    cap quant c hcap hc hS hcover hstable hbudget
  constructor
  · by_contra h
    push_neg at h
    have hall : ∀ B,sepWorld u0 S B := h
    exact (not_lt_of_ge (lower hall)) hlow
  · have hm : ∀ j B x,‖collectivelySeparate u0 S B j x‖≤R j := by
      intro j B x
      obtain ⟨x',hx⟩ := collective_uses_natural_value u0 S B j x
      rw [hx]
      exact hS j B x'
    -- Re-index the same collective substitution, not a different
    -- map or a new fit of the decoder.
    let S' : ∀ j,IndexBits n→Fin n×Fin n→Y j :=
      fun j B x=>collectivelySeparate u0 S B j x
    have hall : ∀ B,sepWorld u0 S' B := collective_all_separate u0 S
    have hmod := index_T95_separate_risk_lower hn u0 H S' R eps gamma r hg hr
      cap quant c hcap hc hm hcover hstable hbudget hall
    exact hlow.trans_le hmod

end

end LTIntRelease.LTInt.P05

