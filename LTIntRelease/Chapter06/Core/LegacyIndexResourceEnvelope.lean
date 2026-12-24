/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Lemma 839, Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexWitnessRiskBridge

namespace LTIntRelease.LTInt.P05

open Finset Filter

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators Topology

noncomputable section

def indexUniformPortEps (gamma L : ℝ) : ℝ := gamma/(8*(1+L))

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem index_uniform_port_eps_strict (gamma L : ℝ) (hg : 0<gamma) (hL : 0≤L) :
    0< indexUniformPortEps gamma L ∧
      2*L*(2*indexUniformPortEps gamma L)<gamma := by
  unfold indexUniformPortEps
  have hden : 0<8*(1+L) := by positivity
  refine ⟨div_pos hg hden,?_⟩
  have h : 4*L<8*(1+L) := by linarith
  have H := mul_lt_mul_of_pos_right h hg
  -- Direct cancellation using positive denominator.
  have heq : 2*L*(2*(gamma/(8*(1+L))))=(4*L*gamma)/(8*(1+L)) := by ring
  rw [heq]
  exact (div_lt_iff₀ hden).mpr (by nlinarith only [H])

theorem index_poly_radius_precision (R L : ℕ→ℝ) (pR : IndexPoly R) (pL : IndexPoly L)
    (gamma : ℝ) (hg : 0<gamma) :
    IndexPoly (fun n=>R n/indexUniformPortEps gamma (L n)) := by
  have h := index_poly_mul
    (index_poly_mul (index_poly_mul pR (index_poly_const 8 (by norm_num)))
      (index_poly_add (index_poly_const 1 zero_le_one) pL))
    (index_poly_const (1/gamma) (by positivity))
  apply index_poly_mono h
  intro n hn
  have hL := index_poly_nonnegative pL n hn
  have hR := index_poly_nonnegative pR n hn
  have he := (index_uniform_port_eps_strict gamma (L n) hg hL).1
  refine ⟨div_nonneg hR he.le,?_⟩
  unfold indexUniformPortEps
  apply le_of_eq
  field_simp [hg.ne',show 1+L n≠0 by linarith]
  <;> ring

-- Resource estimate for every family satisfying the SAME uniform
-- polynomial norm and stability bounds; it is not a statement
-- about a single fixed cap or unrestricted model class.

theorem index_family_resource_envelope (J : ℕ→ℕ) (J0 : ℕ)
    (R L : ℕ→ℝ) (pR : IndexPoly R) (pL : IndexPoly L)
    (r : ∀ n,Fin (J n)→ℝ) (d : ∀ n,Fin (J n)→ℕ)
    (c : ∀ n,Fin (J n)→ℝ) (D gamma : ℝ) (hD : 0≤D) (hg : 0<gamma)
    (hJ : ∀ n≥2,J n≤J0)
    (hr : ∀ n≥2,∀ a,0≤r n a ∧ r n a≤R n)
    (hd : ∀ n≥2,∀ a,(d n a:ℝ)≤D*Real.log (n:ℝ))
    (hc : ∀ n≥2,∀ a,c n a≤(d n a:ℝ)*
      Real.log (1+2*r n a/indexUniformPortEps gamma (L n))/Real.log 2) :
    ∃ A B:ℝ,0≤A ∧ 0≤B ∧ ∀ n≥2,
      indexPortBudget n (J n) (c n)≤A+B*(n:ℝ)*(Real.log (n:ℝ))^2 := by
  obtain ⟨C,hC,p,hp⟩ := index_poly_radius_precision R L pR pL gamma hg
  let K := D*((p:ℝ)+Real.log (1+2*C)/Real.log 2)/Real.log 2
  have hK : 0≤K := by
    dsimp [K]
    have hlog : 0≤Real.log (1+2*C) := Real.log_nonneg (by linarith)
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  refine ⟨(J0:ℝ)*Real.log 3/Real.log 2,(J0:ℝ)*K,by positivity,by positivity,?_⟩
  intro n hn
  have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
  have he := (index_uniform_port_eps_strict gamma (L n) hg
    (index_poly_nonnegative pL n hn)).1
  have hcost (a : Fin (J n)) : c n a≤K*(Real.log (n:ℝ))^2 := by
    let e := indexUniformPortEps gamma (L n)
    have hp' : r n a/e≤C*(n:ℝ)^p :=
      (div_le_div_of_nonneg_right (hr n hn a).2 he.le).trans (hp n hn).2
    exact index_port_log_squared (n:ℝ) C (r n a/e) D (c n a) p (d n a)
      hn' hC (div_nonneg (hr n hn a).1 he.le) hD hp' (hd n hn a) (by
        simpa [e,mul_div_assoc] using hc n hn a)
  rw [index_port_budget_eq]
  have H := index_total_resource_bound (n:ℝ) K (J n) J0 (c n) hn' hK (hJ n hn) hcost
  exact H.trans_eq (by ring)

theorem index_family_resource_eventual (C : ℕ→ℝ) (A B tau : ℝ)
    (hA : 0≤A) (hB : 0≤B) (ht : 0<tau)
    (hC : ∀ n≥2,C n≤A+B*(n:ℝ)*(Real.log (n:ℝ))^2) :
    ∃ N:ℕ,∀ n≥max N 2,C n<tau*((n*n:ℕ):ℝ) := by
  obtain ⟨x,hx⟩ := Filter.eventually_atTop.1 (index_resource_eventual_fraction A B tau hA hB ht)
  obtain ⟨N,hN⟩ := exists_nat_gt x
  refine ⟨N,?_⟩
  intro n hn
  have h2 : 2≤n := (le_max_right _ _).trans hn
  have hn' : (N:ℝ)≤(n:ℝ) := by exact_mod_cast (le_max_left N 2).trans hn
  have H := hx (n:ℝ) (hN.le.trans hn')
  push_cast
  exact (hC n h2).trans_lt (by simpa [pow_two] using H)

theorem index_entropy_quarter_fraction_pos :
    0<1-binaryEntropyNats (1/4)/Real.log 2 := by
  rw [binary_entropy_mathlib]
  have h : Real.binEntropy (1/4)<Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by norm_num)
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  exact sub_pos.mpr ((div_lt_iff₀ h2).mpr (by simpa using h))

-- The actual 39-port witness family.

def indexWitnessPortRadius (eta : ℝ) (n : ℕ)
    (j : Fin (Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2))) : ℝ :=
  indexCertifiedPortRadius eta n (denseIndexPortEquiv (indexCertifiedLayers eta n) 2 j).1.val

def indexWitnessPortCost (eta gamma : ℝ) (n : ℕ)
    (j : Fin (Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2))) : ℝ :=
  (Module.finrank ℝ (DenseIndexPortType (indexCertifiedLayers eta n) 2 j):ℝ)*
    Real.log (1+2*indexWitnessPortRadius eta n j/
      indexUniformPortEps gamma (indexCertifiedLip eta n))/Real.log 2

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5);
   Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem index_witness_resource_envelope (eta gamma : ℝ) (he : 0<eta) (hg : 0<gamma) :
    ∃ A B:ℝ,0≤A ∧ 0≤B ∧ ∀ n≥2,
      indexPortBudget n (Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2))
        (indexWitnessPortCost eta gamma n)≤A+B*(n:ℝ)*(Real.log (n:ℝ))^2 := by
  let J := fun n=>Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2)
  let R := fun n=>indexCertifiedPortRadius eta n 0+indexCertifiedPortRadius eta n 1
  let L := indexCertifiedLip eta
  let d := fun n (a:Fin (J n))=>Module.finrank ℝ (DenseIndexPortType (indexCertifiedLayers eta n) 2 a)
  have pR : IndexPoly R := index_poly_add (index_certified_port_radius_poly eta he 0)
    (index_certified_port_radius_poly eta he 1)
  have pL : IndexPoly L := index_certified_lip_poly eta he
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply index_family_resource_envelope J 39 R L pR pL (indexWitnessPortRadius eta) d
    (indexWitnessPortCost eta gamma) (4/Real.log 2) gamma (by positivity) hg
  · intro n hn
    exact (index_certified_port_count eta n).le
  · intro n hn a
    have h0 := index_poly_nonnegative (index_certified_port_radius_poly eta he 0) n hn
    have h1 := index_poly_nonnegative (index_certified_port_radius_poly eta he 1) n hn
    unfold indexWitnessPortRadius
    let l := (denseIndexPortEquiv (indexCertifiedLayers eta n) 2 a).1
    change 0≤ indexCertifiedPortRadius eta n l.val ∧ indexCertifiedPortRadius eta n l.val≤R n
    have hl : l.val = 0 ∨ l.val = 1 := by omega
    rcases hl with hl | hl <;> rw [hl]
    · exact ⟨h0,le_add_of_nonneg_right h1⟩
    · exact ⟨h1,le_add_of_nonneg_left h0⟩
  · intro n hn a
    have h := index_certified_port_dimension_bound eta n a
    have hd : (d n a:ℝ)≤2+(indexCodeWidth n:ℝ) := by exact_mod_cast h
    have hk := index_clog_log_upper n (by omega)
    have hnR : 2≤(n:ℝ) := by exact_mod_cast hn
    have hln : Real.log 2≤Real.log (n:ℝ) :=
      Real.log_le_log (by norm_num) hnR
    have H : 1≤Real.log (n:ℝ)/Real.log 2 := (le_div_iff₀ hlog).mpr (by simpa using hln)
    have heq : 4/Real.log 2*Real.log (n:ℝ)=4*(Real.log (n:ℝ)/Real.log 2) := by ring
    rw [heq]
    linarith
  · intro n hn a
    exact le_rfl

end

end LTIntRelease.LTInt.P05

