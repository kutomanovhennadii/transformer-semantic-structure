/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyVolumetricCover

import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LTIntRelease.LTInt.P05

open Finset Filter

open scoped BigOperators Topology

noncomputable section

theorem index_log_cover_polynomial (n A r : ℝ) (p : ℕ)
    (hn : 2≤n) (hA : 0≤A) (hr : 0≤r) (hpoly : r≤A*n^p) :
    Real.log (1+2*r)≤
      ((p:ℝ)+Real.log (1+2*A)/Real.log 2)*Real.log n := by
  have hn1 : 1≤n := by linarith
  have hn0 : 0<n := by linarith
  have hnP : 1≤n^p := one_le_pow₀ hn1
  have hbase : 1+2*r≤(1+2*A)*n^p := by nlinarith
  have h1 := Real.strictMonoOn_log.monotoneOn
    (show 0<1+2*r by positivity)
    (show 0<(1+2*A)*n^p by positivity) hbase
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hn0.ne'),Real.log_pow] at h1
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hln : Real.log 2≤Real.log n :=
    Real.strictMonoOn_log.monotoneOn (by norm_num : (0:ℝ)<2) hn0 hn
  have hlA : 0≤Real.log (1+2*A) := Real.log_nonneg (by linarith)
  have he := mul_le_mul_of_nonneg_left hln (div_nonneg hlA hl2.le)
  have hf : Real.log (1+2*A)/Real.log 2*Real.log 2=Real.log (1+2*A) := by
    field_simp [hl2.ne']
  rw [hf] at he
  linarith

theorem index_port_log_squared (n A r D c : ℝ) (p d : ℕ)
    (hn : 2≤n) (hA : 0≤A) (hr : 0≤r) (hD : 0≤D)
    (hpoly : r≤A*n^p) (hd : (d:ℝ)≤D*Real.log n)
    (hc : c≤(d:ℝ)*Real.log (1+2*r)/Real.log 2) :
    c≤(D*((p:ℝ)+Real.log (1+2*A)/Real.log 2)/Real.log 2)*
      (Real.log n)^2 := by
  have hlog := index_log_cover_polynomial n A r p hn hA hr hpoly
  have h0 : 0≤Real.log (1+2*r) := Real.log_nonneg (by linarith)
  have h1 : 0≤D*Real.log n :=
    mul_nonneg hD (Real.log_nonneg (by linarith))
  have hmul := mul_le_mul hd hlog h0 h1
  have hdiv := div_le_div_of_nonneg_right hmul
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  apply hc.trans (hdiv.trans_eq _)
  ring

def separationResource (n : ℝ) (J : ℕ) (c : Fin J→ℝ) : ℝ :=
  (J:ℝ)*Real.log 3/Real.log 2+n*∑ j,c j

theorem index_total_resource_bound (n K : ℝ) (J J0 : ℕ) (c : Fin J→ℝ)
    (hn : 2≤n) (hK : 0≤K) (hJ : J≤J0)
    (hc : ∀ j,c j≤K*(Real.log n)^2) :
    separationResource n J c≤(J0:ℝ)*Real.log 3/Real.log 2+
      n*(J0:ℝ)*K*(Real.log n)^2 := by
  have hj : (J:ℝ)≤J0 := by exact_mod_cast hJ
  have hsum : (∑ j:Fin J,c j)≤(J0:ℝ)*(K*(Real.log n)^2) := by
    calc
      _≤∑ _j:Fin J,K*(Real.log n)^2 := Finset.sum_le_sum (fun j _=>hc j)
      _=(J:ℝ)*(K*(Real.log n)^2) := by simp [nsmul_eq_mul]
      _≤_ := mul_le_mul_of_nonneg_right hj (mul_nonneg hK (sq_nonneg _))
  have hfirst := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (Real.log_nonneg (by norm_num : (1:ℝ)≤3)))
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  unfold separationResource
  have H := add_le_add hfirst
    (mul_le_mul_of_nonneg_left hsum (show 0≤n by linarith))
  nlinarith

theorem index_log_squared_sublinear :
    Tendsto (fun n:ℝ=>(Real.log n)^2/n) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero

-- The explicit envelope is enough for the strict gap on sufficiently
-- large finite n. No asymptotic statement about a single fixed cap.

theorem index_resource_eventual_fraction (a b tau : ℝ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0<tau) :
    ∀ᶠ n:ℝ in atTop, a+b*n*(Real.log n)^2<tau*n^2 := by
  have hlog : ∀ᶠ n:ℝ in atTop,
      (Real.log n)^2/n<tau/(2*(1+b)) :=
    index_log_squared_sublinear.eventually
      (gt_mem_nhds (show 0<tau/(2*(1+b)) by positivity))
  filter_upwards [hlog,eventually_gt_atTop (1+2*a/tau)] with n hn hbig
  have hn0 : 0<n := by linarith [show 0≤2*a/tau by positivity]
  have hn1 : 1<n := by linarith [show 0≤2*a/tau by positivity]
  have hsmall := (div_lt_iff₀ hn0).mp hn
  have hden : 0<2*(1+b) := by positivity
  have hsmall' : (Real.log n)^2 < (tau*n)/(2*(1+b)) := by
    have he : tau/(2*(1+b))*n=(tau*n)/(2*(1+b)) := by ring
    exact hsmall.trans_le he.le
  have hsmall'' := (lt_div_iff₀ hden).mp hsmall'
  have hsq : 0≤(Real.log n)^2 := sq_nonneg _
  have hB : b*n*(Real.log n)^2<tau*n^2/2 := by
    have H := mul_lt_mul_of_pos_right hsmall'' hn0
    have hnlog : 0≤n*(Real.log n)^2 := mul_nonneg hn0.le hsq
    nlinarith only [H,hnlog]
  have hA : a<tau*n^2/2 := by
    have h := (div_lt_iff₀ ht).mp (show 2*a/tau<n by linarith)
    nlinarith [mul_nonneg ht.le (show 0≤n^2-n by nlinarith)]
  linarith

end

end LTIntRelease.LTInt.P05

