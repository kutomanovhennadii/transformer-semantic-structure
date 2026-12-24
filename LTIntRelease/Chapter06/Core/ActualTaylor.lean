/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 639, Proposition 641. -/
import LTIntRelease.Chapter06.Core.StructuralReuse
import LTIntRelease.Chapter06.Core.SharpTaylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section Segment
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem affine_segment_derivative (z r : E) (t : ℝ) :
    HasDerivAt (fun u:ℝ=>z+u • r) r t := by
  simpa using (hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const r)

-- Derivatives of the SAME reader on the admissible segment, not three
-- unrelated scalar tables or an assumed Taylor remainder.
/- Paper: Proposition 641 "Uniform estimate for all values" (Section 6.7). -/
theorem actual_second_segment (D : Set E) (hD : Convex ℝ D)
    (G : E→H) (DG : E→E→L[ℝ] H) (DDG : E→E→L[ℝ] (E→L[ℝ] H))
    (z r : E) (hz : z∈D) (he : z+r∈D)
    (h1 : ∀ u∈D,HasFDerivAt G (DG u) u)
    (h2 : ∀ u∈D,HasFDerivAt DG (DDG u) u)
    (M : ℝ) (hM : 0≤M)
    (hb : ∀ u∈D,∀ v,‖DDG u v v‖≤M*‖v‖^2) :
    ‖G (z+r)-G z-DG z r‖≤M*‖r‖^2/2 := by
  have hm : ∀ t∈Icc (0:ℝ) 1,z+t • r∈D :=
    fun t ht=>hD.add_smul_mem hz he ht
  have hd1 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>G (z+u • r)) (DG (z+t • r) r) t := by
    intro t ht
    exact (h1 _ (hm t ht)).comp_hasDerivAt t (affine_segment_derivative z r t)
  have hd2 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>DG (z+u • r) r) (DDG (z+t • r) r r) t := by
    intro t ht
    have h := (h2 _ (hm t ht)).comp_hasDerivAt t (affine_segment_derivative z r t)
    exact (ContinuousLinearMap.apply ℝ H r).hasFDerivAt.comp_hasDerivAt t h
  have H := sharp_second_remainder
    (fun t:ℝ=>G (z+t • r)) (fun t:ℝ=>DG (z+t • r) r)
    (fun t:ℝ=>DDG (z+t • r) r r) (M*‖r‖^2) 1
    (mul_nonneg hM (sq_nonneg _)) zero_le_one hd1 hd2
    (fun t ht=>hb _ (hm t ht) r)
  simpa using H

-- Same composition for the retained third-order M/Taylor obligation.
set_option maxHeartbeats 800000 in
theorem actual_third_segment (D : Set E) (hD : Convex ℝ D)
    (G : E→H) (DG : E→E→L[ℝ] H)
    (DDG : E→E→L[ℝ] (E→L[ℝ] H))
    (DDDG : E→E→L[ℝ] (E→L[ℝ] (E→L[ℝ] H)))
    (z r : E) (hz : z∈D) (he : z+r∈D)
    (h1 : ∀ u∈D,HasFDerivAt G (DG u) u)
    (h2 : ∀ u∈D,HasFDerivAt DG (DDG u) u)
    (h3 : ∀ u∈D,HasFDerivAt DDG (DDDG u) u)
    (M : ℝ) (hM : 0≤M)
    (hb : ∀ u∈D,∀ v,‖DDDG u v v v‖≤M*‖v‖^3) :
    ‖G (z+r)-G z-DG z r-(1/2:ℝ) • DDG z r r‖≤M*‖r‖^3/6 := by
  have hm : ∀ t∈Icc (0:ℝ) 1,z+t • r∈D :=
    fun t ht=>hD.add_smul_mem hz he ht
  have hd1 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>G (z+u • r)) (DG (z+t • r) r) t :=
    fun t ht=>(h1 _ (hm t ht)).comp_hasDerivAt t (affine_segment_derivative z r t)
  have hd2 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>DG (z+u • r) r) (DDG (z+t • r) r r) t := by
    intro t ht
    have h := (h2 _ (hm t ht)).comp_hasDerivAt t (affine_segment_derivative z r t)
    exact (ContinuousLinearMap.apply ℝ H r).hasFDerivAt.comp_hasDerivAt t h
  have hd3 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>DDG (z+u • r) r r) (DDDG (z+t • r) r r r) t := by
    intro t ht
    have line {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (f : E → V) (df : E →L[ℝ] V) (hf : HasFDerivAt f df (z + t • r)) :
        HasDerivAt (fun u : ℝ => f (z + u • r)) (df r) t :=
      hf.comp_hasDerivAt t (affine_segment_derivative z r t)
    have ev {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {f : ℝ → E →L[ℝ] V} {df : E →L[ℝ] V} (hf : HasDerivAt f df t) :
        HasDerivAt (fun u => f u r) (df r) t :=
      (ContinuousLinearMap.apply ℝ V r).hasFDerivAt.comp_hasDerivAt t hf
    have hline := line DDG (DDDG (z+t • r)) (h3 _ (hm t ht))
    have hap := ev (V := E →L[ℝ] H) hline
    exact (ContinuousLinearMap.apply ℝ H r).hasFDerivAt.comp_hasDerivAt t hap
  have H := sharp_third_remainder
    (fun t:ℝ=>G (z+t • r)) (fun t:ℝ=>DG (z+t • r) r)
    (fun t:ℝ=>DDG (z+t • r) r r) (fun t:ℝ=>DDDG (z+t • r) r r r)
    (M*‖r‖^3) 1 (mul_nonneg hM (pow_nonneg (norm_nonneg _) _))
    zero_le_one hd1 hd2 hd3 (fun t ht=>hb _ (hm t ht) r)
  simpa using H

end Segment

section ConditionalTaylor
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]

theorem classAverage_add (sigma : X→S) (mu : X→ℝ)
    (f g : X→H) (s : S) :
    classAverage sigma mu (fun x=>f x+g x) s =
      classAverage sigma mu f s+classAverage sigma mu g s := by
  unfold classAverage classSum
  rw [← smul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s <;> simp [he,smul_add]

def centerAtMap (nu : C→ℝ) (c : C) : (C→H)→ₗ[ℝ] H where
  toFun f := weightedCenter nu f c
  map_add' f g := by
    simp only [weightedCenter,weightedMean,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    abel
  map_smul' a f := by
    change weightedCenter nu (fun t=>a • f t) c=a • weightedCenter nu f c
    unfold weightedCenter weightedMean
    rw [smul_sub,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [smul_comm]

-- Conditional averaging and context centering commute on the ACTUAL
-- two-way table. No product assumption on the internal role law.
theorem rawQ_class_table (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (F : X→C→H) (s : S) (c : C) :
    rawQ sigma mu nu F s c =
      weightedCenter (classMass sigma mu)
        (fun t=>weightedCenter nu (classAverage sigma mu F t) c) s := by
  unfold rawQ
  congr 1
  funext t
  exact classAverage_linear sigma mu F (centerAtMap nu c) t

theorem zero_class_average_mean (sigma : X→S) (mu : X→ℝ)
    (r : X→E) (hm : ∀ s,classMass sigma mu s≠0)
    (hr : ∀ s,classAverage sigma mu r s=0) :
    weightedMean mu r=0 := by
  rw [← average_over_classes sigma mu r hm]
  simp [weightedMean,hr]

theorem mean_shift (mu : X→ℝ) (hm : ∑ x,mu x=1) (z : E) (r : X→E) :
    weightedMean mu (fun x=>z+r x)=z+weightedMean mu r := by
  unfold weightedMean
  simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hm,one_smul]

-- All class dependence of the fixed-value response after projection
-- comes from the actual Taylor remainder. The constant term may
-- depend on context; the linear term has zero class means.
theorem rawQ_taylor_cancel (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,classMass sigma mu s≠0)
    (r : X→E) (hr : ∀ s,classAverage sigma mu r s=0)
    (b : C→H) (L : C→E→ₗ[ℝ] H) (F rem : X→C→H)
    (he : ∀ x c,F x c=b c+L c (r x)+rem x c) :
    ∀ s c,rawQ sigma mu nu F s c=rawQ sigma mu nu rem s c := by
  have hp : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  have hc : ∀ s,classAverage sigma mu F s=b+classAverage sigma mu rem s := by
    intro s
    funext c
    classical
    have ev (W : X → C → H) : classAverage sigma mu W s c =
        classAverage sigma mu (fun x => W x c) s :=
      (classAverage_linear sigma mu W (LinearMap.proj c) s).symm
    rw [ev, Pi.add_apply, ev]
    have hF : (fun x=>F x c)=fun x=>b c+L c (r x)+rem x c := funext fun x=>he x c
    rw [hF,classAverage_add,classAverage_add,classAverage_linear,hr s,map_zero,add_zero]
    have hconst : classAverage sigma mu (fun _ : X=>b c) s=b c :=
      classAverage_class_function sigma mu (fun _ : S=>b c) s (hm s)
    rw [hconst]
  intro s c
  rw [rawQ_class_table,rawQ_class_table]
  have hcc : ∀ t,weightedCenter nu (classAverage sigma mu F t) c =
      weightedCenter nu (classAverage sigma mu rem t) c+weightedCenter nu b c := by
    intro t
    rw [hc t]
    have h := (centerAtMap (H:=H) nu c).map_add b (classAverage sigma mu rem t)
    change weightedCenter nu (b+classAverage sigma mu rem t) c =
      weightedCenter nu b c+weightedCenter nu (classAverage sigma mu rem t) c at h
    rw [h,add_comm]
  simp_rw [hcc]
  simpa using weightedCenter_affine (classMass sigma mu) hp
    (fun t=>weightedCenter nu (classAverage sigma mu rem t) c)
    (LinearMap.id : H→ₗ[ℝ] H) (weightedCenter nu b c) s

end ConditionalTaylor

section Moment
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def projectedTable (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (F : X→C→H) : ContentSpace S C H :=
  weightedL2 (classMass sigma mu) (weightedCenter (classMass sigma mu)
    (classAverage sigma mu (fun x=>contextCentered nu (F x))))

theorem projectedTable_coordinates (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (F : X→C→H) :
    projectedTable sigma mu nu F=
      weightedL2 (classMass sigma mu) (fun s=>weightedL2 nu (rawQ sigma mu nu F s)) := by
  unfold projectedTable
  apply congrArg (weightedL2 (classMass sigma mu))
  funext s
  exact rawQ_weighted_class_table sigma mu nu F s

theorem projectedTable_contraction (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s) (F : X→C→H) :
    ‖projectedTable sigma mu nu F‖≤weightedRMS mu (fun x=>weightedL2 nu (F x)) := by
  have hp : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  let f := fun x=>contextCentered nu (F x)
  change weightedRMS (classMass sigma mu)
    (weightedCenter (classMass sigma mu) (classAverage sigma mu f))≤_
  apply (weighted_center_contraction (classMass sigma mu) (fun s=>(hm s).le)
    hp (classAverage sigma mu f)).trans
  apply (conditional_average_contraction sigma mu f hmu hm).trans
  apply weightedRMS_sq_mono mu hmu
  intro x
  exact weighted_center_contraction nu hnu hnu1 (F x)

-- Exact factorization of the squared L2 remainder bound, retaining
-- the fourth moment of R, not a squared second moment.
/- Paper: Proposition 641 "Uniform estimate for all values" (Section 6.7). -/
theorem fourth_moment_table_bound (mu : X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hnu : ∀ c,0≤nu c)
    (r : X→E) (m : C→ℝ) (hm : ∀ c,0≤ m c) (rem : X→C→H)
    (hb : ∀ x c,‖rem x c‖≤ m c*‖r x‖^2/2) :
    weightedRMS mu (fun x=>weightedL2 nu (rem x)) ≤
      Real.sqrt (∑ c,nu c*m c^2)*Real.sqrt (∑ x,mu x*‖r x‖^4)/2 := by
  let A := ∑ c,nu c*m c^2
  let B := ∑ x,mu x*‖r x‖^4
  have hA : 0≤A := Finset.sum_nonneg (fun c _=>mul_nonneg (hnu c) (sq_nonneg _))
  have hB : 0≤B := Finset.sum_nonneg (fun x _=>mul_nonneg (hmu x) (pow_nonneg (norm_nonneg _) _))
  have hinner : ∀ x,‖weightedL2 nu (rem x)‖^2≤A*(‖r x‖^4/4) := by
    intro x
    change weightedRMS nu (rem x)^2≤_
    rw [weightedRMS_sq nu _ hnu]
    calc
      _ ≤ ∑ c,nu c*(m c*‖r x‖^2/2)^2 := by
        apply Finset.sum_le_sum
        intro c hc
        apply mul_le_mul_of_nonneg_left _ (hnu c)
        nlinarith [norm_nonneg (rem x c),hb x c,
          show 0≤ m c*‖r x‖^2/2 from div_nonneg (mul_nonneg (hm c) (sq_nonneg _)) (by norm_num)]
      _ = _ := by
        dsimp [A]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c hc
        ring
  have hs : weightedRMS mu (fun x=>weightedL2 nu (rem x))^2≤A*B/4 := by
    rw [weightedRMS_sq mu _ hmu]
    calc
      _ ≤ ∑ x,mu x*(A*(‖r x‖^4/4)) :=
        Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hinner x) (hmu x))
      _ = _ := by
        dsimp [B]
        rw [Finset.mul_sum,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  have hsqrt : (Real.sqrt A*Real.sqrt B/2)^2=A*B/4 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    norm_num
  have hpos : 0≤Real.sqrt A*Real.sqrt B/2 := by positivity
  nlinarith [weightedRMS_nonneg mu (fun x=>weightedL2 nu (rem x))]

end Moment

section ActualSC5
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- The center is in the physical domain by convexity and exact zero
-- conditional mean. This is not an extra center-validity postulate.
/- Paper: Proposition 641 "Uniform estimate for all values" (Section 6.7). -/
theorem actual_taylor_center_mem {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hc : ∀ c,Convex ℝ {z:E | (z,c)∈M.D})
    (t : Option S) (c : C) :
    (M.z0+M.value t,c)∈M.D := by
  let z := M.z0+M.value t
  have hmean : weightedMean mu (fun x=>z+M.residual x)=z := by
    rw [mean_shift mu hmu1,zero_class_average_mean sigma mu M.residual hm hR,add_zero]
  have hconv : (∑ x,mu x • (z+M.residual x))∈{v:E | (v,c)∈M.D} :=
    (hc c).sum_mem (fun x _=>hmu x) hmu1 (fun x _=>M.valid t x c)
  change weightedMean mu (fun x=>z+M.residual x)∈{v:E | (v,c)∈M.D} at hconv
  rw [hmean] at hconv
  exact hconv

-- All donor values including none, actual admissible reader, and
-- same physical residual. Derivative fields are the derivatives of G
-- on D. The C2-to-fields bridge uses differentiability on open D.
/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Proposition 641 "Uniform estimate for all values" (Section 6.7). -/
theorem taylor_fixed_value_regeneration {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hc : ∀ c,Convex ℝ {z:E | (z,c)∈M.D})
    (G : C→E→H) (DG : C→E→E→L[ℝ] H)
    (DDG : C→E→E→L[ℝ] (E→L[ℝ] H))
    (hG : ∀ c z (hz : (z,c)∈M.D),G c z=M.comp ⟨(z,c),hz⟩)
    (h1 : ∀ c z,(z,c)∈M.D→HasFDerivAt (G c) (DG c z) z)
    (h2 : ∀ c z,(z,c)∈M.D→HasFDerivAt (DG c) (DDG c z) z)
    (m : C→ℝ) (hM : ∀ c,0≤ m c)
    (hb : ∀ c z,(z,c)∈M.D→∀ v,‖DDG c z v v‖≤ m c*‖v‖^2)
    (t : Option S) :
    actualRegeneration M mu nu t≤
      Real.sqrt (∑ c,nu c*m c^2)*Real.sqrt (∑ x,mu x*‖M.residual x‖^4)/2 := by
  let z := M.z0+M.value t
  let W := mixedResponse M t
  let rem := fun x c=>W x c-G c z-DG c z (M.residual x)
  have hW : ∀ x c,W x c=G c (z+M.residual x) := by
    intro x c
    exact (hG c _ (M.valid t x c)).symm
  have hbound : ∀ x c,‖rem x c‖≤ m c*‖M.residual x‖^2/2 := by
    intro x c
    dsimp [rem]
    rw [hW x c]
    exact actual_second_segment {v:E | (v,c)∈M.D} (hc c) (G c) (DG c) (DDG c)
      z (M.residual x) (actual_taylor_center_mem M mu hmu hmu1 (fun s=>(hm s).ne') hR hc t c)
      (M.valid t x c) (h1 c) (h2 c) (m c) (hM c) (hb c)
  have hq := rawQ_taylor_cancel sigma mu nu hmu1 (fun s=>(hm s).ne')
    M.residual hR (fun c=>G c z) (fun c=>(DG c z).toLinearMap) W rem
    (fun x c=>by dsimp [rem]; abel)
  have heq : projectedTable sigma mu nu W=projectedTable sigma mu nu rem := by
    rw [projectedTable_coordinates,projectedTable_coordinates]
    apply congrArg (weightedL2 (classMass sigma mu))
    funext s
    apply congrArg (weightedL2 nu)
    funext c
    exact hq s c
  rw [← fixedContent_norm M mu nu t]
  change ‖projectedTable sigma mu nu W‖≤_
  rw [heq]
  exact (projectedTable_contraction sigma mu nu hmu hmu1 hnu hnu1 hm rem).trans
    (fourth_moment_table_bound mu nu hmu hnu M.residual m hM rem hbound)

end ActualSC5
end
end LTIntRelease.LTInt.P05
