/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Closure

namespace LTIntRelease.LTabs.A04
open scoped BigOperators ENNReal
open MeasureTheory Set
noncomputable section

section Prefix
open LTIntRelease.LTabs.A01
variable {E F : ℕ → Type*} {Θ : Type*}
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]

/-- Absolute position labels are preserved when restricting the stream.
    The proof uses equality of the permitted rows, not merely causality. -/
def natRowFamily
    (J : (n : ℕ) → Fin n → Finset ℕ)
    (w : (n : ℕ) → FamilyState E n × Θ → Fin n → ℕ → ℝ)
    (v : (n : ℕ) → FamilyState E n × Θ → (i : Fin n) → ℕ → F i.val)
    (n : ℕ) (z : FamilyState E n × Θ) : FamilyState F n :=
  fun i => kernel (J n i) (w n z i) (v n z i)

theorem natRow_prefix_consistent (cap : ℕ)
    (U : (n : ℕ) → Set (FamilyState E n × Θ))
    (J : (n : ℕ) → Fin n → Finset ℕ)
    (w : (n : ℕ) → FamilyState E n × Θ → Fin n → ℕ → ℝ)
    (v : (n : ℕ) → FamilyState E n × Θ → (i : Fin n) → ℕ → F i.val)
    (hU : ∀ m n (hm : 0 < m) (h : m≤n), n≤cap → ∀ z∈U n,
      (restrictPrefix h z.1,z.2)∈U m)
    (hJ : ∀ m n (hm : 0 < m) (h : m≤n), n≤cap → ∀ i : Fin m,
      J n (Fin.castLE h i)=J m i)
    (hrow : ∀ m n (hm : 0 < m) (h : m≤n), n≤cap → ∀ z∈U n,
      ∀ (i : Fin m) (j : ℕ),j∈J m i →
      w n z (Fin.castLE h i) j=w m (restrictPrefix h z.1,z.2) i j ∧
      v n z (Fin.castLE h i) j=v m (restrictPrefix h z.1,z.2) i j) :
    PrefixConsistentOn cap U (natRowFamily J w v) := by
  intro m n hm h hn z hz
  refine ⟨hU m n hm h hn z hz,?_⟩
  funext i
  change kernel (J n (Fin.castLE h i)) _ _ = kernel (J m i) _ _
  rw [hJ m n hm h hn i]
  exact kernel_congr _ _ _ _ _
    (fun j hj => (hrow m n hm h hn z hz i j hj).1)
    (fun j hj => (hrow m n hm h hn z hz i j hj).2)
end Prefix


section MeasureClosure
variable {I Y Z : Type*} [DecidableEq I]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]

theorem uniform_condition_exact (H J : Finset I) (p : I→Y)
    (B : Set Y) (hB : MeasurableSet B)
    (hH : H.Nonempty) (hJ : J.Nonempty)
    [DecidablePred (fun j=>p j∈B)]
    (hmask : H.filter (fun j=>p j∈B)=J) :
    let μ := atomic H p (fun _=>(1:ℝ)/(H.card:ℝ))
    let ν := atomic J p (fun _=>(1:ℝ)/(J.card:ℝ))
    μ B=ENNReal.ofReal ((J.card:ℝ)/(H.card:ℝ)) ∧
      (μ B)⁻¹ • μ.restrict B=ν := by
  dsimp only
  let μ := atomic H p (fun _=>(1:ℝ)/(H.card:ℝ))
  let ν := atomic J p (fun _=>(1:ℝ)/(J.card:ℝ))
  let c := ENNReal.ofReal ((J.card:ℝ)/(H.card:ℝ))
  have hr : μ.restrict B=c • ν :=
    normalized_restrict_uniform H J p B hB hH hJ hmask
  have hν : ν univ=1 := by
    change atomic J p (fun _=>(1:ℝ)/(J.card:ℝ)) univ=1
    have hc : (J.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hJ
    refine atomic_univ J p _ ⟨fun _ _ => by positivity, ?_⟩
    unfold mass
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc]
  have hmass : μ B=c := by
    have H1 := congrArg (fun m : Measure Y=>m univ) hr
    simpa [Measure.restrict_apply,Measure.smul_apply,hν] using H1
  have hpos : 0<(J.card:ℝ)/(H.card:ℝ) := by
    apply div_pos
    · exact_mod_cast Finset.card_pos.mpr hJ
    · exact_mod_cast Finset.card_pos.mpr hH
  refine ⟨hmass,?_⟩
  rw [hmass,hr,smul_smul,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,one_smul]

theorem condition_map (μ : Measure Y) (f : Y→Z) (hf : Measurable f)
    (B : Set Z) (hB : MeasurableSet B) :
    ((μ (f ⁻¹' B))⁻¹ • μ.restrict (f ⁻¹' B)).map f =
      ((μ.map f) B)⁻¹ • (μ.map f).restrict B := by
  rw [Measure.map_smul,map_restrict_compatible μ f hf B hB,Measure.map_apply hf hB]

theorem normalized_density_probability (J : Finset I) (hJ : J.Nonempty)
    (p : I→Y) (m : I→ℝ) (w : Y→ℝ) (hm : ∀ j∈J,0 < m j)
    (hw : ∀ j∈J,0<w (p j)) (hwm : Measurable w) :
    IsProbabilityMeasure ((ENNReal.ofReal (mass J (fun j=>m j*w (p j)))⁻¹) •
      (atomic J p m).withDensity (fun y=>ENNReal.ofReal (w y))) := by
  have hpos : ∀ j∈J,0 < m j*w (p j) := fun j hj=>mul_pos (hm j hj) (hw j hj)
  rw [normalized_density J p m w hwm (fun j hj=>(hm j hj).le)
    (fun j hj=>(hw j hj).le) (mass_pos J hJ _ hpos)]
  exact ⟨atomic_univ _ _ _ (weight_prob _ hJ _ hpos)⟩
end MeasureClosure

section SubtypeNorms
variable {I : Type*} [DecidableEq I]

theorem allowed_probability (J : Finset I) (a : I→ℝ) (ha : ProbRow J a) :
    ProbRow (Finset.univ : Finset {j // j∈J}) (fun j=>a j.val) := by
  refine ⟨fun j _=>ha.1 j.val j.property,?_⟩
  unfold mass
  change (∑ j : {j // j∈J}, a j.val)=1
  simpa only [Finset.univ_eq_attach,Finset.sum_attach] using ha.2

theorem allowed_cross_norm (J : Finset I) (a : I→ℝ) (ha : ProbRow J a)
    (h : {j // j∈J}→ℝ) :
    (∑ j : {j // j∈J},|jacobian (fun k : {j // j∈J}=>a k.val) h j|)≤‖h‖ :=
  jacobian_cross_bound _ h (allowed_probability J a ha)

theorem allowed_euclidean_norm (J : Finset I) (hJ : J.Nonempty)
    (a : I→ℝ) (ha : ProbRow J a) :
    ‖euclideanJacobian (fun j : {j // j∈J}=>a j.val)‖≤1/2 := by
  letI : Nonempty {j // j∈J} := by
    obtain ⟨j,hj⟩ := hJ
    exact ⟨⟨j,hj⟩⟩
  exact euclideanJacobian_bound _ Finset.univ_nonempty (allowed_probability J a ha)
end SubtypeNorms

section ScalarReuse
variable {I : Type} [DecidableEq I]

theorem kernel_mean_bridge (J : Finset I) (w v : I→ℝ) :
    kernel J w v=LTIntRelease.Propagation.mean J w v := by
  unfold kernel avg weight mass LTIntRelease.Propagation.mean
  simp only [smul_eq_mul,div_mul_eq_mul_div,Finset.sum_div]

theorem scalar_softmax_deriv_bridge (J : Finset I) (hJ : J.Nonempty)
    (u v : I→ℝ→ℝ) (du dv : I→ℝ)
    (hu : ∀ j∈J,HasDerivAt (u j) (du j) 0)
    (hv : ∀ j∈J,HasDerivAt (v j) (dv j) 0) :
    HasDerivAt (fun t=>attend J (fun j=>u j t) (fun j=>v j t))
      (avg J (soft J (fun j=>u j 0)) dv+
       avg J (soft J (fun j=>u j 0))
         (fun j=>du j*(v j 0-attend J (fun k=>u k 0) (fun k=>v k 0)))) 0 := by
  have H := LTIntRelease.Propagation.softmax_mean_deriv_moving J u v du dv hJ hu hv
  have he : ∀ t,attend J (fun j=>u j t) (fun j=>v j t)=
      LTIntRelease.Propagation.mean J (fun j=>Real.exp (u j t)) (fun j=>v j t) :=
    fun t=>kernel_mean_bridge J _ _
  convert H using 1
  · funext t; exact he t
  · rw [he 0]
    unfold avg soft weight mass LTIntRelease.weight LTIntRelease.normalizer
    simp only [smul_eq_mul,mul_add,Finset.sum_add_distrib,add_comm]

end ScalarReuse

section JointChain
variable {E Q K R P Z F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The four partial derivatives are restrictions of one Fréchet derivative.
    The common direction is retained throughout the composite score. -/
theorem score_four_chain
    (S : Q × K × R × P → ℝ)
    (DS : (Q × K × R × P) →L[ℝ] ℝ)
    (q : E→Q) (k : E→K) (r : E→R) (p : E→P)
    (dq : E→L[ℝ] Q) (dk : E→L[ℝ] K) (dr : E→L[ℝ] R) (dp : E→L[ℝ] P)
    (x : E) (hS : HasFDerivAt S DS (q x,k x,r x,p x))
    (hq : HasFDerivAt q dq x) (hk : HasFDerivAt k dk x)
    (hr : HasFDerivAt r dr x) (hp : HasFDerivAt p dp x) :
    ∃ D : E→L[ℝ] ℝ,
      HasFDerivAt (fun y=>S (q y,k y,r y,p y)) D x ∧
      ∀ h,D h=DS (dq h,0,0,0)+DS (0,dk h,0,0)+
        DS (0,0,dr h,0)+DS (0,0,0,dp h) := by
  refine ⟨DS.comp (dq.prod (dk.prod (dr.prod dp))),
    hS.comp x (hq.prodMk (hk.prodMk (hr.prodMk hp))),?_⟩
  intro h
  change DS (dq h,dk h,dr h,dp h)=_
  rw [← map_add,← map_add,← map_add]
  congr 1
  simp

theorem log_potential_chain
    (W : ℝ × Z × P→ℝ) (DW : (ℝ × Z × P)→L[ℝ] ℝ)
    (s : E→ℝ) (z : E→Z) (p : E→P)
    (ds : E→L[ℝ] ℝ) (dz : E→L[ℝ] Z) (dp : E→L[ℝ] P) (x : E)
    (hW : HasFDerivAt W DW (s x,z x,p x)) (hpos : 0<W (s x,z x,p x))
    (hs : HasFDerivAt s ds x) (hz : HasFDerivAt z dz x) (hp : HasFDerivAt p dp x) :
    ∃ D : E→L[ℝ] ℝ,
      HasFDerivAt (fun y=>Real.log (W (s y,z y,p y))) D x ∧
      ∀ h,D h=(DW (ds h,0,0)+DW (0,dz h,0)+DW (0,0,dp h))/
        W (s x,z x,p x) := by
  have H := (hW.comp x (hs.prodMk (hz.prodMk hp))).log hpos.ne'
  refine ⟨_,H,?_⟩
  intro h
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,smul_eq_mul,Function.comp_apply]
  rw [← map_add,← map_add]
  have he : (ds h,dz h,dp h)=(ds h,0,0)+(0,dz h,0)+(0,0,dp h) := by simp
  rw [he]
  ring

theorem position_apply_chain
    (R : E→Q→L[ℝ] F) (dR : E→L[ℝ] Q→L[ℝ] F)
    (q : E→Q) (dq : E→L[ℝ] Q) (x : E)
    (hR : HasFDerivAt R dR x) (hq : HasFDerivAt q dq x) :
    ∃ D : E→L[ℝ] F,
      HasFDerivAt (fun y=>R y (q y)) D x ∧
      ∀ h,D h=R x (dq h)+dR h (q x) := by
  obtain ⟨D,hD,hformula⟩ := affine_hasFDerivAt R dR q dq (fun _=>0)
    (0:E→L[ℝ] F) x hR hq (hasFDerivAt_const _ _)
  exact ⟨D,by simpa using hD,fun h=>by simpa using hformula h⟩

theorem variable_scale_score_chain (B : Q→L[ℝ] K→L[ℝ] ℝ)
    (q : E→Q) (k : E→K) (c b : E→ℝ)
    (dq : E→L[ℝ] Q) (dk : E→L[ℝ] K) (dc db : E→L[ℝ] ℝ) (x : E)
    (hq : HasFDerivAt q dq x) (hk : HasFDerivAt k dk x)
    (hc : HasFDerivAt c dc x) (hb : HasFDerivAt b db x) :
    ∃ D : E→L[ℝ] ℝ,
      HasFDerivAt (fun y=>c y*B (q y) (k y)+b y) D x ∧
      ∀ h,D h=c x*(B (dq h) (k x)+B (q x) (dk h))+
        dc h*B (q x) (k x)+db h := by
  have H := ((B.hasFDerivAt.comp x hq).clm_apply hk)
  have HH := (hc.mul H).add hb
  refine ⟨_,HH,?_⟩
  intro h
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply]
  ring

theorem variable_scale_delta (B : Q→L[ℝ] K→L[ℝ] ℝ)
    (q q' : Q) (k k' : K) (c c' b b' : ℝ) :
    c'*B q' k'+b'-(c*B q k+b)=
      c*(B (q'-q) k+B q (k'-k)+B (q'-q) (k'-k))+
      (c'-c)*B q' k'+(b'-b) := by
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  ring

end JointChain

section FiniteClosure
variable {I F : Type*} [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem attend_log_kernel (J : Finset I) (w : I→ℝ) (v : I→F)
    (hw : ∀ j∈J,0<w j) : attend J (logits w) v=kernel J w v :=
  avg_congr J _ _ _ _ (fun j hj=>soft_log J w hw j hj) (fun _ _=>rfl)

theorem positive_kernel_joint_bound (J : Finset I) (hJ : J.Nonempty)
    (w w' : I→ℝ) (v v' : I→F)
    (hw : ∀ j∈J,0<w j) (hw' : ∀ j∈J,0<w' j)
    (D D' B : ℝ) (hD : DiameterBound J v D) (hD' : DiameterBound J v' D')
    (hB : ∀ j∈J,‖v' j-v j‖≤B) :
    ‖kernel J w' v'-kernel J w v‖≤B+min D D'*
        min 1 (LTIntRelease.LTabs.A03.oscillation J hJ
          (fun j=>Real.log (w' j)-Real.log (w j))/4) := by
  rw [← attend_log_kernel J w v hw,← attend_log_kernel J w' v' hw']
  have H := finite_joint_bound J hJ (logits w)
    (fun j=>Real.log (w' j)-Real.log (w j)) v v' D D' B hD hD' hB
  have he : (fun j=>logits w j+(Real.log (w' j)-Real.log (w j)))=logits w' := by
    funext j
    unfold logits
    ring
  rwa [he] at H

theorem rate_constant_values (J : Finset I) (a h : I→ℝ) (v : F)
    (ha : ProbRow J a) : avg J (rate J a h) (fun _=>v)=0 := by
  unfold avg
  rw [← Finset.sum_smul,← mass,rate_mass J a h ha.2,zero_smul]
end FiniteClosure

section MassClosure
variable {I : Type*} [DecidableEq I]
theorem osc_pair_bound (J : Finset I) (hJ : J.Nonempty) (s : I→ℝ)
    (D : ℝ) (hD : LTIntRelease.LTabs.A03.oscillation J hJ s≤D)
    (j : I) (hj : j∈J) (k : I) (hk : k∈J) : |s j-s k|≤D := by
  have hj1 := LTIntRelease.LTabs.A03.finiteMin_le J hJ s j hj
  have hj2 := LTIntRelease.LTabs.A03.le_finiteMax J hJ s j hj
  have hk1 := LTIntRelease.LTabs.A03.finiteMin_le J hJ s k hk
  have hk2 := LTIntRelease.LTabs.A03.le_finiteMax J hJ s k hk
  unfold LTIntRelease.LTabs.A03.oscillation at hD
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bounded_osc_weight (J : Finset I) (hJ : J.Nonempty) (s : I→ℝ)
    (D : ℝ) (hD : 0≤D) (hs : LTIntRelease.LTabs.A03.oscillation J hJ s≤D)
    (t : I) (ht : t∈J) :
    (1+((J.erase t).card:ℝ)*Real.exp D)⁻¹≤soft J s t ∧
    soft J s t≤(1+((J.erase t).card:ℝ)*Real.exp (-D))⁻¹ ∧
    soft J s t≤Real.exp D/(J.card:ℝ) :=
  ⟨(bounded_weight J t ht s D hD (fun j hj=>osc_pair_bound J hJ s D hs j hj t ht)).1,
   (bounded_weight J t ht s D hD (fun j hj=>osc_pair_bound J hJ s D hs j hj t ht)).2,
   bounded_weight_card J t ht s D hD (fun j hj=>osc_pair_bound J hJ s D hs j hj t ht)⟩

theorem bounded_abs_weight_card (J : Finset I) (s : I→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ j∈J,|s j|≤B) (t : I) (ht : t∈J) :
    soft J s t≤Real.exp (2*B)/(J.card:ℝ) := by
  apply bounded_weight_card J t ht s (2*B) (by linarith)
  intro j hj
  exact (abs_sub _ _).trans (by linarith [hs j hj,hs t ht])

theorem target_mass_change_example :
    soft ({0,1}:Finset ℕ) (fun _=>0) 0 <
      soft ({0,1,2}:Finset ℕ) (fun j=>if j=0 then 10 else 0) 0 := by
  have h0 : soft ({0,1}:Finset ℕ) (fun _=>0) 0=1/2 := by norm_num [soft,weight,mass]
  have h1 : soft ({0,1,2}:Finset ℕ) (fun j=>if j=0 then 10 else 0) 0=
      Real.exp 10/(Real.exp 10+2) := by norm_num [soft,weight,mass] <;> ring
  rw [h0,h1]
  have he : 2<Real.exp (10:ℝ) := by
    have H := Real.add_one_le_exp (10:ℝ)
    linarith
  apply (div_lt_div_iff₀ (by norm_num) (by positivity)).2
  linarith

/-- A uniform bound across a declared family; cardinality remains that of each
    row rather than that of the whole input. -/
theorem family_bounded_weights {A : Type*} (J : A→Finset I)
    (s : A→I→ℝ) (D : ℝ) (hD : 0≤D)
    (h : ∀ a j k,j∈J a→k∈J a→|s a j-s a k|≤D) :
    ∀ a t,t∈J a→soft (J a) (s a) t≤Real.exp D/((J a).card:ℝ) := by
  intro a t ht
  exact bounded_weight_card _ t ht _ D hD (fun j hj=>h a j t hj ht)

end MassClosure

theorem parameter_local_bound {I F : Type*} [DecidableEq I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : Finset I) (a : I→ℝ) (ha : ProbRow J a)
    (v dv : I→F) (h d LV LI LK LQ LP UP : I→ℝ) (q p : ℝ)
    (hd : ∀ j∈J,0≤d j) (hq:0≤q) (hp:0≤p)
    (hV:∀ j∈J,0≤LV j) (hI:∀ j∈J,0≤LI j)
    (hK:∀ j∈J,0≤LK j) (hQ:∀ j∈J,0≤LQ j)
    (hP:∀ j∈J,0≤LP j) (hU:∀ j∈J,0≤UP j)
    (hv:∀ j∈J,‖dv j‖≤LV j*d j+LI j*q+LP j*p)
    (hu:∀ j∈J,|h j|≤LQ j*q+LK j*d j+UP j*p) :
    ‖avg J a dv+avg J a (fun j=>h j • (v j-avg J a v))‖≤
      (∑ j∈J,a j*(LI j+‖v j-avg J a v‖*LQ j))*q+
      (∑ j∈J,a j*(LV j+‖v j-avg J a v‖*LK j)*d j)+
      (∑ j∈J,a j*(LP j+‖v j-avg J a v‖*UP j))*p := by
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_avg_le J a dv ha.1
  have h2 := norm_avg_le J a (fun j=>h j • (v j-avg J a v)) ha.1
  have h3 : (∑ j∈J,a j*‖dv j‖)≤∑ j∈J,a j*(LV j*d j+LI j*q+LP j*p) :=
    Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hv j hj) (ha.1 j hj))
  have h4 : (∑ j∈J,a j*‖h j • (v j-avg J a v)‖)≤
      ∑ j∈J,a j*((LQ j*q+LK j*d j+UP j*p)*‖v j-avg J a v‖) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hu j hj) (norm_nonneg _)) (ha.1 j hj)
  have he : (∑ j∈J,a j*(LV j*d j+LI j*q+LP j*p))+
      (∑ j∈J,a j*((LQ j*q+LK j*d j+UP j*p)*‖v j-avg J a v‖)) =
      (∑ j∈J,a j*(LI j+‖v j-avg J a v‖*LQ j))*q+
      (∑ j∈J,a j*(LV j+‖v j-avg J a v‖*LK j)*d j)+
      (∑ j∈J,a j*(LP j+‖v j-avg J a v‖*UP j))*p := by
    simp_rw [Finset.sum_mul]
    repeat rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  linarith

section Heterogeneous
variable {H : Type*} [Fintype H] [DecidableEq H]
variable {P : H→Type*} [∀ h,NormedAddCommGroup (P h)] [∀ h,NormedSpace ℝ (P h)]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def injectHead (h : H) : P h→L[ℝ] ((k : H)→P k) :=
  ContinuousLinearMap.single ℝ P h

theorem output_heterogeneous_sum (O : ((h : H)→P h)→L[ℝ] Y)
    (x : (h : H)→P h) :
    O x=∑ h : H,O (injectHead h (x h)) := by
  rw [← map_sum]
  congr 1
  funext j
  simp [injectHead,Finset.sum_apply]

theorem output_heterogeneous_bound (O : ((h : H)→P h)→L[ℝ] Y)
    (x : (h : H)→P h) :
    ‖O x‖≤∑ h : H,‖O.comp (injectHead h)‖*‖x h‖ := by
  rw [output_heterogeneous_sum O x]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum (fun h _=>(O.comp (injectHead h)).le_opNorm (x h))
end Heterogeneous

section ActualConfig
open LTIntRelease.LTabs.A02.Modern
open LTIntRelease.Literature.ModernCausal.DenseHeads (PositionOp posEval)

/-- One constructor for dense self-inclusive attention.  The RoPE maps are
    supplied on their original typed slots; no new transformer implementation. -/
def denseConfig {n q h g : ℕ} (grp : Fin h→Fin g)
    (rq : Fin h→PositionOp q) (rk : Fin g→PositionOp q) :
    AttentionConfig n q h g where
  group := grp
  allowed := fun i=>Finset.univ.filter (fun j=>j ≤ i)
  allowed_nonempty := fun i=>⟨i,by simp⟩
  allowed_causal := fun i j hj=>(Finset.mem_filter.mp hj).2
  qPos := rq
  kPos := rk
  qNorm := fun _=>id
  kNorm := fun _=>id
  scale := 1/Real.sqrt (q:ℝ)
  scoreBias := fun _ _ _=>0

theorem denseConfig_bridge {n q v h g : ℕ}
    (grp : Fin h→Fin g) (rq : Fin h→PositionOp q) (rk : Fin g→PositionOp q)
    (Q : Fin h→Fin n→Vec q) (K : Fin g→Fin n→Vec q) (V : Fin g→Fin n→Vec v)
    (a : Fin h) (i : Fin n) :
    (evalTrace (denseConfig grp rq rk) Q K V).Z i a =
      attend (Finset.univ.filter (fun j : Fin n=>j ≤ i))
        (fun j=>(1/Real.sqrt (q:ℝ))*dot (posEval (rq a) i.val (Q a i))
          (posEval (rk (grp a)) j.val (K (grp a) j))) (V (grp a)) := by
  unfold evalTrace attend avg
  dsimp only
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ i := (Finset.mem_filter.mp hj).2
  simp [denseConfig,LTIntRelease.LTabs.A02.Modern.maskedWeight,hj,hj',soft,weight,mass,
    LTIntRelease.dot,LTIntRelease.LTabs.A02.Modern.dot]

theorem dense_mha_slots {n q h : ℕ} (rq rk : Fin h→PositionOp q)
    (a : Fin h) :
    (denseConfig (n:=n) id rq rk).group a=a := rfl

theorem dense_gqa_slots {n q h g : ℕ} (grp : Fin h→Fin g)
    (rq : Fin h→PositionOp q) (rk : Fin g→PositionOp q)
    (a b : Fin h) (he:grp a=grp b) :
    (denseConfig (n:=n) grp rq rk).group a=
      (denseConfig (n:=n) grp rq rk).group b := he

theorem dense_mqa_slots {n q h : ℕ} (rq : Fin h→PositionOp q)
    (rk : Fin 1→PositionOp q) (a b : Fin h) :
    (denseConfig (n:=n) (fun _=>0) rq rk).group a=
      (denseConfig (n:=n) (fun _=>0) rq rk).group b := rfl

end ActualConfig

section CausalWitness
open LTIntRelease.LTabs.A01
theorem causalScalarHead_causal :
    PrefixCausalOn (Θ:=Unit) (Set.univ : Set ((Fin 2→ℝ) × Unit))
      (fun z=>causalScalarHead z.1) := by
  intro x y hx hy hθ i h
  unfold causalScalarHead attend
  apply avg_congr
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    unfold soft weight mass
    beta_reduce
    rw [h i le_rfl,h j hj']
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k (Finset.mem_filter.mp hk).2]
  · intro j hj
    exact h j (Finset.mem_filter.mp hj).2

theorem causalScalarHead_not_two_bound :
    ¬ ∃ L : ℝ,0≤L ∧ ∀ x y : Fin 2→ℝ,
      twoPos (causalScalarHead x-causalScalarHead y)≤L*twoPos (x-y) := by
  rintro ⟨L,hL,h⟩
  apply causalScalar_not_lipschitz
  refine ⟨⟨L*Real.sqrt 2,by positivity⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simp only [dist_eq_norm,NNReal.coe_mk]
  calc
    _ ≤ twoPos (causalScalarHead x-causalScalarHead y) := max_le_two _
    _ ≤ L*twoPos (x-y) := h x y
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (two_le_sqrt_n_max _) hL
end CausalWitness

end
end LTIntRelease.LTabs.A04
