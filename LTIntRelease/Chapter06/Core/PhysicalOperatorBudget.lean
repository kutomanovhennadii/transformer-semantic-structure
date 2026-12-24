/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Lemma 647. -/
import LTIntRelease.Chapter06.Core.PortMomentsHessian

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section BudgetAssembly

variable {X C I H : Type*} [Fintype X] [Fintype C] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem nested_RMS_sq (mu : X→ℝ) (nu : C→ℝ)
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (F : X→C→H) :
    weightedRMS mu (fun x=>weightedL2 nu (F x))^2=
      ∑ x,mu x*∑ c,nu c*‖F x c‖^2 := by
  rw [weightedRMS_sq _ _ hm]
  apply Finset.sum_congr rfl
  intro x hx
  change mu x*weightedRMS nu (F x)^2=_
  rw [weightedRMS_sq _ _ hn]

theorem nested_RMS_commute (mu : X→ℝ) (nu : C→ℝ)
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (F : X→C→H) :
    weightedRMS mu (fun x=>weightedL2 nu (F x))=
      weightedRMS nu (fun c=>weightedL2 mu (fun x=>F x c)) := by
  have hs : weightedRMS mu (fun x=>weightedL2 nu (F x))^2=
      weightedRMS nu (fun c=>weightedL2 mu (fun x=>F x c))^2 := by
    rw [nested_RMS_sq mu nu hm hn F,nested_RMS_sq nu mu hn hm (fun c x=>F x c)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro x hx
    ring
  nlinarith [weightedRMS_nonneg mu (fun x=>weightedL2 nu (F x)),
    weightedRMS_nonneg nu (fun c=>weightedL2 mu (fun x=>F x c))]

theorem nested_RMS_sqrt (mu : X→ℝ) (nu : C→ℝ)
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (F : X→C→H) :
    Real.sqrt (∑ x,mu x*∑ c,nu c*‖F x c‖^2)=
      weightedRMS mu (fun x=>weightedL2 nu (F x)) := by
  rw [← nested_RMS_sq mu nu hm hn F,Real.sqrt_sq (weightedRMS_nonneg _ _)]

-- Covers natural and mixed budgets with the same K_ij and S_i.
-- a = 1/sqrt(mu0) or 2/sqrt(mu0), respectively.

theorem block_budget_from_max_RMS
    (mu : X→ℝ) (nu : C→ℝ) (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (K : I→I→C→ℝ) (hK : ∀ i j c,0≤K i j c)
    (S : I→ℝ) (hS : ∀ i,0≤S i)
    (a : ℝ) (ha : 0≤a) (v : I→X→ℝ) (hv : ∀ i x,0≤v i x)
    (hmax : ∀ i x,v i x≤a*S i)
    (hRMS : ∀ i,weightedRMS mu (v i)≤S i)
    (F : X→C→H)
    (hb : ∀ x c,‖F x c‖≤(1/2:ℝ)*∑ i,∑ j,K i j c*v i x*v j x) :
    weightedRMS mu (fun x=>weightedL2 nu (F x))≤
      a/2*weightedRMS nu (fun c=>∑ i,∑ j,K i j c*S i*S j) := by
  let B := fun c=>∑ i,∑ j,K i j c*weightedRMS mu (fun x=>v i x*v j x)
  let T := fun c=>∑ i,∑ j,K i j c*S i*S j
  have hB : ∀ c,0≤B c := fun c=>Finset.sum_nonneg (fun i _=>
    Finset.sum_nonneg (fun j _=>mul_nonneg (hK i j c) (weightedRMS_nonneg _ _)))
  have hT : ∀ c,0≤T c := fun c=>Finset.sum_nonneg (fun i _=>
    Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (hK i j c) (hS i)) (hS j)))
  have hmoment : ∀ i j,weightedRMS mu (fun x=>v i x*v j x)≤a*S i*S j :=
    fun i j=>product_moment_max_RMS mu hm (v i) (v j) (a*S i) (S j)
      (mul_nonneg ha (hS i)) (hS j) (hv i) (hv j) (hmax i) (hRMS j)
  have hrow : ∀ c,B c≤a*T c := by
    intro c
    unfold B T
    calc
      _ ≤ ∑ i,∑ j,K i j c*(a*S i*S j) :=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>
          mul_le_mul_of_nonneg_left (hmoment i j) (hK i j c)))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hnrm := weightedRMS_sq_mono nu hn B (fun c=>a*T c) (fun c=>by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hB c),
      abs_of_nonneg (mul_nonneg ha (hT c))] using hrow c)
  change weightedRMS nu B≤weightedRMS nu (fun c=>a • T c) at hnrm
  rw [weightedRMS_const_smul,abs_of_nonneg ha] at hnrm
  rw [nested_RMS_commute mu nu hm hn F]
  have hb0 := block_remainder_RMS_bound mu nu hm hn K hK v hv F hb
  change _≤(1/2:ℝ)*weightedRMS nu B at hb0
  have h := hb0.trans (mul_le_mul_of_nonneg_left hnrm (by norm_num : 0≤(1/2:ℝ)))
  change _≤a/2*weightedRMS nu T
  linarith

end BudgetAssembly

section PhysicalBudget

variable {X S C I E V H : Type*}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Explicit reconstruction of the global perturbation from the physical
-- port projections and embeddings is required. K is a bound on the
-- actual Hessian of G on the declared radial segments, not a fitted K.

theorem actual_block_taylor_remainder {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (P : I→E→ₗ[ℝ] V) (B : I→V→ₗ[ℝ] E)
    (hdecomp : ∀ v:E,v=∑ i,B i (P i v))
    (G : C→E→H) (DG : C→E→E→L[ℝ] H)
    (DDG : C→E→E→L[ℝ] (E→L[ℝ] H))
    (hG : ∀ c z (hz : (z,c)∈M.D),G c z=M.comp ⟨(z,c),hz⟩)
    (hseg : ∀ s x c t,t∈Icc (0:ℝ) 1→
      (M.z0+t • (M.value (some s)+M.residual x),c)∈M.D)
    (h1 : ∀ c z,(z,c)∈M.D→HasFDerivAt (G c) (DG c z) z)
    (h2 : ∀ c z,(z,c)∈M.D→HasFDerivAt (DG c) (DDG c z) z)
    (K : I→I→C→ℝ) (hK : ∀ i j c,0≤K i j c)
    (hB : ∀ c z,(z,c)∈M.D→∀ i j (u v : V),
      ‖DDG c z (B i u) (B j v)‖≤K i j c*‖u‖*‖v‖) :
    ∀ s x c,
      ‖mixedResponse M (some s) x c-
        (G c M.z0+DG c M.z0 (M.value (some s)+M.residual x))‖≤
        (1/2:ℝ)*∑ i,∑ j,K i j c*
          ‖P i (M.value (some s)+M.residual x)‖*
          ‖P j (M.value (some s)+M.residual x)‖ := by
  intro s x c
  let v := M.value (some s)+M.residual x
  have he : (M.z0+v,c)∈M.D := by
    simpa [v,add_assoc] using M.valid (some s) x c
  have hval : mixedResponse M (some s) x c=G c (M.z0+v) := by
    rw [hG c _ he]
    unfold mixedResponse
    congr 1
    apply Subtype.ext
    simp [v,add_assoc]
  rw [hval]
  have hh := block_second_remainder_on_segment (G c) (DG c) (DDG c) M.z0 v
    (fun i=>B i (P i v)) (hdecomp v)
    (fun t ht=>h1 c _ (hseg s x c t ht))
    (fun t ht=>h2 c _ (hseg s x c t ht))
    (fun i j=>K i j c) (fun i j=>hK i j c)
    (fun i=>‖P i v‖) (fun i=>norm_nonneg _)
    (fun t ht i j=>hB c _ (hseg s x c t ht) i j (P i v) (P j v))
  have heq : G c (M.z0+v)-(G c M.z0+DG c M.z0 v)=
      G c (M.z0+v)-G c M.z0-DG c M.z0 v := by abel
  rw [heq]
  exact hh

-- The two natural/mixed port moment estimates are applied with
-- the original example weights and the independent product weights.

/- Paper: Lemma 647 "Common affine approximation" (Section 6.7). -/
theorem actual_P052 {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (mu0 : ℝ) (h0 : 0< mu0) (hmin : ∀ x,mu0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (P : I→E→ₗ[ℝ] V)
    (K : I→I→C→ℝ) (hK : ∀ i j c,0≤K i j c)
    (b : C→H) (A : C→E→ₗ[ℝ] H)
    (hrem : ∀ s x c,‖mixedResponse M (some s) x c-
      (b c+A c (M.z0+M.value (some s)+M.residual x))‖≤
        (1/2:ℝ)*∑ i,∑ j,K i j c*
          ‖P i (M.value (some s)+M.residual x)‖*
          ‖P j (M.value (some s)+M.residual x)‖) :
    let S := fun i=>weightedRMS mu (fun x=>P i (M.actual x-M.z0))
    let B0 := 1/(2*Real.sqrt mu0)*
      weightedRMS nu (fun c=>∑ i,∑ j,K i j c*S i*S j)
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2)+3*B0 := by
  dsimp only
  let hmu : ∀ x,0≤ mu x := fun x=>h0.le.trans (hmin x)
  let q := fun yx : X×X=>mu yx.1*mu yx.2
  have hq : ∀ yx,0≤q yx := fun yx=>mul_nonneg (hmu yx.1) (hmu yx.2)
  let Z := fun i x=>P i (M.actual x-M.z0)
  let J := fun i s=>P i (M.value (some s))
  let R := fun i x=>P i (M.residual x)
  let S := fun i=>weightedRMS mu (Z i)
  let T := weightedRMS nu (fun c=>∑ i,∑ j,K i j c*S i*S j)
  let B0 := 1/(2*Real.sqrt mu0)*T
  have hZ : ∀ i x,Z i x=J i (sigma x)+R i x := by
    intro i x
    dsimp [Z,J,R]
    rw [M.natural_eq]
    have he : M.z0+M.value (some (sigma x))+M.residual x-M.z0=
        M.value (some (sigma x))+M.residual x := by abel
    rw [he,map_add]
  have hR0 : ∀ i s,classAverage sigma mu (R i) s=0 := by
    intro i s
    dsimp [R]
    rw [classAverage_linear,hR s,map_zero]
  have hmax := fun i=>port_natural_mixed_max mu sigma hmu1 hm mu0 h0 hmin
    (J i) (R i) (Z i) (hZ i) (hR0 i)
  let N := fun x c=>naturalResponse M x c-(b c+A c (M.actual x))
  let W := fun yx : X×X=>fun c=>mixedResponse M (some (sigma yx.1)) yx.2 c-
    (b c+A c (M.z0+M.value (some (sigma yx.1))+M.residual yx.2))
  have hN : ∀ x c,‖N x c‖≤(1/2:ℝ)*∑ i,∑ j,K i j c*‖Z i x‖*‖Z j x‖ := by
    intro x c
    have hh := hrem (sigma x) x c
    rw [mixed_natural_diagonal,← M.natural_eq] at hh
    simpa [N,Z,hZ,J,R,map_add] using hh
  have hW : ∀ yx c,‖W yx c‖≤(1/2:ℝ)*∑ i,∑ j,K i j c*
      ‖J i (sigma yx.1)+R i yx.2‖*‖J j (sigma yx.1)+R j yx.2‖ := by
    intro yx c
    simpa [W,J,R,map_add] using hrem (sigma yx.1) yx.2 c
  have hnB := block_budget_from_max_RMS mu nu hmu hn K hK S
    (fun i=>weightedRMS_nonneg _ _) (1/Real.sqrt mu0) (by positivity)
    (fun i x=>‖Z i x‖) (fun i x=>norm_nonneg _)
    (fun i x=>by simpa [S,div_eq_mul_inv,mul_comm] using (hmax i).1 x)
    (fun i=>by rw [weightedRMS_norm_table mu hmu]) N hN
  have hwB := block_budget_from_max_RMS q nu hq hn K hK S
    (fun i=>weightedRMS_nonneg _ _) (2/Real.sqrt mu0) (by positivity)
    (fun i yx=>‖J i (sigma yx.1)+R i yx.2‖) (fun i yx=>norm_nonneg _)
    (fun i yx=>by
      simpa [S,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using (hmax i).2 yx.2 yx.1)
    (fun i=>by rw [weightedRMS_norm_table q hq,
      port_mixed_RMS_eq mu sigma hmu hmu1 hm (J i) (R i) (Z i) (hZ i) (hR0 i)]) W hW
  have hN' : Real.sqrt (∑ x,mu x*∑ c,nu c*‖N x c‖^2)≤B0 := by
    rw [nested_RMS_sqrt mu nu hmu hn N]
    have he : (1/Real.sqrt mu0)/2*T=B0 := by dsimp [B0]; ring
    exact he ▸ hnB
  have hW' : Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*‖W (y,x) c‖^2)≤2*B0 := by
    have he : (∑ yx,q yx*∑ c,nu c*‖W yx c‖^2)=
        ∑ y,mu y*∑ x,mu x*∑ c,nu c*‖W (y,x) c‖^2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [q]
      ring
    rw [← he,nested_RMS_sqrt q nu hq hn W]
    have he' : (2/Real.sqrt mu0)/2*T=2*B0 := by dsimp [B0]; ring
    exact he' ▸ hwB
  have hh := actual_P051 M mu nu target hmu hmu1 hn hm hR b A B0 (2*B0) hN' hW'
  change _≤_+3*B0
  linarith

end PhysicalBudget

end

end LTIntRelease.LTInt.P05

