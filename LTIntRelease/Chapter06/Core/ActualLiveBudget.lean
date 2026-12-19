/- Formation and reuse of semantic structures.
Related numbered paper statements: 370. -/
import LTIntRelease.Chapter06.Core.HeterogeneousPorts

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section HeterogeneousBudget

variable {X S C I E H : Type*}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (W : I→Type*) [∀ i,NormedAddCommGroup (W i)]
  [∀ i,InnerProductSpace ℝ (W i)]

/- Paper statement 370 (full). -/
theorem actual_P052_heterogeneous {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (mu0 : ℝ) (h0 : 0< mu0) (hmin : ∀ x,mu0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (P : ∀ i,E→ₗ[ℝ] W i) (B : ∀ i,W i→ₗ[ℝ] E)
    (hdecomp : ∀ v:E,v=∑ i,B i (P i v))
    (G : C→E→H) (DG : C→E→E→L[ℝ] H)
    (DDG : C→E→E→L[ℝ] (E→L[ℝ] H))
    (hG : ∀ c z (hz : (z,c)∈M.D),G c z=M.comp ⟨(z,c),hz⟩)
    (hseg : ∀ s x c t,t∈Icc (0:ℝ) 1→
      (M.z0+t • (M.value (some s)+M.residual x),c)∈M.D)
    (h1 : ∀ c z,(z,c)∈M.D→HasFDerivAt (G c) (DG c z) z)
    (h2 : ∀ c z,(z,c)∈M.D→HasFDerivAt (DG c) (DDG c z) z)
    (K : I→I→C→ℝ) (hK : ∀ i j c,0≤K i j c)
    (hB : ∀ c z,(z,c)∈M.D→∀ i j (u : W i) (v : W j),
      ‖DDG c z (B i u) (B j v)‖≤K i j c*‖u‖*‖v‖) :
    let S := fun i=>weightedRMS mu (fun x=>P i (M.actual x-M.z0))
    let B0 := 1/(2*Real.sqrt mu0)*
      weightedRMS nu (fun c=>∑ i,∑ j,K i j c*S i*S j)
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*
        ‖naturalResponse M x c-target (sigma x) c‖^2)+3*B0 := by
  have hmu : ∀ x,0≤ mu x := fun x=>h0.le.trans (hmin x)
  have hB' : ∀ c z,(z,c)∈M.D→∀ i j (u v : PiLp 2 W),
      ‖DDG c z (commonPortEmbed W B i u) (commonPortEmbed W B j v)‖≤
        K i j c*‖u‖*‖v‖ := by
    intro c z hz i j u v
    exact common_port_hessian_bound W B (DDG c z) (fun i j=>K i j c)
      (fun i j=>hK i j c) (hB c z hz) i j u v
  have hh := actual_P052_from_hessian M mu nu target mu0 h0 hmin hmu1 hn hm hR
    (commonPortProj W P) (commonPortEmbed W B)
    (common_port_reconstruction W P B hdecomp)
    G DG DDG hG hseg h1 h2 K hK hB'
  dsimp only at hh ⊢
  simp_rw [common_port_RMS W mu hmu P] at hh
  exact hh

-- The derivatives used in the previous theorem are obtained from the
-- actual LiveC2 sequence, not from a separate external approximator.

/- Paper statement 370 (full). -/
theorem actual_P052_from_live {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (mu0 : ℝ) (h0 : 0< mu0) (hmin : ∀ x,mu0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (P : ∀ i,E→ₗ[ℝ] W i) (B : ∀ i,W i→ₗ[ℝ] E)
    (hdecomp : ∀ v:E,v=∑ i,B i (P i v))
    (G : C→LiveC2 E H)
    (hD : ∀ c z,(z,c)∈M.D→z∈(G c).domain)
    (hG : ∀ c z (hz : (z,c)∈M.D),(G c).run z=M.comp ⟨(z,c),hz⟩)
    (hseg : ∀ s x c t,t∈Icc (0:ℝ) 1→
      (M.z0+t • (M.value (some s)+M.residual x),c)∈M.D)
    (K : I→I→C→ℝ) (hK : ∀ i j c,0≤K i j c)
    (hB : ∀ c z,(z,c)∈M.D→∀ i j (u : W i) (v : W j),
      ‖(G c).dd z (B i u) (B j v)‖≤K i j c*‖u‖*‖v‖) :
    let S := fun i=>weightedRMS mu (fun x=>P i (M.actual x-M.z0))
    let B0 := 1/(2*Real.sqrt mu0)*
      weightedRMS nu (fun c=>∑ i,∑ j,K i j c*S i*S j)
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*
        ‖naturalResponse M x c-target (sigma x) c‖^2)+3*B0 :=
  actual_P052_heterogeneous W M mu nu target mu0 h0 hmin hmu1 hn hm hR P B hdecomp
    (fun c=>(G c).run) (fun c=>(G c).d) (fun c=>(G c).dd) hG hseg
    (fun c z hz=>(G c).first z (hD c z hz))
    (fun c z hz=>(G c).second z (hD c z hz)) K hK hB

theorem live_block_global_bound (G : LiveC2 E H)
    (B : ∀ i,W i→L[ℝ] E) (z : E) (hz : z∈G.domain)
    (i j : I) (u : W i) (v : W j) :
    ‖G.dd z (B i u) (B j v)‖≤
      (G.K*‖B i‖*‖B j‖)*‖u‖*‖v‖ := by
  have h1 : ‖G.dd z (B i u) (B j v)‖≤
      G.K*‖B i u‖*‖B j v‖ := by
    calc
      _ ≤ ‖G.dd z (B i u)‖*‖B j v‖ := (G.dd z (B i u)).le_opNorm _
      _ ≤ ‖G.dd z‖*‖B i u‖*‖B j v‖ :=
        mul_le_mul_of_nonneg_right ((G.dd z).le_opNorm _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (G.secondBound z hz) (norm_nonneg _))
        (norm_nonneg _)
  calc
    _ ≤ G.K*‖B i u‖*‖B j v‖ := h1
    _ ≤ G.K*(‖B i‖*‖u‖)*(‖B j‖*‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((B i).le_opNorm u) G.K0)
        ((B j).le_opNorm v) (norm_nonneg _)
        (mul_nonneg G.K0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

/- Paper statement 370 (full). -/
theorem actual_P052_live_global_bound {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (mu0 : ℝ) (h0 : 0< mu0) (hmin : ∀ x,mu0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (P : ∀ i,E→ₗ[ℝ] W i) (B : ∀ i,W i→L[ℝ] E)
    (hdecomp : ∀ v:E,v=∑ i,B i (P i v))
    (G : C→LiveC2 E H)
    (hD : ∀ c z,(z,c)∈M.D→z∈(G c).domain)
    (hG : ∀ c z (hz : (z,c)∈M.D),(G c).run z=M.comp ⟨(z,c),hz⟩)
    (hseg : ∀ s x c t,t∈Icc (0:ℝ) 1→
      (M.z0+t • (M.value (some s)+M.residual x),c)∈M.D) :
    let S := fun i=>weightedRMS mu (fun x=>P i (M.actual x-M.z0))
    let B0 := 1/(2*Real.sqrt mu0)*
      weightedRMS nu (fun c=>∑ i,∑ j,((G c).K*‖B i‖*‖B j‖)*S i*S j)
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*
        ‖naturalResponse M x c-target (sigma x) c‖^2)+3*B0 := by
  apply actual_P052_from_live W M mu nu target mu0 h0 hmin hmu1 hn hm hR
    P (fun i=>(B i).toLinearMap) hdecomp G hD hG hseg
    (fun i j c=>(G c).K*‖B i‖*‖B j‖)
  · intro i j c
    exact mul_nonneg (mul_nonneg (G c).K0 (norm_nonneg _)) (norm_nonneg _)
  · intro c z hz i j u v
    exact live_block_global_bound W (G c) B z (hD c z hz) i j u v

end HeterogeneousBudget

section ProfileDomain

variable {C : Type*} (T : ℕ→Type*) [∀ n,NormedAddCommGroup (T n)]
  [∀ n,NormedSpace ℝ (T n)]

variable (O : C→∀ k,LiveC2 (T k) (T (k+1)))

variable (n : ℕ) (D : Set (T 0×C))

end ProfileDomain

end

end LTIntRelease.LTInt.P05

