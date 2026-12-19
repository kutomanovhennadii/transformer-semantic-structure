/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.PhysicalOperatorBudget

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section Tangent

variable {X S C I E V H : Type*}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem tangent_affine_at_displacement
    (G : E→H) (L : E→L[ℝ] H) (z v : E) :
    (G z-L z)+L.toLinearMap (z+v)=G z+L v := by
  change G z-L z+L (z+v)=G z+L v
  rw [map_add]
  abel

theorem actual_P052_from_hessian {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (mu0 : ℝ) (h0 : 0< mu0) (hmin : ∀ x,mu0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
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
    let S := fun i=>weightedRMS mu (fun x=>P i (M.actual x-M.z0))
    let B0 := 1/(2*Real.sqrt mu0)*
      weightedRMS nu (fun c=>∑ i,∑ j,K i j c*S i*S j)
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*
        ‖naturalResponse M x c-target (sigma x) c‖^2)+3*B0 := by
  let A : C→E→ₗ[ℝ] H := fun c=>(DG c M.z0).toLinearMap
  let b : C→H := fun c=>G c M.z0-DG c M.z0 M.z0
  have hrem := actual_block_taylor_remainder M P B hdecomp G DG DDG
    hG hseg h1 h2 K hK hB
  apply actual_P052 M mu nu target mu0 h0 hmin hmu1 hn hm hR P K hK b A
  intro s x c
  have he : b c+A c (M.z0+M.value (some s)+M.residual x)=
      G c M.z0+DG c M.z0 (M.value (some s)+M.residual x) := by
    dsimp [b,A]
    rw [add_assoc]
    exact tangent_affine_at_displacement (G c) (DG c M.z0) M.z0
      (M.value (some s)+M.residual x)
  rw [he]
  exact hrem s x c

end Tangent

end

end LTIntRelease.LTInt.P05

