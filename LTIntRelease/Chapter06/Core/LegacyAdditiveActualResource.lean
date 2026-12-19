/- Formation and reuse of semantic structures.
Related numbered paper statements: 374. -/
import LTIntRelease.Chapter06.Core.LegacyAdditiveResource

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

section Additive

variable {U V J K H : Type*} [Fintype U] [Fintype V] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- The context-centered physical output is already a vector in H.
-- All context coordinates are retained. No independently fitted probe.

/- Paper statement 374 (full). -/
theorem role_product_mass_total (mu : U→ℝ) (nu : V→ℝ)
    (hm : ∑ u,mu u=1) (hn : ∑ v,nu v=1) :
    ∑ x,roleProductMass mu nu x=1 := by
  unfold roleProductMass
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,hn,mul_one]
  exact hm

theorem role_left_basis_zero (mu : U→ℝ) (nu : V→ℝ)
    (h : J→U×V→ℝ) (hc : ∀ j u,∑ v,nu v*h j (u,v)=0)
    (f : U→H) :
    basisRead (roleProductMass mu nu) h (fun x=>f x.1)=0 := by
  exact role_product_left_projection_zero mu nu h hc f

theorem role_right_basis_zero (mu : U→ℝ) (nu : V→ℝ)
    (h : J→U×V→ℝ) (hc : ∀ j v,∑ u,mu u*h j (u,v)=0)
    (f : V→H) :
    basisRead (roleProductMass mu nu) h (fun x=>f x.2)=0 := by
  exact role_product_right_projection_zero mu nu h hc f

-- Exactly the independently declared mixed reader G, applied to
-- the same fixed baseline with the other two slots unchanged.

/- Paper statement 374 (full). -/
set_option maxHeartbeats 800000 in
theorem additive_actual_deleted_bound (mu : U→ℝ) (nu : V→ℝ)
    (hm : ∀ u,0≤ mu u) (hn : ∀ v,0≤nu v)
    (hm1 : ∑ u,mu u=1) (hn1 : ∑ v,nu v=1)
    (h : J→U×V→ℝ)
    (ho : ∀ j k,∑ x,roleProductMass mu nu x*h j x*h k x=if j=k then 1 else 0)
    (hleft : ∀ j u,∑ v,nu v*h j (u,v)=0)
    (hright : ∀ j v,∑ u,mu u*h j (u,v)=0)
    (P : U→K) (R : V→K) (A : U×V→K) (G : K→K→K→H)
    (LP LR LA : ℝ) (hLP : 0≤LP) (hLR : 0≤LR) (hLA : 0≤LA)
    (hp : ∀ u v,‖G (P u) (R v) 0-G 0 (R v) 0‖≤LP*‖P u‖)
    (hr : ∀ u v,‖G (P u) (R v) 0-G (P u) 0 0‖≤LR*‖R v‖)
    (ha : ∀ x,‖G (P x.1) (R x.2) (A x)-G (P x.1) (R x.2) 0‖≤LA*‖A x‖) :
    let w := roleProductMass mu nu
    let Y := fun x:U×V=>G (P x.1) (R x.2) (A x)
    let D := fun x:U×V=>G (P x.1) (R x.2) 0
    let p := LP*weightedRMS w (fun x=>P x.1)
    let r := LR*weightedRMS w (fun x=>R x.2)
    let b := LA*weightedRMS w A
    ‖basisRead w h D‖≤ min p r ∧
      ‖basisRead w h Y-basisRead w h D‖≤b := by
  dsimp only
  let w := roleProductMass mu nu
  let Y := fun x:U×V=>G (P x.1) (R x.2) (A x)
  let D := fun x:U×V=>G (P x.1) (R x.2) 0
  have hw (x : U×V) : 0≤w x := mul_nonneg (hm _) (hn _)
  have hsingle (f : U×V→H) (a : U×V→K) (L : ℝ) (hL : 0≤L)
      (hf : ∀ x,‖f x‖≤L*‖a x‖) :
      weightedRMS w f≤L*weightedRMS w a := by
    have hs : weightedRMS w f^2≤(L*weightedRMS w a)^2 := by
      rw [weightedRMS_sq w f hw,mul_pow,weightedRMS_sq w a hw,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      have h' : ‖f x‖^2≤(L*‖a x‖)^2 := by
        nlinarith [hf x,norm_nonneg (f x),mul_nonneg hL (norm_nonneg (a x))]
      nlinarith [mul_le_mul_of_nonneg_left h' (hw x)]
    nlinarith [weightedRMS_nonneg w f,mul_nonneg hL (weightedRMS_nonneg w a)]
  have hdiff (f g : U×V→H) (a : U×V→K) (L : ℝ) (hL : 0≤L)
      (hf : ∀ x,‖f x-g x‖≤L*‖a x‖) :
      ‖basisRead w h f-basisRead w h g‖≤L*weightedRMS w a := by
    rw [← basis_read_sub]
    exact (basis_read_contraction w hw h ho _).trans (hsingle _ a L hL hf)
  let Dl := fun x:U×V=>G 0 (R x.2) 0
  let Dr := fun x:U×V=>G (P x.1) 0 0
  have hl : basisRead w h Dl=0 := role_right_basis_zero mu nu h hright (fun v=>G 0 (R v) 0)
  have hr' : basisRead w h Dr=0 := role_left_basis_zero mu nu h hleft (fun u=>G (P u) 0 0)
  have hp' := hdiff D Dl (fun x=>P x.1) LP hLP (fun x=>hp x.1 x.2)
  have hR' := hdiff D Dr (fun x=>R x.2) LR hLR (fun x=>hr x.1 x.2)
  rw [hl,sub_zero] at hp'
  rw [hr',sub_zero] at hR'
  exact ⟨le_min hp' hR',hdiff Y D A LA hLA ha⟩

/- Paper statement 374 (full). -/
theorem additive_actual_price_directed (y d : PiLp 2 (fun _ : J=>H))
    (hy : 0<‖y‖) (p r b : ℝ) (hD : ‖d‖≤ min p r)
    (hY : ‖y-d‖≤b) :
    ‖y‖+max p r≤b+p+r ∧ 2*‖y‖-(b+p+r)≤economicDirected y d := by
  have H' := economic_additive_residual_bound y d hy p r b
    (hD.trans (min_le_left _ _)) (hD.trans (min_le_right _ _)) hY
  exact ⟨H'.2.2.1,H'.2.2.2⟩

end Additive

end

end LTIntRelease.LTInt.P05

