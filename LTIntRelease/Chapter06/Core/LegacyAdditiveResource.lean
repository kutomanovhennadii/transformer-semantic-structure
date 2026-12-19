/- Formation and reuse of semantic structures.
Related numbered paper statements: 374. -/
import LTIntRelease.Chapter06.Core.LegacyGeneralResource

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

variable {U V I K H : Type*} [Fintype U] [Fintype V] [Fintype I]
  [DecidableEq I] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def roleProductMass (mu : U→ℝ) (nu : V→ℝ) (x : U×V) : ℝ :=
  mu x.1*nu x.2

theorem role_product_mass_nonnegative (mu : U→ℝ) (nu : V→ℝ)
    (hm : ∀ u,0≤ mu u) (hn : ∀ v,0≤nu v) :
    ∀ x,0≤roleProductMass mu nu x :=
  fun x=>mul_nonneg (hm x.1) (hn x.2)

theorem role_product_left_rms (mu : U→ℝ) (nu : V→ℝ)
    (hm : ∀ u,0≤ mu u) (hn : ∀ v,0≤nu v) (hn1 : ∑ v,nu v=1)
    (f : U→K) :
    weightedRMS (roleProductMass mu nu) (fun x=>f x.1)=weightedRMS mu f := by
  have h := role_product_mass_nonnegative mu nu hm hn
  have he : weightedRMS (roleProductMass mu nu) (fun x=>f x.1)^2=
      weightedRMS mu f^2 := by
    rw [weightedRMS_sq _ _ h,weightedRMS_sq _ _ hm,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    unfold roleProductMass
    calc
      _=∑ v,nu v*(mu u*‖f u‖^2) := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _=_ := by rw [← Finset.sum_mul,hn1,one_mul]
  nlinarith [weightedRMS_nonneg (roleProductMass mu nu) (fun x=>f x.1),
    weightedRMS_nonneg mu f]

theorem role_product_right_rms (mu : U→ℝ) (nu : V→ℝ)
    (hm : ∀ u,0≤ mu u) (hn : ∀ v,0≤nu v) (hm1 : ∑ u,mu u=1)
    (f : V→K) :
    weightedRMS (roleProductMass mu nu) (fun x=>f x.2)=weightedRMS nu f := by
  have h := role_product_mass_nonnegative mu nu hm hn
  have he : weightedRMS (roleProductMass mu nu) (fun x=>f x.2)^2=
      weightedRMS nu f^2 := by
    rw [weightedRMS_sq _ _ h,weightedRMS_sq _ _ hn,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    unfold roleProductMass
    calc
      _=∑ u,mu u*(nu v*‖f v‖^2) := by
        apply Finset.sum_congr rfl
        intro u _
        ring
      _=_ := by rw [← Finset.sum_mul,hm1,one_mul]
  nlinarith [weightedRMS_nonneg (roleProductMass mu nu) (fun x=>f x.2),
    weightedRMS_nonneg nu f]

-- H orthogonal to each single-role space, not an independence
-- assumption about the internal residuals.

theorem role_product_left_projection_zero (mu : U→ℝ) (nu : V→ℝ)
    (h : I→U×V→ℝ) (hh : ∀ i u,∑ v,nu v*h i (u,v)=0) (f : U→H) :
    basisRead (roleProductMass mu nu) h (fun x=>f x.1)=0 := by
  unfold basisRead
  have he : basisCoeff (roleProductMass mu nu) h (fun x=>f x.1)=0 := by
    funext i
    unfold basisCoeff weightedMean
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro u _
    calc
      _=∑ v,(mu u*(nu v*h i (u,v))) • f u := by
        apply Finset.sum_congr rfl
        intro v _
        unfold roleProductMass
        congr 1
        ring
      _=(mu u*(∑ v,nu v*h i (u,v))) • f u := by
        rw [Finset.mul_sum,Finset.sum_smul]
      _=0 := by rw [hh,mul_zero,zero_smul]
  rw [he]
  ext i
  simp [weightedL2_apply]

theorem role_product_right_projection_zero (mu : U→ℝ) (nu : V→ℝ)
    (h : I→U×V→ℝ) (hh : ∀ i v,∑ u,mu u*h i (u,v)=0) (f : V→H) :
    basisRead (roleProductMass mu nu) h (fun x=>f x.2)=0 := by
  unfold basisRead
  have he : basisCoeff (roleProductMass mu nu) h (fun x=>f x.2)=0 := by
    funext i
    unfold basisCoeff weightedMean
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    calc
      _=∑ u,(nu v*(mu u*h i (u,v))) • f v := by
        apply Finset.sum_congr rfl
        intro u _
        unfold roleProductMass
        congr 1
        ring
      _=(nu v*(∑ u,mu u*h i (u,v))) • f v := by
        rw [Finset.mul_sum,Finset.sum_smul]
      _=0 := by rw [hh,mul_zero,zero_smul]
  rw [he]
  ext i
  simp [weightedL2_apply]

-- The Hilbert response is the independently fixed context-centered
-- vector. The same G evaluates all four inputs on the admitted domain.

/- Paper statement 374 (full). -/
theorem actual_additive_residual_projection_bound
    (mu : U→ℝ) (nu : V→ℝ) (hm : ∀ u,0≤ mu u) (hn : ∀ v,0≤nu v)
    (hm1 : ∑ u,mu u=1) (hn1 : ∑ v,nu v=1)
    (h : I→U×V→ℝ)
    (ho : ∀ i j,∑ x,roleProductMass mu nu x*h i x*h j x=if i=j then 1 else 0)
    (hl : ∀ i u,∑ v,nu v*h i (u,v)=0)
    (hr : ∀ i v,∑ u,mu u*h i (u,v)=0)
    (G : K→K→K→H) (P : U→K) (R : V→K) (J : U×V→K)
    (LP LR LJ : ℝ) (hLP : 0≤LP) (hLR : 0≤LR) (hLJ : 0≤LJ)
    (hP : ∀ u v,‖G (P u) (R v) 0-G 0 (R v) 0‖≤LP*‖P u‖)
    (hR : ∀ u v,‖G (P u) (R v) 0-G (P u) 0 0‖≤LR*‖R v‖)
    (hJ : ∀ x,‖G (P x.1) (R x.2) (J x)-G (P x.1) (R x.2) 0‖≤LJ*‖J x‖) :
    let m := roleProductMass mu nu
    let y := basisRead m h (fun x=>G (P x.1) (R x.2) (J x))
    let d := basisRead m h (fun x=>G (P x.1) (R x.2) 0)
    let p := LP*weightedRMS mu P
    let r := LR*weightedRMS nu R
    let b := LJ*weightedRMS m J
    ‖d‖≤p ∧ ‖d‖≤r ∧ ‖y-d‖≤b ∧
      (0<‖y‖→2*‖y‖-(b+p+r)≤economicDirected y d) := by
  dsimp only
  let m := roleProductMass mu nu
  let Y := fun x:U×V=>G (P x.1) (R x.2) (J x)
  let D := fun x:U×V=>G (P x.1) (R x.2) 0
  let y := basisRead m h Y
  let d := basisRead m h D
  have hm0 := role_product_mass_nonnegative mu nu hm hn
  have hscalar (L : ℝ) (hL : 0≤L) (f : U×V→H) (g : U×V→K)
      (hf : ∀ x,‖f x‖≤L*‖g x‖) :
      weightedRMS m f≤L*weightedRMS m g := by
    have he := weightedRMS_port_bound m hm0 (fun _ : Unit=>L)
      (fun _=>hL) (fun _=>g) f (fun x=>by simpa using hf x)
    simpa using he
  have hp : ‖d‖≤LP*weightedRMS mu P := by
    have hz := role_product_right_projection_zero mu nu h hr (fun v=>G 0 (R v) 0)
    have he : basisRead m h (fun x=>D x-G 0 (R x.2) 0)=d := by
      rw [basis_read_sub]
      change d-basisRead m h (fun x=>G 0 (R x.2) 0)=d
      rw [hz,sub_zero]
    rw [← he]
    apply (basis_read_contraction m hm0 h ho _).trans
    have H' := hscalar LP hLP _ (fun x=>P x.1) (fun x=>hP x.1 x.2)
    rw [role_product_left_rms mu nu hm hn hn1 P] at H'
    exact H'
  have hr' : ‖d‖≤LR*weightedRMS nu R := by
    have hz := role_product_left_projection_zero mu nu h hl (fun u=>G (P u) 0 0)
    have he : basisRead m h (fun x=>D x-G (P x.1) 0 0)=d := by
      rw [basis_read_sub]
      change d-basisRead m h (fun x=>G (P x.1) 0 0)=d
      rw [hz,sub_zero]
    rw [← he]
    apply (basis_read_contraction m hm0 h ho _).trans
    have H' := hscalar LR hLR _ (fun x=>R x.2) (fun x=>hR x.1 x.2)
    rw [role_product_right_rms mu nu hm hn hm1 R] at H'
    exact H'
  have hb : ‖y-d‖≤LJ*weightedRMS m J := by
    change ‖basisRead m h Y-basisRead m h D‖≤_
    rw [← basis_read_sub]
    exact (basis_read_contraction m hm0 h ho _).trans (hscalar LJ hLJ _ J hJ)
  exact ⟨hp,hr',hb,fun hy=>(economic_additive_residual_bound y d hy _ _ _ hp hr' hb).2.2.2⟩

end

end LTIntRelease.LTInt.P05

