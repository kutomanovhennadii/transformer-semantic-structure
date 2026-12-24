/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Definition 650, Theorem 652, Corollary 653, Proposition 660,
  Theorem 664. -/
import LTIntRelease.Chapter06.Core.LegacyNaturalEconomicSwap
import LTIntRelease.Chapter06.Core.ClassKernel

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators
noncomputable section

section GeneralH
variable {X I J K H : Type*}
  [Fintype X] [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Arbitrary declared H, not just the full class-factor frame.
-- f is the actual context-centered deleted response.
/- Paper: Theorem 652 "Price of the residual path" (Section 6.8);
   Theorem 664 "Joint economic gap" (Section 6.8). -/
theorem general_basis_residual_port_bound
    (mu : X→ℝ) (hm : ∀ x,0< mu x) (hm1 : ∑ x,mu x=1)
    (h : J→X→ℝ) (hc : ∀ j,∑ x,mu x*h j x=0)
    (ho : ∀ j k,∑ x,mu x*h j x*h k x=if j=k then 1 else 0)
    (R : I→X→K) (L : I→ℝ) (hL : ∀ i,0≤L i)
    (hR : ∀ i,weightedMean mu (R i)=0)
    (hHR : ∀ i j,basisCoeff mu h (R i) j=0)
    (f : X→H) (hLip : ∀ x y,‖f x-f y‖≤∑ i,L i*‖R i x-R i y‖)
    (M : ℝ) (hM : 0≤M) (hk : ∀ x y,x≠y→basisKernel h x y≤M) :
    Real.sqrt (coeffEnergy mu h f)≤
      Real.sqrt (M/(1+M))*totalResidualPrice mu L R := by
  classical
  have hb : 0≤totalResidualPrice mu L R := by
    unfold totalResidualPrice residualPortPrice
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (weightedRMS_nonneg mu _))
  exact kernel_slack_physical_bound mu h (fun x=>(hm x).le) hm1 hc ho f
    (physicalResidualLift mu L R) _ M hb hM
    (physicalResidualLift_center mu L R hR)
    (physicalResidualLift_energy mu (fun x=>(hm x).le) L hL R)
    (physicalResidualLift_basis_zero mu h L R hHR)
    (fun x y=>(hLip x y).trans (physicalResidualLift_dominates mu hm L hL R x y)) hk

/- Paper: Theorem 664 "Joint economic gap" (Section 6.8). -/
theorem resource_kernel_rho_range (M : ℝ) (hM : 0≤M) :
    0≤Real.sqrt (M/(1+M)) ∧ Real.sqrt (M/(1+M))<1 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  have hd : 0<1+M := by linarith
  have hq : M/(1+M)<1 := (div_lt_iff₀ hd).mpr (by linarith)
  have hsq := Real.sq_sqrt (div_nonneg hM hd.le)
  nlinarith [Real.sqrt_nonneg (M/(1+M))]

-- Exact coefficient embedding into a finite Hilbert product.
-- No replacement of the physical reader by a projected decoder.
def basisRead (mu : X→ℝ) (h : J→X→ℝ) (f : X→H) :
    PiLp 2 (fun _ : J=>H) := weightedL2 (fun _=>1) (basisCoeff mu h f)

theorem basis_read_norm (mu : X→ℝ) (h : J→X→ℝ) (f : X→H) :
    ‖basisRead mu h f‖=Real.sqrt (coeffEnergy mu h f) := by
  unfold basisRead
  have he : ‖weightedL2 (fun _ : J=>1) (basisCoeff mu h f)‖^2=
      coeffEnergy mu h f := by
    change weightedRMS (fun _ : J=>1) (basisCoeff mu h f)^2=_
    rw [weightedRMS_sq _ _ (fun _=>zero_le_one)]
    simp [coeffEnergy,basisCoeff]
  have hn : 0≤coeffEnergy mu h f :=
    Finset.sum_nonneg (fun j _=>sq_nonneg _)
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (coeffEnergy mu h f),
    norm_nonneg (weightedL2 (fun _ : J=>1) (basisCoeff mu h f))]

theorem basis_read_sub (mu : X→ℝ) (h : J→X→ℝ) (f g : X→H) :
    basisRead mu h (fun x=>f x-g x)=basisRead mu h f-basisRead mu h g := by
  unfold basisRead
  rw [← weightedL2_sub]
  congr 1
  funext j
  unfold basisCoeff weightedMean
  simp [smul_sub,Finset.sum_sub_distrib]

theorem basis_read_contraction (mu : X→ℝ) (hm : ∀ x,0≤ mu x)
    (h : J→X→ℝ)
    (ho : ∀ j k,∑ x,mu x*h j x*h k x=if j=k then 1 else 0)
    (f : X→H) :
    ‖basisRead mu h f‖≤weightedRMS mu f := by
  rw [basis_read_norm]
  have he := basis_energy_le_second_moment mu h hm ho f
  rw [← weightedRMS_sq mu f hm] at he
  have hn : 0≤coeffEnergy mu h f := Finset.sum_nonneg (fun j _=>sq_nonneg _)
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (coeffEnergy mu h f),weightedRMS_nonneg mu f]

-- The actual natural and deleted functions are the two evaluations
-- of the same reader at J and 0. Its deletion bound must include all
-- marked J ports and be proved from the admitted mixed-domain steps.
/- Paper: Theorem 652 "Price of the residual path" (Section 6.8);
   Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem general_basis_economic_bounds
    (mu : X→ℝ) (hm : ∀ x,0< mu x) (hm1 : ∑ x,mu x=1)
    (h : J→X→ℝ) (hc : ∀ j,∑ x,mu x*h j x=0)
    (ho : ∀ j k,∑ x,mu x*h j x*h k x=if j=k then 1 else 0)
    (R V : I→X→K) (LR LJ : I→ℝ)
    (hLR : ∀ i,0≤LR i) (hLJ : ∀ i,0≤LJ i)
    (hR : ∀ i,weightedMean mu (R i)=0)
    (hHR : ∀ i j,basisCoeff mu h (R i) j=0)
    (Y D : X→H)
    (hLip : ∀ x y,‖D x-D y‖≤∑ i,LR i*‖R i x-R i y‖)
    (hdel : ∀ x,‖Y x-D x‖≤∑ i,LJ i*‖V i x‖)
    (M : ℝ) (hM : 0≤M) (hk : ∀ x y,x≠y→basisKernel h x y≤M) :
    let a := ‖basisRead mu h Y‖
    let d := ‖basisRead mu h D‖
    let b := totalResidualPrice mu LJ V
    let B := totalResidualPrice mu LR R
    let rho := Real.sqrt (M/(1+M))
    d≤rho*B ∧ a≤b+rho*B ∧
      a+(1-rho)*B≤b+B ∧
      B≤(b+B-a)/(1-rho) ∧
      (b+B=a→B=0) := by
  dsimp only
  let a := ‖basisRead mu h Y‖
  let d := ‖basisRead mu h D‖
  let b := totalResidualPrice mu LJ V
  let B := totalResidualPrice mu LR R
  let rho := Real.sqrt (M/(1+M))
  have hr := resource_kernel_rho_range M hM
  have hd : d≤rho*B := by
    unfold d
    rw [basis_read_norm]
    exact general_basis_residual_port_bound mu hm hm1 h hc ho R LR hLR hR hHR D hLip M hM hk
  have hdiff : ‖basisRead mu h Y-basisRead mu h D‖≤b := by
    rw [← basis_read_sub]
    exact (basis_read_contraction mu (fun x=>(hm x).le) h ho _).trans
      (weightedRMS_port_bound mu (fun x=>(hm x).le) LJ hLJ V _ hdel)
  have ht : a≤b+d := by
    have he : basisRead mu h Y=(basisRead mu h Y-basisRead mu h D)+basisRead mu h D := by abel
    unfold a
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right hdiff _)
  have ha : a≤b+rho*B := by linarith
  have hB : 0≤B := by
    unfold B totalResidualPrice residualPortPrice
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hLR i) (weightedRMS_nonneg mu _))
  exact ⟨hd,ha,by linarith,resource_slack a b B rho hr.2 ha,
    fun he=>economic_zero_regeneration a b B rho hB hr.2 he.symm ha⟩

end GeneralH

section DirectedPrice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The directional effect uses the independently fixed metric on the full projected
-- actual response. This is the normalized directed reaction.
/- Paper: Definition 650 "Price on a complete live boundary" (Section 6.8). -/
def economicDirected (y d : E) : ℝ :=
  ‖y‖-inner (𝕜 := ℝ) ((‖y‖)⁻¹ • y) d

theorem economic_directed_ge (y d : E) (hy : 0<‖y‖) :
    ‖y‖-‖d‖≤economicDirected y d := by
  unfold economicDirected
  have h := real_inner_le_norm ((‖y‖)⁻¹ • y) d
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hy.le),
    inv_mul_cancel₀ hy.ne',one_mul] at h
  linarith

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem economic_general_directed_bound (y d : E) (hy : 0<‖y‖)
    (b B rho : ℝ) (hr0 : 0≤rho) (hr1 : rho<1)
    (hA : ‖y‖≤b+rho*B) (hd : ‖d‖≤rho*B) :
    (‖y‖-rho*(b+B))/(1-rho)≤economicDirected y d :=
  resource_directed_lower _ b B rho _ _ hr0 hr1 hA hd (economic_directed_ge y d hy)

-- Sharper bound from independent one-role response comparisons.
-- p and r are the corresponding costs, not assumed equal.
/- Paper: Corollary 653 "Two independent roles" (Section 6.8). -/
theorem economic_additive_residual_bound (y d : E) (hy : 0<‖y‖)
    (p r b : ℝ) (hp : ‖d‖≤p) (hr : ‖d‖≤r)
    (hb : ‖y-d‖≤b) :
    ‖d‖≤ min p r ∧ ‖y‖≤b+min p r ∧
    ‖y‖+max p r≤b+p+r ∧
    2*‖y‖-(b+p+r)≤economicDirected y d := by
  have hmin := le_min hp hr
  have hsum : ‖y‖≤b+min p r := by
    have H := norm_add_le (y-d) d
    rw [sub_add_cancel] at H
    linarith
  have he : min p r+max p r=p+r := min_add_max _ _
  have hj := economic_directed_ge y d hy
  have htwo : 2*min p r ≤ p+r := by linarith [min_le_left p r, min_le_right p r]
  exact ⟨hmin,hsum,by linarith,by linarith⟩

end DirectedPrice
end
end LTIntRelease.LTInt.P05
