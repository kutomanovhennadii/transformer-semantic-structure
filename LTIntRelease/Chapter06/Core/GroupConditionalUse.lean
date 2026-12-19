/- Formation and reuse of semantic structures.
Related numbered paper statements: 348, 353, 356, 357, 391. -/
import LTIntRelease.Chapter06.Core.MarkedSuffixAssembly

import LTIntRelease.Chapter06.Core.HeterogeneousPorts

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section DirectGroup

variable {X I C P : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype P] [DecidableEq P]

variable (W : P→Type*) [∀ p,NormedAddCommGroup (W p)]
  [∀ p,InnerProductSpace ℝ (W p)]

variable (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)

/- Paper statement 353 (full). -/
theorem directional_group_coordinate (F : X→C→PiLp 2 W)
    (p : P) (i : I) (c : C) :
    directionalTable mu h nu (fun x d=>F x d p) i c=
      directionalTable mu h nu F i c p := by
  exact directionalTable_fixed_linear mu h nu (readPort W p) F i c

/- Paper statement 353 (full). -/
theorem directional_group_energy (F : X→C→PiLp 2 W) :
    ‖directionalTable mu h nu F‖^2=
      ∑ p,‖directionalTable mu h nu (fun x c=>F x c p)‖^2 := by
  calc
    _ = ∑ i,∑ c,∑ p,‖directionalTable mu h nu F i c p‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
    _ = ∑ p,∑ i,∑ c,‖directionalTable mu h nu F i c p‖^2 := by
      calc
        _ = ∑ i,∑ p,∑ c,‖directionalTable mu h nu F i c p‖^2 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      simp only [PiLp.norm_sq_eq_of_L2,directional_group_coordinate W mu h nu]

/- Paper statement 353 (full). -/
theorem directional_group_zero (F : X→C→PiLp 2 W)
    (hz : ∀ p,directionalTable mu h nu (fun x c=>F x c p)=0) :
    directionalTable mu h nu F=0 := by
  have he := directional_group_energy W mu h nu F
  simp [hz] at he
  exact he

-- Each fixed-value response is calculated by the same reader, and
-- unmarked bypass ports are unchanged. No independence assumption.

/- Paper statement 353 (full). -/
theorem directional_group_bypass_energy (F : X→C→PiLp 2 W)
    (G : X→C→PiLp 2 W) (bypass : Finset P)
    (he : ∀ p∈bypass,∀ x c,F x c p=G x c p) :
    ∑ p∈bypass,‖directionalTable mu h nu (fun x c=>F x c p)‖^2≤
      ‖directionalTable mu h nu G‖^2 := by
  rw [directional_group_energy W mu h nu G]
  calc
    _ = ∑ p∈bypass,‖directionalTable mu h nu (fun x c=>G x c p)‖^2 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [show (fun x c=>F x c p)=(fun x c=>G x c p) from
        funext (fun x=>funext (he p hp x))]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _=>sq_nonneg _)

end DirectGroup

section PhysicalBypass

variable {n : ℕ} {X S I C E H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {W : Fin n→Type*} [∀ i,NormedAddCommGroup (W i)]
  [∀ i,InnerProductSpace ℝ (W i)]

variable {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)

variable (read : (i : Fin n)→M.D→W i)

variable (parents : Fin n→Finset (Fin n)) (marked : Set (Fin n))

variable (htop : ∀ i j,j∈parents i→j.val< i.val)

variable (op : (i : Fin n)→C→((j : {j : Fin n // j∈parents i})→W j.val)→W i)

variable (hsource : ∀ i,parents i=∅→i∉marked→∀ t t' x c,
  mixedResponse (withReader M (read i)) t x c=
    mixedResponse (withReader M (read i)) t' x c)

variable (hlocal : ∀ i,parents i≠∅→∀ d : M.D,
  read i d=op i d.val.2 (fun j=>read j.val d))

include htop op hsource hlocal

/- Paper statements 353 (full), 391 (partial). -/
theorem physical_bypass_natural_fixed (i : Fin n)
    (hi : ¬ FromMarked parents marked i) (t : Option S) (x : X) (c : C) :
    naturalResponse (withReader M (read i)) x c=
      mixedResponse (withReader M (read i)) t x c := by
  rw [withReader_natural]
  apply non_descendant_fixed parents marked htop
    (fun j t x c=>mixedResponse (withReader M (read j)) t x c) op hsource
  · intro j hj t x c
    exact hlocal j hj _
  · exact hi

-- The group is the actual complete cut assembled from the given
-- port readers; every port remains in its original space.

def readGroup (J : Finset (Fin n)) (d : M.D) :
    PiLp 2 (fun j : J=>W j.val) :=
  (WithLp.equiv 2 (∀ j : J,W j.val)).symm (fun j=>read j.val d)

/- Paper statements 353 (full), 391 (partial). -/
theorem physical_group_bypass_bound
    (J : Finset (Fin n)) (bypass : Finset J)
    (hb : ∀ p∈bypass,¬ FromMarked parents marked p.val)
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ) (t : Option S) :
    ∑ p∈bypass,‖directionalTable mu h nu
      (naturalResponse (withReader M (read p.val)))‖^2≤
    ‖directionalTable mu h nu
      (mixedResponse (withReader M (readGroup M read J)) t)‖^2 := by
  let F := naturalResponse (withReader M (readGroup M read J))
  let G := mixedResponse (withReader M (readGroup M read J)) t
  change ∑ p∈bypass,‖directionalTable mu h nu (fun x c=>F x c p)‖^2≤
    ‖directionalTable mu h nu G‖^2
  apply directional_group_bypass_energy (fun j : J=>W j.val) mu h nu F G bypass
  intro p hp x c
  exact physical_bypass_natural_fixed M read parents marked htop op hsource hlocal
    p.val (hb p hp) t x c

/- Paper statement 357 (partial). -/
theorem physical_SC3_bypass_regeneration
    (J : Finset (Fin n)) (bypass : Finset J)
    (hb : ∀ p∈bypass,¬ FromMarked parents marked p.val)
    (mu : X→ℝ) (k : I→S→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a) (t : Option S) :
    ∑ p∈bypass,‖directionalTable mu (fun i x=>k i (sigma x)) nu
      (naturalResponse (withReader M (read p.val)))‖^2≤
      actualRegeneration (withReader M (readGroup M read J)) mu nu t ^ 2 := by
  rw [← actual_fixed_directional_bridge (withReader M (readGroup M read J))
    mu k nu hmu hmu1 hm hc ho hspan t]
  exact physical_group_bypass_bound M read parents marked htop op hsource hlocal
    J bypass hb mu (fun i x=>k i (sigma x)) nu t

end PhysicalBypass

section AffineBranch

variable {X I C E W H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)

/- Paper statement 356 (partial). -/
theorem projected_affine_natural_residual (B : X→C→E) (O : X→C→W)
    (Y : X→C→H) (L : E→ₗ[ℝ] H) (T : W→ₗ[ℝ] H) (b : H)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hO : directionalTable mu h nu O=0) :
    let R := fun x c=>Y x c-(L (B x c)+T (O x c)+b)
    directionalTable mu h nu Y=
      directionalTable mu h nu (fun x c=>L (B x c))+directionalTable mu h nu R := by
  dsimp only
  rw [directionalTable_sub]
  simp only [directionalTable_add,
    directionalTable_linear_zero mu h nu T O hO,
    directionalTable_context_only mu h nu hc (fun _ : C=>b),add_zero]
  abel

/- Paper statement 356 (partial). -/
theorem actual_affine_OU_certificate
    (B Bminus : X→C→E) (O : X→C→W) (Y target : X→C→H)
    (L : E→L[ℝ] H) (T : W→ₗ[ℝ] H) (b : H)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hO : directionalTable mu h nu O=0)
    (e beta D ell : ℝ) (hell : ‖L‖≤ell)
    (he : ‖directionalTable mu h nu Y-directionalTable mu h nu target‖≤e)
    (hb : ‖directionalTable mu h nu Bminus‖≤beta)
    (hD : ‖directionalTable mu h nu
      (fun x c=>Y x c-(L (B x c)+T (O x c)+b))‖≤D)
    (hg : D+ell*beta<‖directionalTable mu h nu target‖-e) :
    let q := directionalTable mu h nu B
    let qm := directionalTable mu h nu Bminus
    let f := directionalTable mu h nu target
    0<ell ∧ 0<‖q‖ ∧ (‖f‖-e-D)/ell≤‖q‖ ∧
      beta<(‖f‖-e-D)/ell ∧
      (‖f‖-e-D)/ell-beta≤directedUse q qm ∧
      0<directedUse q qm ∧
      ‖directionalTable mu h nu (fun x c=>L (B x c))-f‖≤e+D := by
  dsimp only
  exact two_boundary_certificate _ _ _ _ _ _ e beta D ell
    (projected_affine_natural_residual mu h nu B O Y L.toLinearMap T b hc hO)
    he hb hD ((norm_nonneg L).trans hell)
    ((directionalTable_linear_bound mu h nu L B).trans
      (mul_le_mul_of_nonneg_right hell (norm_nonneg _))) hg

-- A fixed affine map cannot be the first source of natural Q if all
-- its actual input ports have zero Q. This statement holds for partial U.

/- Paper statement 348 (partial). -/
theorem directional_natural_birth_nonaffine
    (F : X→C→E) (Y : X→C→H)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hz : directionalTable mu h nu F=0)
    (hy : directionalTable mu h nu Y≠0) :
    ¬∃ (L : E→ₗ[ℝ] H) (b : H),∀ x c,Y x c=L (F x c)+b := by
  rintro ⟨L,b,hAff⟩
  have he : Y=(fun x c=>L (F x c)+b) := funext (fun x=>funext (hAff x))
  apply hy
  rw [he,directionalTable_add,directionalTable_linear_zero mu h nu L F hz,
    directionalTable_context_only mu h nu hc (fun _ : C=>b),add_zero]

end AffineBranch

end

end LTIntRelease.LTInt.P05

