/- Formation and reuse of semantic structures.
Related numbered paper statements: 359. -/
import LTIntRelease.Chapter06.Core.SC4Certificate

import LTIntRelease.Chapter06.Core.PhysicalGraph

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section Quantitative

variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem actualRegeneration_le_max {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (t : Option S) :
    actualRegeneration M mu nu t≤actualMaxRegeneration M mu nu := by
  unfold actualMaxRegeneration
  exact Finset.le_sup' (actualRegeneration M mu nu) (mem_univ t)

theorem actualMaxRegeneration_nonneg {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) :
    0≤actualMaxRegeneration M mu nu := by
  have hn := norm_nonneg (fixedContent M mu nu none)
  rw [fixedContent_norm M mu nu none] at hn
  exact hn.trans (actualRegeneration_le_max M mu nu none)

-- No nonzero natural signal required for the undirected inequalities.

/- Paper statement 359 (partial). -/
theorem sc6_max_quantitative {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H) (k : ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hmax : actualMaxRegeneration M mu nu≤k) :
    let cn := Real.sqrt ((Fintype.card S:ℝ)-1)
    let ep := naturalError M mu nu f
    let aStar := ‖targetContent (classMass sigma mu) nu f‖
    ‖naturalContent M mu nu-valueContent M mu nu‖≤cn*k ∧
    ‖valueContent M mu nu‖≥aStar-ep-cn*k ∧
    weightedRMS (classMass sigma mu)
      (fun s=>meanResponse M mu nu (some s)-contextCentered nu (f s))≤cn*k+ep ∧
    swapRMS (classMass sigma mu) (actualClassTable M mu nu)
      (fun s=>contextCentered nu (f s))≤(1+cn)*k+ep := by
  dsimp
  have hk := (actualMaxRegeneration_nonneg M mu nu).trans hmax
  have ht : ∀ t,actualRegeneration M mu nu t≤k :=
    fun t=>(actualRegeneration_le_max M mu nu t).trans hmax
  have hp1 : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  have Hmax := max_regeneration_rms (classMass sigma mu) hm hp1
    (actualClassTable M mu nu) k hk
    (fun s=>by rw [← natural_regeneration_eq M mu nu s]; exact ht (some s))
  have Hval := (actual_sc1_content_norm M mu nu hmu1 hm).trans Hmax.2
  have Htar := natural_target_projection_error M mu nu f hmu hmu1 hnu hnu1 hm
  have Hnorm := value_norm_lower (targetContent (classMass sigma mu) nu f)
    (naturalContent M mu nu)
  rw [norm_sub_rev] at Hnorm
  have Hresp := actual_constructor_response_error M mu nu f hmu hmu1 hnu hnu1 hm
  have Hswap := (actual_sc1_swap_bounds M mu nu f hmu hmu1 hnu hnu1 hm).2
  change _≤_+_+naturalError M mu nu f at Hswap
  refine ⟨Hval,?_,?_,?_⟩
  · linarith [value_norm_lower (naturalContent M mu nu) (valueContent M mu nu)]
  · linarith [Hmax.2]
  · linarith [Hmax.1,Hmax.2]

/- Paper statement 359 (partial). -/
theorem sc6_max_deletion_score {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H) (k : ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hmax : actualMaxRegeneration M mu nu≤k)
    (ha : 0<‖naturalContent M mu nu‖) :
    ‖naturalContent M mu nu‖-
      ⟪‖naturalContent M mu nu‖⁻¹ • naturalContent M mu nu,
        fixedContent M mu nu none⟫_ℝ≥
      ‖targetContent (classMass sigma mu) nu f‖-naturalError M mu nu f-k := by
  have Htar := natural_target_projection_error M mu nu f hmu hmu1 hnu hnu1 hm
  have Hnorm := value_norm_lower (targetContent (classMass sigma mu) nu f)
    (naturalContent M mu nu)
  rw [norm_sub_rev] at Hnorm
  have Hscore := deletion_score_lower (naturalContent M mu nu)
    (fixedContent M mu nu none) ha
  rw [fixedContent_norm M mu nu none] at Hscore
  linarith [(actualRegeneration_le_max M mu nu none).trans hmax]

/- Paper statement 359 (partial). -/
theorem sc6_positive_value_from_gap {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H) (k : ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hmax : actualMaxRegeneration M mu nu≤k)
    (hgap : 0<‖targetContent (classMass sigma mu) nu f‖-
      naturalError M mu nu f-Real.sqrt ((Fintype.card S:ℝ)-1)*k) :
    valueContent M mu nu≠0 := by
  have hh := (sc6_max_quantitative M mu nu f k hmu hmu1 hnu hnu1 hm hmax).2.1
  exact norm_pos_iff.mp (lt_of_lt_of_le hgap hh)

end Quantitative

section Graph

variable {n : ℕ} {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Fin n→Type*} [∀ i,NormedAddCommGroup (V i)]
  [∀ i,InnerProductSpace ℝ (V i)]

/- Paper statement 359 (partial). -/
theorem sc6_first_birth {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (read : (i : Fin n)→M.D→V i)
    (parents : Fin n→Finset (Fin n)) (marked : Set (Fin n))
    (htop : ∀ i j,j∈parents i→j.val< i.val)
    (relevant : Fin n→Prop)
    (hclosed : ∀ i j,relevant i→j∈parents i→ relevant j)
    (op : (i : Fin n)→C→((j : {j : Fin n // j∈parents i})→V j.val)→V i)
    (hsource : ∀ i,parents i=∅→i∉marked→∀ t t' x c,
      mixedResponse (withReader M (read i)) t x c=
      mixedResponse (withReader M (read i)) t' x c)
    (hinit : ∀ i,parents i=∅→
      (∀ s t x c,mixedResponse (withReader M (read i)) (some s) x c=
        mixedResponse (withReader M (read i)) (some t) x c) ∨
      (∀ t x c c',mixedResponse (withReader M (read i)) (some t) x c=
        mixedResponse (withReader M (read i)) (some t) x c'))
    (hlocal : ∀ i,parents i≠∅→∀ d : M.D,
      read i d=op i d.val.2 (fun j=>read j.val d))
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (hn : ∀ c,0<nu c)
    (hn1 : ∑ c,nu c=1)
    (o : Fin n) (ho : relevant o) (f : S→C→V o) (k : ℝ)
    (hmax : actualMaxRegeneration (withReader M (read o)) mu nu≤k)
    (hgap : 0<‖targetContent (classMass sigma mu) nu f‖-
      naturalError (withReader M (read o)) mu nu f-
      Real.sqrt ((Fintype.card S:ℝ)-1)*k) :
    let W := fun i t x c=>mixedResponse (withReader M (read i)) (some t) x c
    ∃ i,relevant i ∧ i.val≤o.val ∧
      valueContent (withReader M (read i)) mu nu≠0 ∧
      (∀ j,relevant j→j.val< i.val→valueContent (withReader M (read j)) mu nu=0) ∧
      parents i≠∅ ∧ FromMarked parents marked i ∧
      ¬ ∃ (L : ((j : {j : Fin n // j∈parents i})→V j.val)→ₗ[ℝ] V i) (b : V i),
        ∀ t x c,W i t x c=L (fun j=>W j.val t x c)+b := by
  exact physical_first_value_birth M read parents marked htop relevant hclosed op
    hsource hinit hlocal mu nu hmu1 hm hn hn1 o ho
    (sc6_positive_value_from_gap (withReader M (read o)) mu nu f k
      hmu hmu1 (fun c=>(hn c).le) hn1 hm hmax hgap)

end Graph

end

end LTIntRelease.LTInt.P05

