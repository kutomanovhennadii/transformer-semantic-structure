/- Formation and reuse of semantic structures.
Related numbered paper statements: 353, 355, 358, 359. -/
import LTIntRelease.Chapter06.Core.StructuralReuse

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section SharedIntervention

variable {X S C E H K : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- All port observations share exactly the same admissible cut, values,
-- residuals, natural inputs and intervention; only the reader changes.

def withReader {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (r : M.D→K) : MarkedMix (C:=C) (E:=E) (H:=K) sigma where
  z0 := M.z0
  value := M.value
  residual := M.residual
  actual := M.actual
  neutral := M.neutral
  natural_eq := M.natural_eq
  D := M.D
  valid := M.valid
  comp := r

theorem withReader_natural {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (r : M.D→K) (x : X) (c : C) :
    naturalResponse (withReader M r) x c =
      mixedResponse (withReader M r) (some (sigma x)) x c :=
  (mixed_natural_diagonal (withReader M r) x c).symm

end SharedIntervention

section PhysicalGraph

variable {n : ℕ} {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Fin n→Type*} [∀ i,NormedAddCommGroup (V i)]
  [∀ i,InnerProductSpace ℝ (V i)]

-- Local equations are equations of actual readers on the domain, not
-- independently specified mixed tables or unrelated interventions.

/- Paper statement 353 (full). -/
theorem physical_graph_bypass {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (read : (i : Fin n)→M.D→V i)
    (parents : Fin n→Finset (Fin n)) (marked : Set (Fin n))
    (htop : ∀ i j,j∈parents i→j.val< i.val)
    (op : (i : Fin n)→C→((j : {j : Fin n // j∈parents i})→V j.val)→V i)
    (hsource : ∀ i,parents i=∅→i∉marked→∀ t t' x c,
      mixedResponse (withReader M (read i)) t x c=
      mixedResponse (withReader M (read i)) t' x c)
    (hlocal : ∀ i,parents i≠∅→∀ d : M.D,
      read i d=op i d.val.2 (fun j=>read j.val d))
    (mu : X→ℝ) (nu : C→ℝ) (hmu1 : ∑ x,mu x=1)
    (i : Fin n) (hi : ¬ FromMarked parents marked i) :
    (∀ t,fixedContent (withReader M (read i)) mu nu t=
      naturalContent (withReader M (read i)) mu nu) ∧
    valueContent (withReader M (read i)) mu nu=0 := by
  let W := fun i t x c=>mixedResponse (withReader M (read i)) t x c
  have hloc : ∀ i,parents i≠∅→∀ t x c,W i t x c=
      op i c (fun j=>W j.val t x c) := by
    intro j hj t x c
    exact hlocal j hj ⟨(M.z0+M.value t+M.residual x,c),M.valid t x c⟩
  have hf := non_descendant_fixed parents marked htop W op hsource hloc i hi
  exact ⟨fun t=>bypass_fixed_content_eq (withReader M (read i)) mu nu hf t,
    bypass_value_content_zero (withReader M (read i)) mu nu hmu1 hf⟩

-- The same physical event is naturally new, causally reached,
-- actually changes through a parent, and has both positive scores.

/- Paper statements 355 (partial), 359 (partial). -/
theorem physical_same_act_reuse {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (read : (i : Fin n)→M.D→V i)
    (parents : Fin n→Finset (Fin n)) (marked : Set (Fin n))
    (htop : ∀ i j,j∈parents i→j.val< i.val)
    (op : (i : Fin n)→C→((j : {j : Fin n // j∈parents i})→V j.val)→V i)
    (hsource : ∀ i,parents i=∅→i∉marked→∀ t t' x c,
      mixedResponse (withReader M (read i)) t x c=
      mixedResponse (withReader M (read i)) t' x c)
    (hlocal : ∀ i,parents i≠∅→∀ d : M.D,
      read i d=op i d.val.2 (fun j=>read j.val d))
    (mu : X→ℝ) (nu : C→ℝ) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (hn : ∀ c,0<nu c)
    (hn1 : ∑ c,nu c=1)
    (i : Fin n) (hi : parents i≠∅)
    (hfirst : ∀ j∈parents i,naturalContent (withReader M (read j)) mu nu=0)
    (h0 : actualRegeneration (withReader M (read i)) mu nu none<
      ‖naturalContent (withReader M (read i)) mu nu‖)
    (hv : regenerationHat (classMass sigma mu)
      (actualClassTable (withReader M (read i)) mu nu)<
      ‖naturalContent (withReader M (read i)) mu nu‖) :
    let Mi := withReader M (read i)
    let W := fun j t x c=>mixedResponse (withReader M (read j)) t x c
    (¬ ∃ (L : ((j : {j : Fin n // j∈parents i})→V j.val)→ₗ[ℝ] V i) (b : V i),
      ∀ x c,naturalResponse Mi x c=
        L (fun j=>naturalResponse (withReader M (read j.val)) x c)+b) ∧
    FromMarked parents marked i ∧
    (∃ j : {j : Fin n // j∈parents i}, ∃ t t' x c,W j.val t x c≠W j.val t' x c) ∧
    0<‖naturalContent Mi mu nu‖-
      ⟪‖naturalContent Mi mu nu‖⁻¹ • naturalContent Mi mu nu,
        fixedContent Mi mu nu none⟫_ℝ ∧
    0<⟪‖naturalContent Mi mu nu‖⁻¹ • naturalContent Mi mu nu,
        valueContent Mi mu nu⟫_ℝ ∧
    0<‖valueContent Mi mu nu‖ := by
  dsimp
  let Mi := withReader M (read i)
  let W := fun j t x c=>mixedResponse (withReader M (read j)) t x c
  have hs := local_same_act_scores Mi mu nu hmu1 hm h0 hv
  have ha : 0<‖naturalContent Mi mu nu‖ := by
    have h := norm_nonneg (fixedContent Mi mu nu none)
    rw [fixedContent_norm Mi mu nu none] at h
    linarith
  have hout := (naturalContent_nonzero_iff_raw Mi mu nu hm hn).mp
    (norm_pos_iff.mp ha)
  have hin : ∀ (j : {j : Fin n // j∈parents i}) s c,
      rawQ sigma mu nu (naturalResponse (withReader M (read j.val))) s c=0 := by
    intro j s c
    by_contra h
    exact ((naturalContent_nonzero_iff_raw (withReader M (read j.val)) mu nu hm hn).mpr
      ⟨s,c,h⟩) (hfirst j.val j.property)
  have hna := natural_birth_nonaffine_ports sigma mu nu hn1
    (fun x c (j : {j : Fin n // j∈parents i})=>
      naturalResponse (withReader M (read j.val)) x c)
    (naturalResponse Mi) hin hout
  have hloc : ∀ j,parents j≠∅→∀ t x c,W j t x c=
      op j c (fun k=>W k.val t x c) := by
    intro j hj t x c
    exact hlocal j hj ⟨(M.z0+M.value t+M.residual x,c),M.valid t x c⟩
  have hd := actual_changed_event_has_marked_parent parents marked htop W op
    hsource hloc i hi hs.1
  exact ⟨hna,hd.1,hd.2,hs.2.1,hs.2.2.1,hs.2.2.2⟩

-- First mixed birth in the ancestor-closed relevant region.
-- The terminal positive value contrast is measured from the shared cut.

/- Paper statement 358 (full). -/
theorem physical_first_value_birth {sigma : X→S}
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
    (mu : X→ℝ) (nu : C→ℝ) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (hn : ∀ c,0<nu c)
    (hn1 : ∑ c,nu c=1)
    (o : Fin n) (ho : relevant o)
    (hq : valueContent (withReader M (read o)) mu nu≠0) :
    let W := fun i t x c=>mixedResponse (withReader M (read i)) (some t) x c
    ∃ i,relevant i ∧ i.val≤o.val ∧
      valueContent (withReader M (read i)) mu nu≠0 ∧
      (∀ j,relevant j→j.val< i.val→valueContent (withReader M (read j)) mu nu=0) ∧
      parents i≠∅ ∧ FromMarked parents marked i ∧
      ¬ ∃ (L : ((j : {j : Fin n // j∈parents i})→V j.val)→ₗ[ℝ] V i) (b : V i),
        ∀ t x c,W i t x c=L (fun j=>W j.val t x c)+b := by
  dsimp
  let W := fun i t x c=>mixedResponse (withReader M (read i)) (some t) x c
  have hp1 : ∑ s,classMass sigma mu s=1 := by rw [classMass_total sigma mu,hmu1]
  have hloc : ∀ i,parents i≠∅→∀ t x c,W i t x c=
      op i c (fun j=>W j.val t x c) := by
    intro i hi t x c
    exact hlocal i hi ⟨(M.z0+M.value (some t)+M.residual x,c),M.valid (some t) x c⟩
  have hsrc : ∀ i,parents i=∅→i∉marked→∀ t t' x c,W i t x c=W i t' x c :=
    fun i hi hmark t t' x c=>hsource i hi hmark (some t) (some t') x c
  obtain ⟨i,hir,hle,hne,hprev,hip,hmark,hna⟩ :=
    first_mixed_value_birth parents marked htop relevant hclosed W op hsrc hinit hloc
      (classMass sigma mu) mu nu hp1 hn1 o ho
      ((valueContent_nonzero_iff_mixed (withReader M (read o)) mu nu hm hn).mp hq)
  refine ⟨i,hir,hle,(valueContent_nonzero_iff_mixed (withReader M (read i)) mu nu hm hn).mpr hne,
    ?_,hip,hmark,hna⟩
  intro j hj hjlt
  by_contra hjne
  obtain ⟨s,c,hsc⟩ :=
    (valueContent_nonzero_iff_mixed (withReader M (read j)) mu nu hm hn).mp hjne
  exact hsc (hprev j hj hjlt s c)

end PhysicalGraph

end

end LTIntRelease.LTInt.P05

