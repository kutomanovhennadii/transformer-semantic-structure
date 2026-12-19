/- Formation and reuse of semantic structures.
Related numbered paper statements: 321, 322, 339. -/
import LTIntRelease.Chapter06.Core.AnalyticSlot

import LTIntRelease.Chapter06.Core.ClassSignal

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators

noncomputable section

section ActualCausal

variable {X I O : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def coordBasis (i : I) : I → ℝ := fun j => if j=i then 1 else 0

theorem coordBasis_expansion (v : I → ℝ) :
    v=∑ i,v i • coordBasis i := by
  classical
  funext j
  simp [coordBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem covector_pairing (L : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    L v=∑ i,L (coordBasis i)*v i := by
  calc
    _ = L (∑ i,v i • coordBasis i) := congrArg L (coordBasis_expansion v)
    _ = _ := by simp [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem tableBasis_single (k : X) (i : I) :
    tableBasis (k,i)=tableSingle k (coordBasis i) := by
  funext x j
  by_cases hx : x=k
  · subst x
    simp [tableBasis,tableSingle,coordBasis]
  · simp [tableBasis,tableSingle,hx]

-- Exact coordinate form of (4.1). Delta is the differential of the
-- full table risk; g is the differential of the loss at the real final
-- state, times its prefix mass. J is the actual derivative of the suffix.
-- The Euclidean transpose is represented by the ordinary coordinate
-- contraction; this statement needs no assumptions on the norms on Pi.

/- Paper statements 321 (partial), 322 (full). -/
theorem actual_prefix_sensitivity
    (ancestor : X → X → Prop) [DecidableRel ancestor]
    (U : Set (X → I → ℝ)) (ho : IsOpen U)
    (p : X → ℝ) (loss : X → (O → ℝ) → ℝ)
    (suffix : X → (X → I → ℝ) → (O → ℝ))
    (hc : CausalOn ancestor U suffix)
    (z : X → I → ℝ) (hz : z∈U)
    (ds : X → (X → I → ℝ) →L[ℝ] (O → ℝ))
    (dl : X → (O → ℝ) →L[ℝ] ℝ)
    (hs : ∀ x,HasFDerivAt (suffix x) (ds x) z)
    (hl : ∀ x,HasFDerivAt (loss x) (dl x) (suffix x z))
    (k : X) (i : I) :
    boundarySensitivity (fderiv ℝ (prefixRisk p loss suffix) z) k i =
      ∑ x∈univ.filter (fun x=>ancestor k x),∑ o,
        (p x*dl x (coordBasis o))*ds x (tableBasis (k,i)) o := by
  unfold boundarySensitivity
  rw [tableBasis_single]
  rw [causalBoundary_chain ancestor U ho p loss suffix hc z hz k (coordBasis i) ds dl hs hl]
  apply Finset.sum_congr rfl
  intro x hx
  rw [covector_pairing (dl x),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho'
  ring

end ActualCausal

section S1

variable {X Z S T I O J : Type*} [Fintype X] [Fintype Z] [Fintype S]
  [DecidableEq S] [Fintype T] [Fintype O] [Fintype I]

-- The zone Z is a subtype of prefixes in the actual instance, not the
-- set of all loss terms. Its inclusion inc is fixed before differentiation.

/- Paper statement 339 (partial). -/
theorem classReader_suffix_force (sigma : Z → S) (inc : Z → X)
    (ancestor : X → X → Prop) [DecidableRel ancestor]
    (delta : X → I → ℝ) (Jmat : X → X → I → O → ℝ)
    (g : X → O → ℝ)
    (hdelta : ∀ k i,delta k i=∑ x∈univ.filter (fun x=>ancestor k x),
      ∑ o,Jmat k x i o*g x o)
    (s : S) (i : I) :
    classSum sigma (fun z=>delta (inc z) i) s =
      ∑ z∈univ.filter (fun z=>sigma z=s),
        ∑ x∈univ.filter (fun x=>ancestor (inc z) x),
          ∑ o,Jmat (inc z) x i o*g x o := by
  unfold classSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [hdelta]

-- Formula (5.2), with every level's upper type included. The hypothesis
-- hparts is instantiated by language_ladder_score from the same μ/Y.
-- It does not require a unique upper type for the current prefix.

/- Paper statement 339 (partial). -/
theorem classReader_ladder_force (sigma : Z → S) (inc : Z → X)
    (ancestor : X → X → Prop) [DecidableRel ancestor]
    (delta : X → I → ℝ) (Jmat : X → X → I → O → ℝ)
    (g : X → O → ℝ) (gtype : T → X → O → ℝ)
    (hdelta : ∀ k i,delta k i=∑ x∈univ.filter (fun x=>ancestor k x),
      ∑ o,Jmat k x i o*g x o)
    (hparts : ∀ x o,g x o=∑ t,gtype t x o)
    (s : S) (i : I) :
    classSum sigma (fun z=>delta (inc z) i) s =
      ∑ t,∑ z∈univ.filter (fun z=>sigma z=s),
        ∑ x∈univ.filter (fun x=>ancestor (inc z) x),
          ∑ o,Jmat (inc z) x i o*gtype t x o := by
  rw [classReader_suffix_force sigma inc ancestor delta Jmat g hdelta s i]
  simp_rw [hparts,Finset.mul_sum]
  calc
    _ = ∑ z∈univ.filter (fun z=>sigma z=s),
          ∑ x∈univ.filter (fun x=>ancestor (inc z) x),
            ∑ t,∑ o,Jmat (inc z) x i o*gtype t x o := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ z∈univ.filter (fun z=>sigma z=s),
          ∑ t,∑ x∈univ.filter (fun x=>ancestor (inc z) x),
            ∑ o,Jmat (inc z) x i o*gtype t x o := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

end S1

section Role

variable {X S U I J K : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype U] [DecidableEq U] [Fintype I]

-- The full output matrix of an element seeing only one role receives
-- zero class-dependent contribution. This is not a claim about the
-- remaining mean or within-class components.

theorem single_role_class_force (sigma : X → S) (role : X → U)
    (w : X → ℝ) (D : S → I → ℝ) (feature : U → J → ℝ)
    (hw : ∑ x,w x=1) (hind : ClassIndependentRole sigma role w) :
    (fun i j=>∑ x,w x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*
        feature (role x) j)=0 := by
  exact single_role_value_signal_zero role w
    (fun x i=>D (sigma x) i-∑ y,w y*D (sigma y) i) feature
    (fun u i=>centered_class_role_zero sigma role w D hind hw u i)

-- The same conditional-independence identity applies to every effective
-- coordinate A·Da, so this is the settings component of S(2v).

/- Paper statement 339 (partial). -/
theorem single_role_setting_force (sigma : X → S) (role : X → U)
    (w : X → ℝ) (D : S → I → ℝ) (effective : U → I → K → ℝ)
    (hw : ∑ x,w x=1) (hind : ClassIndependentRole sigma role w) :
    ∀ k,∑ x,∑ i,w x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*
      effective (role x) i k=0 := by
  intro k
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [classSum_mul_right role
    (fun x=>w x*(D (sigma x) i-∑ y,w y*D (sigma y) i))
    (fun u=>effective u i k)]
  simp [centered_class_role_zero sigma role w D hind hw]

-- Without genuine combination the surviving signal is exactly the
-- conditional projection onto the observed role. This identity is
-- valid for correlated roles and is not restricted to a product law.

/- Paper statement 339 (partial). -/
theorem single_role_projected_force (role : X → U) (w : X → ℝ)
    (d : X → I → ℝ) (feature : U → J → ℝ)
    (hm : ∀ u,classMass role w u≠0) :
    ∀ i j,(∑ x,w x*d x i*feature (role x) j)=
      ∑ u,classMass role w u*classMean role w (fun x=>d x i) u*feature u j := by
  intro i j
  rw [classSum_mul_right role (fun x=>w x*d x i) (fun u=>feature u j)]
  simp_rw [classMean_mass role w (fun x=>d x i) _ (hm _)]

end Role

section S3

variable {X S I F : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype F] [Fintype I]

-- The indicator is extended by zero OUTSIDE the zone. The stationarity
-- premise is a coordinate of the whole risk, not a per-zone balance.

/- Paper statement 339 (partial). -/
theorem whole_zone_indicator_balance (tag : X → Option S) (s : S)
    (delta : X → I → ℝ) (feature : F → X → ℝ) (c : F → ℝ)
    (hrep : ∀ x,(if tag x=some s then (1:ℝ) else 0)=∑ f,c f*feature f x)
    (hbal : ∀ f i,∑ x,delta x i*feature f x=0) :
    ∀ i,classSum tag (fun x=>delta x i) (some s)=0 :=
  class_indicator_balance tag (some s) delta feature c hrep hbal

end S3

section S4

variable {X U I J W : Type*} [Fintype X] [Fintype U] [DecidableEq U]
  [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq I] [DecidableEq J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

-- Compose B(a,b) with the actual analytic inactive-slot theorem.
-- B(c) supplies hn from the nonzero terminal g guaranteed by deficit.
-- Crucially span uses ONLY settings in the actual admissible open set.

theorem working_inactive_excluded
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (u : X→U) (hu : Function.Injective u)
    (feature : W→U→J→ℝ) (D : Set W) (w0 : W)
    (hw0 : w0∈D) (ho : IsOpen D) (hconn : IsPreconnected D)
    (hana : ∀ v j,AnalyticOnNhd ℝ (fun w=>feature w v j) D)
    (hspan : Submodule.span ℝ
      (Set.range (fun wj : D×J=>fun v=>feature wj.1.val v wj.2))=⊤)
    (hn : ∃ x i,boundarySensitivity L x i≠0) :
    ¬ IsLocalMin (fun z : (I→J→ℝ)×W=>
      R (slotTable b z.1 (fun x=>feature z.2 (u x)))) (0,w0) := by
  obtain ⟨w,i,j,hnz⟩:=visible_of_nonzero_sensitivity u hu
    (boundarySensitivity L) (fun w : D=>feature w.val) hspan hn
  apply actual_inactive_not_local_min R b (fun w x=>feature w (u x))
    D w0 hw0 ho hconn L hR (fun x j=>hana (u x) j)
  exact ⟨w.val,w.property,i,j,hnz⟩

end S4

end

end LTIntRelease.LTInt.P05

