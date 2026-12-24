/- Formation and reuse of semantic structures.
In the paper: Sections 6.4, 6.5, 6.6.
Related paper statements: Proposition 605, Theorem 621, Theorem 623, Corollary 626,
  Corollary 627. -/
import LTIntRelease.Chapter06.Core.ReuseAssembly

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

section PortProjection
variable {P : Type*} {V : P → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

def portEval (i : P) : ((j : P) → V j) →ₗ[ℝ] V i where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X S C : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]

theorem rawQ_port_eval (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hnu : ∑ c,nu c=1) (F : X→C→((j : P)→V j))
    (i : P) (s : S) (c : C) :
    rawQ sigma mu nu (fun x c=>F x c i) s c =
      rawQ sigma mu nu F s c i := by
  simpa [portEval] using
    (rawQ_affine sigma mu nu hnu F (portEval (V:=V) i) 0 s c)

theorem rawQ_ports_zero (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hnu : ∑ c,nu c=1) (F : X→C→((j : P)→V j))
    (h : ∀ i s c,rawQ sigma mu nu (fun x c=>F x c i) s c=0) :
    ∀ s c,rawQ sigma mu nu F s c=0 := by
  intro s c
  funext i
  rw [← rawQ_port_eval sigma mu nu hnu F i s c,h i s c]
  rfl

end PortProjection

section MixedProjection
variable {X S C H K : Type*} [Fintype X] [Fintype S] [Fintype C]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]

-- Independent donor value and context after averaging over recipients.
-- Not the natural diagonal, and not the projection of a fixed donor row.
def mixedRawQ (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (W : S→X→C→H) (s : S) (c : C) : H :=
  weightedCenter pi
    (fun t=>weightedMean mu (fun x=>weightedCenter nu (W t x) c)) s

theorem mixedRawQ_affine (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (hnu : ∑ c,nu c=1) (W : S→X→C→H)
    (L : H→ₗ[ℝ] K) (b : K) (s : S) (c : C) :
    mixedRawQ pi mu nu (fun t x c=>L (W t x c)+b) s c =
      L (mixedRawQ pi mu nu W s c) := by
  classical
  unfold mixedRawQ
  simp_rw [weightedCenter_affine nu hnu,weightedMean_linear]
  exact weightedCenter_linear pi
    (fun t=>weightedMean mu (fun x=>weightedCenter nu (W t x) c)) L s

theorem mixedRawQ_value_independent (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (hpi : ∑ s,pi s=1) (W : S→X→C→H)
    (h : ∀ t t' x c,W t x c=W t' x c) (s : S) (c : C) :
    mixedRawQ pi mu nu W s c=0 := by
  unfold mixedRawQ
  have he : (fun t=>weightedMean mu (fun x=>weightedCenter nu (W t x) c)) =
      fun _ : S=>weightedMean mu (fun x=>weightedCenter nu (W s x) c) := by
    funext t
    have hW : W t=W s := funext fun x=>funext (h t s x)
    rw [hW]
  rw [he]
  unfold weightedCenter weightedMean
  rw [← Finset.sum_smul,hpi,one_smul,sub_self]

theorem mixedRawQ_context_independent (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (hnu : ∑ c,nu c=1) (W : S→X→C→H)
    (h : ∀ t x c c',W t x c=W t x c') (s : S) (c : C) :
    mixedRawQ pi mu nu W s c=0 := by
  have hz : ∀ t x,weightedCenter nu (W t x) c=0 := by
    intro t x
    have he : W t x=(fun _ : C=>W t x c) := funext (fun d=>h t x d c)
    rw [he]
    unfold weightedCenter weightedMean
    rw [← Finset.sum_smul,hnu,one_smul,sub_self]
  unfold mixedRawQ
  simp_rw [hz]
  simp [weightedMean,weightedCenter]

end MixedProjection

section MixedPorts
variable {X S C P : Type*} [Fintype X] [Fintype S] [Fintype C]
  {V : P→Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module ℝ (V i)]

theorem mixedRawQ_port_eval (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (hnu : ∑ c,nu c=1) (W : S→X→C→((j : P)→V j))
    (i : P) (s : S) (c : C) :
    mixedRawQ pi mu nu (fun t x c=>W t x c i) s c =
      mixedRawQ pi mu nu W s c i := by
  simpa [portEval] using
    (mixedRawQ_affine pi mu nu hnu W (portEval (V:=V) i) 0 s c)

theorem mixedRawQ_ports_zero (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (hnu : ∑ c,nu c=1) (W : S→X→C→((j : P)→V j))
    (h : ∀ i s c,mixedRawQ pi mu nu (fun t x c=>W t x c i) s c=0) :
    ∀ s c,mixedRawQ pi mu nu W s c=0 := by
  intro s c
  funext i
  rw [← mixedRawQ_port_eval pi mu nu hnu W i s c,h i s c]
  rfl

end MixedPorts

section ActualCoordinates
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weightedL2_zero_iff_coordinates {I K : Type*} [Fintype I]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (p : I→ℝ) (hp : ∀ i,0<p i) (f : I→K) :
    weightedL2 p f=0 ↔ ∀ i,f i=0 := by
  constructor
  · intro h i
    have hi := congrArg (fun z : PiLp 2 (fun _ : I=>K)=>z i) h
    change Real.sqrt (p i) • f i=0 at hi
    exact (smul_eq_zero.mp hi).resolve_left (Real.sqrt_pos.2 (hp i)).ne'
  · intro h
    ext i
    simp [weightedL2_apply,h i]

theorem naturalContent_coordinates {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) (nu : C→ℝ) :
    naturalContent M mu nu =
      weightedL2 (classMass sigma mu)
        (fun s=>weightedL2 nu (rawQ sigma mu nu (naturalResponse M) s)) := by
  unfold naturalContent
  apply congrArg (weightedL2 (classMass sigma mu))
  funext s
  exact rawQ_weighted_class_table sigma mu nu (naturalResponse M) s

theorem valueContent_coordinates {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) (nu : C→ℝ) :
    valueContent M mu nu =
      weightedL2 (classMass sigma mu)
        (fun s=>weightedL2 nu
          (mixedRawQ (classMass sigma mu) mu nu
            (fun t=>mixedResponse M (some t)) s)) := by
  unfold valueContent meanResponse observedMixed contextCentered
  classical
  apply congrArg (weightedL2 (classMass sigma mu))
  funext s
  let L := weightedL2Map (H:=H) nu
  change weightedCenter (classMass sigma mu)
    (fun t=>weightedMean mu (fun x=>L (weightedCenter nu (mixedResponse M (some t) x)))) s =
      L (mixedRawQ (classMass sigma mu) mu nu (fun t=>mixedResponse M (some t)) s)
  simp_rw [weightedMean_linear]
  rw [weightedCenter_linear]
  apply congrArg L
  funext c
  rw [weightedCenter_context_eval]
  unfold mixedRawQ
  congr 1
  funext t
  exact weightedMean_context_eval mu
    (fun x=>weightedCenter nu (mixedResponse M (some t) x)) c

theorem valueContent_nonzero_iff_mixed {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0<classMass sigma mu s) (hn : ∀ c,0<nu c) :
    valueContent M mu nu≠0 ↔
      ∃ s c,mixedRawQ (classMass sigma mu) mu nu
        (fun t=>mixedResponse M (some t)) s c≠0 := by
  classical
  rw [valueContent_coordinates,ne_eq,weightedL2_zero_iff_coordinates _ hp]
  simp_rw [weightedL2_zero_iff_coordinates _ hn]
  push_neg
  rfl

theorem naturalContent_nonzero_iff_raw {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0<classMass sigma mu s) (hn : ∀ c,0<nu c) :
    naturalContent M mu nu≠0 ↔
      ∃ s c,rawQ sigma mu nu (naturalResponse M) s c≠0 := by
  classical
  rw [naturalContent_coordinates,ne_eq,weightedL2_zero_iff_coordinates _ hp]
  simp_rw [weightedL2_zero_iff_coordinates _ hn]
  push_neg
  rfl

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5);
   Corollary 627 "Formation from the value" (Section 6.6). -/
theorem actual_class_code_separation {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H) (s t : S)
    (hmu1 : ∑ x,mu x=1) (hp : ∀ u,0<classMass sigma mu u)
    (gap : ‖contextCentered nu (f s)-contextCentered nu (f t)‖ >
      (Real.sqrt ((1-classMass sigma mu s)/classMass sigma mu s)*
        actualRegeneration M mu nu (some s)+
        ‖classResponse M mu nu (some s) s-contextCentered nu (f s)‖)+
      (Real.sqrt ((1-classMass sigma mu t)/classMass sigma mu t)*
        actualRegeneration M mu nu (some t)+
        ‖classResponse M mu nu (some t) t-contextCentered nu (f t)‖)) :
    meanResponse M mu nu (some s)≠meanResponse M mu nu (some t) ∧
      M.value (some s)≠M.value (some t) := by
  have hp1 : ∑ u,classMass sigma mu u=1 := by
    rw [classMass_total sigma mu,hmu1]
  have hm : ∀ u,rowMean (classMass sigma mu) (actualClassTable M mu nu) u =
      meanResponse M mu nu (some u) :=
    fun u => mean_response_by_classes M mu nu (some u) (fun v=>(hp v).ne')
  have hg := class_separation (classMass sigma mu) hp hp1 (actualClassTable M mu nu)
    (fun u=>contextCentered nu (f u)) s t (by
      simpa only [← natural_regeneration_eq M mu nu,actualClassTable] using gap)
  rw [hm s,hm t] at hg
  exact ⟨hg,value_code_separation M mu nu s t hg⟩

end ActualCoordinates

section GraphBirth
variable {n : ℕ} {X S C : Type*} [Fintype X] [Fintype S] [Fintype C]
  {V : Fin n→Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module ℝ (V i)]

-- Relevant is instantiated as the ancestor closure of the observed
-- group. Boundary source ports depend on at most one of value/context.
-- All physical parents, including preserved context ports, are included.
/- Paper: Proposition 605 "First formation" (Section 6.4);
   Corollary 626 "First connection of the record with the context" (Section 6.6). -/
theorem first_mixed_value_birth
    (parents : Fin n→Finset (Fin n)) (marked : Set (Fin n))
    (htop : ∀ i j,j∈parents i→j.val< i.val)
    (relevant : Fin n→Prop)
    (hclosed : ∀ i j,relevant i→j∈parents i→ relevant j)
    (W : (i : Fin n)→S→X→C→V i)
    (op : (i : Fin n)→C→((j : {j : Fin n // j∈parents i})→V j.val)→V i)
    (hsource : ∀ i,parents i=∅→i∉marked→∀ t t' x c,W i t x c=W i t' x c)
    (hinit : ∀ i,parents i=∅→
      (∀ t t' x c,W i t x c=W i t' x c) ∨
      (∀ t x c c',W i t x c=W i t x c'))
    (hlocal : ∀ i,parents i≠∅→∀ t x c,W i t x c=op i c (fun j=>W j.val t x c))
    (pi : S→ℝ) (mu : X→ℝ) (nu : C→ℝ)
    (hp : ∑ s,pi s=1) (hn : ∑ c,nu c=1)
    (o : Fin n) (ho : relevant o)
    (hq : ∃ s c,mixedRawQ pi mu nu (W o) s c≠0) :
    ∃ i, relevant i ∧ i.val≤o.val ∧
      (∃ s c,mixedRawQ pi mu nu (W i) s c≠0) ∧
      (∀ j,relevant j→j.val< i.val→∀ s c,mixedRawQ pi mu nu (W j) s c=0) ∧
      parents i≠∅ ∧ FromMarked parents marked i ∧
      ¬ ∃ (L : ((j : {j : Fin n // j∈parents i})→V j.val)→ₗ[ℝ] V i) (b : V i),
        ∀ t x c,W i t x c=L (fun j=>W j.val t x c)+b := by
  classical
  let P : ℕ→Prop := fun k=>∃ i : Fin n,i.val=k ∧ relevant i ∧
    ∃ s c,mixedRawQ pi mu nu (W i) s c≠0
  have hP : ∃ k,P k := ⟨o.val,o,rfl,ho,hq⟩
  obtain ⟨i,hi,hrel,hiq⟩ := Nat.find_spec hP
  have hle : i.val≤o.val := by
    rw [hi]
    exact Nat.find_min' hP (show P o.val from ⟨o,rfl,ho,hq⟩)
  have hfirst : ∀ j,relevant j→j.val< i.val→∀ s c,mixedRawQ pi mu nu (W j) s c=0 := by
    intro j hj hjlt s c
    by_contra hnz
    have hmin := Nat.find_min' hP (show P j.val from ⟨j,rfl,hj,s,c,hnz⟩)
    omega
  obtain ⟨s,c,hnz⟩ := hiq
  have hns : parents i≠∅ := by
    intro hs
    rcases hinit i hs with hv|hc
    · exact hnz (mixedRawQ_value_independent pi mu nu hp (W i) hv s c)
    · exact hnz (mixedRawQ_context_independent pi mu nu hn (W i) hc s c)
  have hdesc : FromMarked parents marked i := by
    by_contra hd
    apply hnz
    exact mixedRawQ_value_independent pi mu nu hp (W i)
      (fun t t' x c=>non_descendant_fixed parents marked htop W op hsource hlocal
        i hd t t' x c) s c
  refine ⟨i,hrel,hle,⟨s,c,hnz⟩,hfirst,hns,hdesc,?_⟩
  rintro ⟨L,b,hL⟩
  let F := fun t x c (j : {j : Fin n // j∈parents i})=>W j.val t x c
  have hF : ∀ s c,mixedRawQ pi mu nu F s c=0 :=
    mixedRawQ_ports_zero pi mu nu hn F
      (fun j=>hfirst j.val (hclosed i j.val hrel j.property) (htop i j.val j.property))
  have he : W i=fun t x c=>L (F t x c)+b :=
    funext fun t=>funext fun x=>funext (hL t x)
  apply hnz
  rw [he,mixedRawQ_affine pi mu nu hn F L b,hF s c,map_zero]

-- Retain neutral donor. Quantitative local_same_act_scores gives
-- hchange at this very event. Both traversals have the same context.
/- Paper: Theorem 623 "Reading in a natural act" (Section 6.6). -/
theorem actual_changed_event_has_marked_parent
    (parents : Fin n→Finset (Fin n)) (marked : Set (Fin n))
    (htop : ∀ i j,j∈parents i→j.val< i.val)
    (W : (i : Fin n)→Option S→X→C→V i)
    (op : (i : Fin n)→C→((j : {j : Fin n // j∈parents i})→V j.val)→V i)
    (hsource : ∀ i,parents i=∅→i∉marked→∀ t t' x c,W i t x c=W i t' x c)
    (hlocal : ∀ i,parents i≠∅→∀ t x c,W i t x c=op i c (fun j=>W j.val t x c))
    (i : Fin n) (hi : parents i≠∅)
    (hchange : ¬∀ t t' x c,W i t x c=W i t' x c) :
    FromMarked parents marked i ∧
      ∃ j : {j : Fin n // j∈parents i}, ∃ t t' x c,
        W j.val t x c≠W j.val t' x c := by
  classical
  have hd : FromMarked parents marked i := by
    by_contra hd
    exact hchange (fun t t' x c=>non_descendant_fixed parents marked htop W op
      hsource hlocal i hd t t' x c)
  push_neg at hchange
  obtain ⟨t,t',x,c,hnz⟩ := hchange
  rw [hlocal i hi t x c,hlocal i hi t' x c] at hnz
  obtain ⟨j,hj⟩ := changed_output_has_changed_input (op i c)
    (fun j=>W j.val t x c) (fun j=>W j.val t' x c) hnz
  exact ⟨hd,j,t,t',x,c,hj⟩

end GraphBirth

section NaturalBirth
variable {X S C P H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  {V : P→Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module ℝ (V i)]
  [AddCommGroup H] [Module ℝ H]

-- Affine input span on every actual parent port.
/- Paper: Proposition 605 "First formation" (Section 6.4);
   Theorem 623 "Reading in a natural act" (Section 6.6). -/
theorem natural_birth_nonaffine_ports (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hn : ∑ c,nu c=1) (F : X→C→((j : P)→V j)) (Y : X→C→H)
    (hin : ∀ j s c,rawQ sigma mu nu (fun x c=>F x c j) s c=0)
    (hout : ∃ s c,rawQ sigma mu nu Y s c≠0) :
    ¬ ∃ (L : ((j : P)→V j)→ₗ[ℝ] H) (b : H),
      ∀ x c,Y x c=L (F x c)+b :=
  natural_birth_nonaffine sigma mu nu hn F Y
    (rawQ_ports_zero sigma mu nu hn F hin) hout

end NaturalBirth
end
end LTIntRelease.LTInt.P05
