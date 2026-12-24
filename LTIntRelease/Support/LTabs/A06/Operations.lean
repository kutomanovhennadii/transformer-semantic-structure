/- Shared formal support for the paper results.
In the paper: Section 1.5.
Related paper statements: Definition 60, Proposition 62, Proposition 64, Definition 65,
  Proposition 66. -/
import LTIntRelease.Support.LTabs.A01
import LTIntRelease.Support.LTabs.A04.FinalBridges
import Mathlib

namespace LTIntRelease.LTabs.A06
open scoped BigOperators
open Set
noncomputable section

-- Domains are part of the intervention, not an artificial totalization.
/- Paper: Definition 60 "Structural intervention" (Section 1.5);
   Proposition 62 "Composition of interventions" (Section 1.5). -/
structure Intervention (M N : Type*) where
  dom : Set M
  act : M → N

def Intervention.comp {M N P : Type*}
    (J : Intervention N P) (I : Intervention M N) : Intervention M P :=
  ⟨{m | m ∈ I.dom ∧ I.act m ∈ J.dom}, J.act ∘ I.act⟩

def Intervention.identity (M : Type*) : Intervention M M :=
  ⟨Set.univ, id⟩

-- Equality of partial computations ignores irrelevant values outside their domains.
def Intervention.Agrees {M N : Type*} (I J : Intervention M N) : Prop :=
  I.dom = J.dom ∧ ∀ m ∈ I.dom, I.act m = J.act m

/- Paper: Proposition 62 "Composition of interventions" (Section 1.5). -/
theorem intervention_comp_dom {M N P : Type*}
    (J : Intervention N P) (I : Intervention M N) (m : M) :
    m ∈ (J.comp I).dom ↔ m ∈ I.dom ∧ I.act m ∈ J.dom := Iff.rfl

/- Paper: Proposition 62 "Composition of interventions" (Section 1.5). -/
theorem intervention_comp_assoc {M N P Q : Type*}
    (K : Intervention P Q) (J : Intervention N P) (I : Intervention M N) :
    (K.comp J).comp I = K.comp (J.comp I) := by
  unfold Intervention.comp
  congr 1
  ext m
  change (m ∈ I.dom ∧ (I.act m ∈ J.dom ∧ J.act (I.act m) ∈ K.dom)) ↔
    ((m ∈ I.dom ∧ I.act m ∈ J.dom) ∧ J.act (I.act m) ∈ K.dom)
  tauto

/- Paper: Proposition 62 "Composition of interventions" (Section 1.5). -/
theorem intervention_identity_left {M N : Type*} (I : Intervention M N) :
    (Intervention.identity N).comp I = I := by
  cases I
  simp [Intervention.identity, Intervention.comp, Function.comp_def]

/- Paper: Proposition 62 "Composition of interventions" (Section 1.5). -/
theorem intervention_identity_right {M N : Type*} (I : Intervention M N) :
    I.comp (Intervention.identity M) = I := by
  cases I
  simp [Intervention.identity, Intervention.comp, Function.comp_def]

-- Update a slot of a dependent product. Shared parameters are single slots.
/- Paper: Proposition 64 "Independent assignments and order" (Section 1.5). -/
def assignSlot {J : Type*} [DecidableEq J] {G : J → Type*}
    (a : J) (v : G a) (g : ∀ j, G j) : ∀ j, G j :=
  Function.update g a v

/- Paper: Proposition 64 "Independent assignments and order" (Section 1.5). -/
theorem assignSlot_comm {J : Type*} [DecidableEq J] {G : J → Type*}
    (a b : J) (v : G a) (w : G b) (g : ∀ j, G j) (hab : a ≠ b) :
    assignSlot a v (assignSlot b w g) = assignSlot b w (assignSlot a v g) := by
  funext j
  by_cases ha : j = a
  · subst j
    simp [assignSlot, Function.update, hab, Ne.symm hab]
  · by_cases hb : j = b
    · subst j
      simp [assignSlot, Function.update, hab, Ne.symm hab]
    · simp [assignSlot, Function.update, ha, hb]

/- Paper: Proposition 64 "Independent assignments and order" (Section 1.5). -/
theorem assignSlot_last {J : Type*} [DecidableEq J] {G : J → Type*}
    (a : J) (v w : G a) (g : ∀ j, G j) :
    assignSlot a v (assignSlot a w g) = assignSlot a v g := by
  funext j
  by_cases h : j = a
  · subst j
    simp [assignSlot, Function.update]
  · simp [assignSlot, Function.update, h]

theorem zero_shift_not_commute (δ : ℝ) (hδ : δ ≠ 0) :
    (fun _ : ℝ => (0 : ℝ)) ∘ (fun t => t+δ) ≠
      (fun t => t+δ) ∘ (fun _ : ℝ => (0 : ℝ)) := by
  intro h
  have hh := congrFun h 0
  simp [Function.comp_def] at hh
  exact hδ hh.symm

-- Gates control the whole contribution after all affine biases
-- which are part of that contribution; shared b is kept outside the sum.
/- Paper: Definition 65 "Contribution multipliers" (Section 1.5);
   Proposition 66 "Exact effect of switching off" (Section 1.5). -/
def gateSum {J X Y : Type*} [Fintype J] [AddCommGroup Y] [Module ℝ Y]
    (R b : X → Y) (C : J → X → Y) (g : J → ℝ) (x : X) : Y :=
  R x + b x + ∑ j, g j • C j x

/- Paper: Proposition 66 "Exact effect of switching off" (Section 1.5). -/
theorem gateSum_delta {J X Y : Type*} [Fintype J]
    [AddCommGroup Y] [Module ℝ Y] (R b : X → Y) (C : J → X → Y)
    (g k : J → ℝ) (x : X) :
    gateSum R b C k x - gateSum R b C g x =
      ∑ j, (k j-g j) • C j x := by
  simp only [gateSum, sub_smul, Finset.sum_sub_distrib]
  abel

theorem gateSum_all_zero {J X Y : Type*} [Fintype J]
    [AddCommGroup Y] [Module ℝ Y] (R b : X → Y) (C : J → X → Y) (x : X) :
    gateSum R b C (fun _ => 0) x = R x+b x := by
  simp [gateSum]

/- Paper: Proposition 66 "Exact effect of switching off" (Section 1.5). -/
theorem gateSum_keep {J X Y : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup Y] [Module ℝ Y] (R b : X → Y) (C : J → X → Y)
    (S : Finset J) (x : X) :
    gateSum R b C (fun j => if j ∈ S then 1 else 0) x =
      R x+b x+∑ j ∈ S, C j x := by
  classical
  simp only [gateSum, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter]
  simp

theorem gate_linear {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (O : X →ₗ[ℝ] Y) (g : ℝ) (z : X) :
    O (g • z) = g • O z := map_smul O g z

theorem gate_affine_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (O : X →ₗ[ℝ] Y) (b : Y) :
    O 0 + b = b := by simp

theorem preNorm_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (N C : X → X) (x : X) : x + (0:ℝ) • C (N x) = x := by simp

theorem postNorm_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (N C : X → X) (x : X) : N (x + (0:ℝ) • C x) = N x := by simp

-- Purely algebraic bridge; no correctness or error event.
def localDifference {X Y : Type*} [AddCommGroup Y]
    (F U : X → Y) (y : X) : Y := U y-F y

theorem local_split {X Y : Type*} [AddCommGroup Y]
    (F U : X → Y) (x y : X) :
    U y-F x = (F y-F x)+localDifference F U y := by
  unfold localDifference
  abel

theorem local_split_alt {X Y : Type*} [AddCommGroup Y]
    (F U : X → Y) (x y : X) :
    U y-F x = (U y-U x)+localDifference F U x := by
  unfold localDifference
  abel

theorem local_split_average {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F U : X → Y) (D : Set X) (ho : IsOpen D)
    (hf : ContDiffOn ℝ 1 F D) (x y : X)
    (hs : MapsTo (A01.segment x (y-x)) (Icc (0:ℝ) 1) D) :
    U y-F x = A01.averageDerivative F x (y-x) (y-x)+localDifference F U y := by
  have hi := A01.exact_increment F D ho hf x (y-x) hs
  have hy : x+(y-x)=y := by abel
  rw [hy] at hi
  rw [local_split F U x y, hi]

theorem bridge_split {X X' Y Y' : Type*} [AddCommGroup Y']
    (F : X → X') (U : Y → Y') (C : X → Y) (C' : X' → Y')
    (x : X) (y : Y) :
    U y-C' (F x) = (U y-U (C x))+(U (C x)-C' (F x)) := by abel

theorem order_split {M Y : Type*} [AddCommGroup Y]
    (f : M → Y) (S P : M → M) (m : M) :
    f (P (S m))-f m = (f (S m)-f m)+(f (P (S m))-f (S m)) := by abel

theorem order_difference {M Y : Type*} [AddCommGroup Y]
    (f : M → Y) (S P : M → M) (m : M) :
    (f (P (S m))-f m)-(f (S (P m))-f m) =
      f (P (S m))-f (S (P m)) := by abel


-- Agreement on partial domains is respected by composition.
theorem agreement_comp {M N P : Type*} (I I' : Intervention M N)
    (J J' : Intervention N P) (hI : I.Agrees I') (hJ : J.Agrees J') :
    (J.comp I).Agrees (J'.comp I') := by
  rcases hI with ⟨hId,hIa⟩
  rcases hJ with ⟨hJd,hJa⟩
  constructor
  · ext m
    change (m ∈ I.dom ∧ I.act m ∈ J.dom) ↔
      (m ∈ I'.dom ∧ I'.act m ∈ J'.dom)
    constructor
    · rintro ⟨hm,hn⟩
      exact ⟨hId ▸ hm, by simpa [← hIa m hm,← hJd] using hn⟩
    · rintro ⟨hm,hn⟩
      have hm' : m ∈ I.dom := hId.symm ▸ hm
      exact ⟨hm', by simpa [hIa m hm',hJd] using hn⟩
  · intro m hm
    change m ∈ I.dom ∧ I.act m ∈ J.dom at hm
    change J.act (I.act m)=J'.act (I'.act m)
    rw [hJa _ hm.2,hIa _ hm.1]

/- Paper: Proposition 64 "Independent assignments and order" (Section 1.5). -/
def runWord {M : Type*} (w : List (M → M)) (m : M) : M :=
  w.foldl (fun x f => f x) m

theorem runWord_swap {M : Type*} (u v : List (M → M))
    (F G : M → M) (m : M) (h : ∀ x, F (G x)=G (F x)) :
    runWord (u ++ F :: G :: v) m=runWord (u ++ G :: F :: v) m := by
  simp only [runWord,List.foldl_append,List.foldl_cons]
  rw [h]

/- Paper: Proposition 64 "Independent assignments and order" (Section 1.5). -/
theorem runWord_perm {M : Type*} (w v : List (M → M))
    (hp : w.Perm v) (h : ∀ F G : M → M, F ∈ w → G ∈ w →
      ∀ x, F (G x)=G (F x)) (m : M) : runWord w m=runWord v m := by
  induction hp generalizing m with
  | nil => rfl
  | cons F hp ih =>
    apply ih
    intro A B ha hb
    exact h A B (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
  | swap F G w =>
    simp only [runWord,List.foldl_cons]
    rw [h F G (by simp) (by simp)]
  | trans hp hq ihp ihq =>
    rw [ihp h m]
    apply ihq
    intro A B ha hb
    exact h A B (hp.mem_iff.mpr ha) (hp.mem_iff.mpr hb)

-- Exact full difference after a common nonlinear map.
theorem local_post_average {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (G : X → Y) (D : Set X) (ho : IsOpen D) (hg : ContDiffOn ℝ 1 G D)
    (u v : X) (hs : MapsTo (A01.segment u (v-u)) (Icc (0:ℝ) 1) D) :
    G v-G u=A01.averageDerivative G u (v-u) (v-u) := by
  have hi := A01.exact_increment G D ho hg u (v-u) hs
  have hv : u+(v-u)=v := by abel
  simpa only [hv] using hi

theorem local_difference_change {X Y : Type*} [AddCommGroup Y]
    (F U : X → Y) (x y : X) :
    localDifference F U y-localDifference F U x=(U y-U x)-(F y-F x) := by
  unfold localDifference
  abel

-- Instantiate the already verified recurrence, no new accumulation law.
theorem neutral_run {X : ℕ → Type*}
    [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
    (F U : ∀ l, X l → X (l+1)) (x y : ∀ l, X l)
    (B : ∀ l, X l →L[ℝ] X (l+1))
    (hx : ∀ l,x (l+1)=F l (x l)) (hy : ∀ l,y (l+1)=U l (y l))
    (hB : ∀ l,F l (y l)-F l (x l)=B l (y l-x l)) (L : ℕ) :
    y L-x L=A01.linProp B L (y 0-x 0)+
      ∑ j : Fin L,A01.sourceAt B (fun l => localDifference (F l) (U l) (y l)) L j := by
  let r : ∀ l, X (l+1) := fun l => localDifference (F l) (U l) (y l)
  have hrec : ∀ l, y (l+1)-x (l+1)=B l (y l-x l)+r l := by
    intro l
    rw [hx l,hy l,local_split (F l) (U l),hB l]
  rw [A01.forcedRun_eq_of_recursion B r (fun l => y l-x l) hrec L]
  exact A01.forcedRun_formula_fin B r (y 0-x 0) L

-- Bridges may be nonlinear; differentiation is in Y, never of the bridge.
theorem bridge_average {X X' Y Y' : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    (F : X → X') (U : Y → Y') (C : X → Y) (C' : X' → Y')
    (D : Set Y) (ho : IsOpen D) (hu : ContDiffOn ℝ 1 U D) (x : X) (y : Y)
    (hs : MapsTo (A01.segment (C x) (y-C x)) (Icc (0:ℝ) 1) D) :
    U y-C' (F x)=A01.averageDerivative U (C x) (y-C x) (y-C x)+
      (U (C x)-C' (F x)) := by
  rw [bridge_split F U C C',local_post_average U D ho hu (C x) y hs]

theorem ordered_interaction {Y : Type*} [AddCommGroup Y]
    (f0 fS fP fSP : Y) :
    fSP-fS-fP+f0=(fSP-fS)-(fP-f0) := by abel


/- Paper: Proposition 66 "Exact effect of switching off" (Section 1.5). -/
theorem gateSum_remove {J X Y : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup Y] [Module ℝ Y] (R b : X→Y) (C : J→X→Y)
    (S : Finset J) (x : X) :
    gateSum R b C (fun j=>if j∈S then 0 else 1) x-
      gateSum R b C (fun _=>1) x= -∑ j ∈ S,C j x := by
  rw [gateSum_delta]
  simp only [ite_sub,zero_sub,sub_self,ite_smul,neg_smul,one_smul,zero_smul]
  rw [← Finset.sum_filter]
  simp

theorem local_split_alt_average {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F U : X→Y) (D : Set X) (ho : IsOpen D) (hu : ContDiffOn ℝ 1 U D)
    (x y : X) (hs : MapsTo (A01.segment x (y-x)) (Icc (0:ℝ) 1) D) :
    U y-F x=A01.averageDerivative U x (y-x) (y-x)+localDifference F U x := by
  rw [local_split_alt F U x y,local_post_average U D ho hu x y hs]

theorem gate_post_remove {J X Y Z : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (R b : X→Y) (C : J→X→Y) (S : Finset J) (x : X)
    (G : Y→Z) (D : Set Y) (ho : IsOpen D) (hg : ContDiffOn ℝ 1 G D)
    (hs : MapsTo (A01.segment (gateSum R b C (fun _=>1) x)
      (gateSum R b C (fun j=>if j∈S then 0 else 1) x-
       gateSum R b C (fun _=>1) x)) (Icc (0:ℝ) 1) D) :
    G (gateSum R b C (fun j=>if j∈S then 0 else 1) x)-
      G (gateSum R b C (fun _=>1) x)=
      -(A01.averageDerivative G (gateSum R b C (fun _=>1) x)
      (gateSum R b C (fun j=>if j∈S then 0 else 1) x-
       gateSum R b C (fun _=>1) x) (∑ j ∈ S,C j x)) := by
  rw [local_post_average G D ho hg _ _ hs]
  let B := A01.averageDerivative G (gateSum R b C (fun _=>1) x)
      (gateSum R b C (fun j=>if j∈S then 0 else 1) x-
       gateSum R b C (fun _=>1) x)
  change B (gateSum R b C (fun j=>if j∈S then 0 else 1) x-
       gateSum R b C (fun _=>1) x)= -B (∑ j ∈ S,C j x)
  rw [gateSum_remove,map_neg]

theorem bridge_width_example (F : ℝ→ℝ) (x : ℝ) :
    (fun p : ℝ×ℝ=>(F p.1,p.2)) (x,0)=(F x,0) := rfl

theorem order_second_split {M Y : Type*} [AddCommGroup Y]
    (f : M→Y) (S P : M→M) (m : M) :
    f (S (P m))-f m=(f (P m)-f m)+(f (S (P m))-f (P m)) := by abel


-- Equality on the common declared domain; domain equality is separate.
/- Paper: Proposition 64 "Independent assignments and order" (Section 1.5). -/
theorem restricted_slot_comm {J : Type*} [DecidableEq J] {G : J→Type*}
    (a b : J) (v : G a) (w : G b) (D : Set (∀ j,G j)) (hab : a≠b) :
    Set.EqOn (assignSlot a v ∘ assignSlot b w)
      (assignSlot b w ∘ assignSlot a v) D := by
  intro x hx
  exact assignSlot_comm a b v w x hab

theorem neutral_run_bound {X : ℕ→Type*}
    [∀ l,NormedAddCommGroup (X l)] [∀ l,NormedSpace ℝ (X l)]
    (F U : ∀ l,X l→X (l+1)) (x y : ∀ l,X l)
    (B : ∀ l,X l→L[ℝ] X (l+1)) (a b : ℕ→ℝ) (u : ℝ)
    (hx : ∀ l,x (l+1)=F l (x l)) (hy : ∀ l,y (l+1)=U l (y l))
    (hB : ∀ l,F l (y l)-F l (x l)=B l (y l-x l))
    (ha : ∀ l,‖B l‖≤a l) (hb : ∀ l,‖localDifference (F l) (U l) (y l)‖≤b l)
    (hu : ‖y 0-x 0‖≤u) (L : ℕ) :
    ‖y L-x L‖≤(∏ k ∈ Finset.range L,a k)*u+
      ∑ j : Fin L,(∏ k ∈ Finset.range (L-(j.val+1)),a (j.val+1+k))*b j.val := by
  let r : ∀ l,X (l+1) := fun l=>localDifference (F l) (U l) (y l)
  have hrec : ∀ l,y (l+1)-x (l+1)=B l (y l-x l)+r l := by
    intro l
    rw [hx l,hy l,local_split (F l) (U l),hB l]
  rw [A01.forcedRun_eq_of_recursion B r (fun l=>y l-x l) hrec L]
  exact A01.scalar_majorant_expanded B r (y 0-x 0) a b u ha hb hu L

theorem average_on_intermediate_ends {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (F : X→Y) (G : Y→Z) (D : Set X) (E : Set Y)
    (ho : IsOpen D) (he : IsOpen E) (hf : ContDiffOn ℝ 1 F D) (hg : ContDiffOn ℝ 1 G E)
    (x y : X) (hF : MapsTo (A01.segment x (y-x)) (Icc (0:ℝ) 1) D)
    (hG : MapsTo (A01.segment (F x) (F y-F x)) (Icc (0:ℝ) 1) E) :
    G (F y)-G (F x)=A01.averageDerivative G (F x) (F y-F x)
      (A01.averageDerivative F x (y-x) (y-x)) := by
  have h := local_post_average G E he hg (F x) (F y) hG
  rw [h]
  congr 1
  exact local_post_average F D ho hf x y hF


theorem gate_contDiff {J X Y : Type*} [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R b : X→Y) (C : J→X→Y)
    (hR : ContDiff ℝ 1 R) (hb : ContDiff ℝ 1 b)
    (hC : ∀ j,ContDiff ℝ 1 (C j)) :
    ContDiff ℝ 1 (fun z : X×(J→ℝ)=>gateSum R b C z.2 z.1) := by
  classical
  unfold gateSum
  have hRb : ContDiff ℝ 1 (fun z : X×(J→ℝ) => R z.1+b z.1) :=
    (hR.comp contDiff_fst).add (hb.comp contDiff_fst)
  apply hRb.add
  apply ContDiff.sum
  intro j hj
  exact ((contDiff_apply ℝ ℝ j).comp contDiff_snd).smul
    ((hC j).comp contDiff_fst)

-- Extensional End carrier; arbitrary partial maps do not get totalized.
/- Paper: Proposition 62 "Composition of interventions" (Section 1.5). -/
theorem end_closed {M : Type*} (S : Set (M→M)) (hid : id∈S)
    (hc : ∀ f∈S,∀ g∈S,f∘g∈S) (w : List (M→M))
    (hw : ∀ f∈w,f∈S) : (fun x=>runWord w x)∈S := by
  induction w with
  | nil => simpa [runWord] using hid
  | cons f w ih =>
    have hh := ih (fun g hg=>hw g (List.mem_cons_of_mem _ hg))
    have he : (fun x=>runWord (f::w) x)=(fun x=>runWord w x)∘f := rfl
    rw [he]
    exact hc _ hh f (hw f (by simp))


-- Local common domain, not global smoothness.
/- Paper: Proposition 66 "Exact effect of switching off" (Section 1.5). -/
theorem gate_contDiffOn {J X Y : Type*} [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R b : X→Y) (C : J→X→Y) (D : Set X)
    (hR : ContDiffOn ℝ 1 R D) (hb : ContDiffOn ℝ 1 b D)
    (hC : ∀ j,ContDiffOn ℝ 1 (C j) D) :
    ContDiffOn ℝ 1 (fun z : X×(J→ℝ)=>gateSum R b C z.2 z.1)
      {z | z.1 ∈ D} := by
  classical
  let S : Set (X×(J→ℝ)) := {z | z.1∈D}
  have hm : MapsTo Prod.fst S D := fun _ hz=>hz
  have hfst : ContDiffOn ℝ 1 (Prod.fst : X×(J→ℝ)→X) S := contDiff_fst.contDiffOn
  have hRb := (hR.comp hfst hm).add (hb.comp hfst hm)
  unfold gateSum
  apply hRb.add
  apply ContDiffOn.sum
  intro j hj
  exact (((contDiff_apply ℝ ℝ j).comp contDiff_snd).contDiffOn).smul
    ((hC j).comp hfst hm)

theorem retained_interface {X Y Z : Type*}
    (F : X→Y) (G : X×Y→Z) (x : X) :
    (G ∘ fun u => (u,F u)) x=G (x,F x) := rfl

theorem neutral_run_as_forced {X : ℕ→Type*}
    [∀ l,NormedAddCommGroup (X l)] [∀ l,NormedSpace ℝ (X l)]
    (F U : ∀ l,X l→X (l+1)) (x y : ∀ l,X l)
    (B : ∀ l,X l→L[ℝ] X (l+1))
    (hx : ∀ l,x (l+1)=F l (x l)) (hy : ∀ l,y (l+1)=U l (y l))
    (hB : ∀ l,F l (y l)-F l (x l)=B l (y l-x l)) (L : ℕ) :
    y L-x L=A01.forcedRun B (fun l=>localDifference (F l) (U l) (y l))
      (y 0-x 0) L := by
  have hrec : ∀ l,y (l+1)-x (l+1)=B l (y l-x l)+localDifference (F l) (U l) (y l) := by
    intro l
    rw [hx l,hy l,local_split (F l) (U l),hB l]
  exact A01.forcedRun_eq_of_recursion B (fun l=>localDifference (F l) (U l) (y l))
    (fun l=>y l-x l) hrec L

theorem bridge_zero_run {X Y : ℕ→Type*} [∀ l,AddCommGroup (Y l)]
    (F : ∀ l,X l→X (l+1)) (U : ∀ l,Y l→Y (l+1))
    (C : ∀ l,X l→Y l) (x : X 0) (L : ℕ)
    (h : ∀ l<L,U l (C l (A01.simpleRun F l x))-
      C (l+1) (F l (A01.simpleRun F l x))=0) :
    C L (A01.simpleRun F L x)=A01.simpleRun U L (C 0 x) :=
  A01.commute_run_of_zero_defect F U C x L h

end
end LTIntRelease.LTabs.A06
