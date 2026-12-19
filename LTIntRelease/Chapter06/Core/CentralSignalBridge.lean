/- Formation and reuse of semantic structures.
Related numbered paper statements: 321, 330, 332, 333, 334, 335, 336, 338, 339, 340. -/
import LTIntRelease.Chapter06.Core.SAssembly

import LTIntRelease.Chapter06.Core.InactiveStep

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators

noncomputable section

section Zone

variable {Z S I J K : Type*} [Fintype Z] [Fintype S] [DecidableEq S]
  [Fintype I]

/- Paper statement 338 (partial). -/
def zoneTotal (P : Z→ℝ) : ℝ := ∑ z,P z

/- Paper statement 338 (partial). -/
def zoneWeight (P : Z→ℝ) (z : Z) : ℝ := P z/zoneTotal P

/- Paper statement 338 (partial). -/
def zoneSensitivity (P : Z→ℝ) (delta : Z→I→ℝ) (z : Z) (i : I) : ℝ :=
  delta z i/P z

theorem classSum_div_const (sigma : Z→S) (f : Z→ℝ) (s : S) (c : ℝ) :
    classSum sigma (fun z=>f z/c) s=classSum sigma f s/c := by
  unfold classSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases he : sigma z=s <;> simp [he]

theorem zoneWeight_total (P : Z→ℝ) (hP : zoneTotal P≠0) :
    ∑ z,zoneWeight P z=1 := by
  unfold zoneWeight
  rw [← Finset.sum_div]
  exact div_self hP

theorem zoneMass_eq (sigma : Z→S) (P : Z→ℝ) (s : S) :
    classMass sigma (zoneWeight P) s=classMass sigma P s/zoneTotal P :=
  classSum_div_const sigma P s (zoneTotal P)

theorem zoneMean_eq (sigma : Z→S) (P f : Z→ℝ) (s : S)
    (hP : zoneTotal P≠0) (hm : classMass sigma P s≠0) :
    classMean sigma (zoneWeight P) f s=classMean sigma P f s := by
  unfold classMean
  have hn : classSum sigma (fun z=>zoneWeight P z*f z) s =
      classSum sigma (fun z=>P z*f z) s/zoneTotal P := by
    rw [← classSum_div_const sigma (fun z=>P z*f z) s (zoneTotal P)]
    congr 1
    funext z
    unfold zoneWeight
    ring
  rw [hn,zoneMass_eq]
  field_simp [hP,hm]

-- The prefix mass occurs exactly once in the risk. Normalization is
-- only within the zone, not across all prefixes of the language.

/- Paper statement 339 (partial). -/
theorem normalized_zone_force (P : Z→ℝ) (delta : Z→I→ℝ) (a : Z→J→ℝ)
    (hP : ∀ z,P z≠0) (hT : zoneTotal P≠0) (i : I) (j : J) :
    (∑ z,delta z i*a z j)/zoneTotal P =
      ∑ z,zoneWeight P z*zoneSensitivity P delta z i*a z j := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  unfold zoneWeight zoneSensitivity
  field_simp [hP z,hT]
  <;> ring

-- The exact (5.3) for the UNNORMALIZED sensitivity already obtained
-- from the full prefix risk, not a separately reweighted loss.

/- Paper statement 339 (partial). -/
theorem actual_zone_covariance (sigma : Z→S) (P : Z→ℝ)
    (delta : Z→I→ℝ) (a : Z→J→ℝ)
    (hP : ∀ z,0<P z) (hT : 0<zoneTotal P)
    (hm : ∀ s,0<classMass sigma P s) :
    let w := zoneWeight P
    let d := zoneSensitivity P delta
    (fun i j=>(∑ z,delta z i*a z j)/zoneTotal P)=
      fun i j=>
        (∑ z,w z*d z i)*(∑ z,w z*a z j)+
        (∑ s,classMass sigma w s*
          (classMean sigma w (fun z=>d z i) s-∑ z,w z*d z i)*
          (classMean sigma w (fun z=>a z j) s-∑ z,w z*a z j))+
        (∑ z,w z*(d z i-classMean sigma w (fun x=>d x i) (sigma z))*
          (a z j-classMean sigma w (fun x=>a x j) (sigma z))) := by
  dsimp
  have hmass : ∀ s,classMass sigma (zoneWeight P) s≠0 := by
    intro s
    rw [zoneMass_eq]
    exact (div_pos (hm s) hT).ne'
  have h := total_matrix_force sigma (zoneWeight P) (zoneSensitivity P delta)
    a hmass (zoneWeight_total P hT.ne')
  rw [← h]
  funext i j
  exact normalized_zone_force P delta a (fun z=>(hP z).ne') hT.ne' i j

-- The settings gradient is the sum over output coordinates of exactly
-- the same decomposition for the effective feature A*Da.

/- Paper statement 339 (partial). -/
theorem actual_zone_setting_covariance (sigma : Z→S) (P : Z→ℝ)
    (delta : Z→I→ℝ) (effective : Z→I→K→ℝ)
    (hP : ∀ z,0<P z) (hT : 0<zoneTotal P)
    (hm : ∀ s,0<classMass sigma P s) (k : K) :
    let w := zoneWeight P
    let d := zoneSensitivity P delta
    (∑ z,∑ i,delta z i*effective z i k)/zoneTotal P=
      ∑ i,(
        (∑ z,w z*d z i)*(∑ z,w z*effective z i k)+
        (∑ s,classMass sigma w s*
          (classMean sigma w (fun z=>d z i) s-∑ z,w z*d z i)*
          (classMean sigma w (fun z=>effective z i k) s-∑ z,w z*effective z i k))+
        (∑ z,w z*(d z i-classMean sigma w (fun x=>d x i) (sigma z))*
          (effective z i k-classMean sigma w (fun x=>effective x i k) (sigma z)))) := by
  dsimp
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrFun (congrFun (actual_zone_covariance sigma P delta
    (fun z k=>effective z i k) hP hT hm) i) k

/- Paper statement 339 (partial). -/
theorem reader_within_force_zero (sigma : Z→S) (w : Z→ℝ)
    (d : Z→I→ℝ) (alpha : S→J→ℝ)
    (hm : ∀ s,classMass sigma w s≠0) (i : I) (j : J) :
    ∑ z,w z*(d z i-classMean sigma w (fun x=>d x i) (sigma z))*
      (alpha (sigma z) j-classMean sigma w (fun x=>alpha (sigma x) j) (sigma z))=0 := by
  apply Finset.sum_eq_zero
  intro z hz
  rw [reader_within_zero sigma w (fun s=>alpha s j) (sigma z) (hm _),sub_self,mul_zero]

end Zone

section PrefixOrder

variable {X A I O : Type*} [Fintype X] [Fintype I] [Fintype O]

-- Reached prefixes are distinct strings. Equivalent to List.IsPrefix,
-- with no rank or length assumption on an artificial graph.

def PrefixAnc (pref : X→List A) (x y : X) : Prop :=
  ∃ tail : List A,pref y=pref x++tail

theorem prefixAnc_refl (pref : X→List A) (x : X) : PrefixAnc pref x x :=
  ⟨[],by simp⟩

theorem prefixAnc_strict_length (pref : X→List A) (hinj : Function.Injective pref)
    (x y : X) (h : PrefixAnc pref x y) (hne : x≠y) :
    (pref x).length<(pref y).length := by
  obtain ⟨tail,ht⟩ := h
  cases tail with
  | nil =>
    exfalso
    apply hne
    apply hinj
    simpa using ht.symm
  | cons a tail =>
    rw [ht,List.length_append,List.length_cons]
    omega

-- B(c), at the maximal actual prefix with a nonzero terminal
-- covector. R3 is precisely non-annihilation by the diagonal block.

/- Paper statements 321 (partial), 333 (full). -/
theorem prefix_sensitivity_zero_iff (pref : X→List A) (hinj : Function.Injective pref)
    [DecidableRel (PrefixAnc pref)]
    (delta : X→I→ℝ) (Jmat : X→X→I→O→ℝ) (g : X→O→ℝ)
    (hd : ∀ k i,delta k i=∑ x∈univ.filter (PrefixAnc pref k),∑ o,Jmat k x i o*g x o)
    (hdiag : ∀ x,(∃ o,g x o≠0)→∃ i,∑ o,Jmat x x i o*g x o≠0) :
    (∀ k i,delta k i=0) ↔ ∀ x o,g x o=0 := by
  classical
  constructor
  · intro hz
    by_contra h
    push_neg at h
    let active : Finset X := univ.filter (fun x=>∃ o,g x o≠0)
    have ha : active.Nonempty := by
      obtain ⟨x,o,ho⟩ := h
      exact ⟨x,Finset.mem_filter.mpr ⟨mem_univ _,o,ho⟩⟩
    let len := fun x=> (pref x).length
    have him : (active.image len).Nonempty := ha.image len
    obtain ⟨k,hk,hmax⟩ := Finset.mem_image.mp (Finset.max'_mem (active.image len) him)
    have hkactive : ∃ o,g k o≠0 := (Finset.mem_filter.mp hk).2
    obtain ⟨i,hi⟩ := hdiag k hkactive
    have hzero : ∀ x,PrefixAnc pref k x→x≠k→∀ o,g x o=0 := by
      intro x hx hne o
      apply Classical.byContradiction
      intro hn
      have hxactive : x∈active := by
        apply Finset.mem_filter.mpr
        exact ⟨mem_univ _,o,hn⟩
      have hle := Finset.le_max' (active.image len) (len x)
        (Finset.mem_image.mpr ⟨x,hxactive,rfl⟩)
      rw [← hmax] at hle
      exact (not_lt_of_ge hle) (prefixAnc_strict_length pref hinj k x hx (Ne.symm hne))
    have he : (∑ x∈univ.filter (PrefixAnc pref k),∑ o,Jmat k x i o*g x o)=
        ∑ o,Jmat k k i o*g k o := by
      apply Finset.sum_eq_single k
      · intro x hx hne
        simp [hzero x (Finset.mem_filter.mp hx).2 hne]
      · intro hknot
        exact False.elim (hknot (Finset.mem_filter.mpr ⟨mem_univ _,prefixAnc_refl pref k⟩))
    apply hi
    rw [← he,← hd k i,hz k i]
  · intro hz k i
    rw [hd]
    simp [hz]

end PrefixOrder

section ActualPrefix

variable {X A I O : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/- Paper statements 321 (partial), 332 (partial), 334 (partial), 335 (partial), 336 (partial). -/
theorem actual_prefix_R3 (pref : X→List A) (hinj : Function.Injective pref)
    [DecidableRel (PrefixAnc pref)]
    (U : Set (X→I→ℝ)) (ho : IsOpen U) (p : X→ℝ)
    (loss : X→(O→ℝ)→ℝ) (suffix : X→(X→I→ℝ)→(O→ℝ))
    (hc : CausalOn (PrefixAnc pref) U suffix) (z : X→I→ℝ) (hz : z∈U)
    (ds : X→(X→I→ℝ)→L[ℝ] (O→ℝ)) (dl : X→(O→ℝ)→L[ℝ] ℝ)
    (hs : ∀ x,HasFDerivAt (suffix x) (ds x) z)
    (hl : ∀ x,HasFDerivAt (loss x) (dl x) (suffix x z))
    (hdiag : ∀ x,(∃ o,p x*dl x (coordBasis o)≠0)→
      ∃ i,∑ o,ds x (tableBasis (x,i)) o*(p x*dl x (coordBasis o))≠0) :
    (∀ k i,boundarySensitivity (fderiv ℝ (prefixRisk p loss suffix) z) k i=0) ↔
      ∀ x o,p x*dl x (coordBasis o)=0 := by
  apply prefix_sensitivity_zero_iff pref hinj
    (boundarySensitivity (fderiv ℝ (prefixRisk p loss suffix) z))
    (fun k x i o=>ds x (tableBasis (k,i)) o)
    (fun x o=>p x*dl x (coordBasis o)) _ hdiag
  intro k i
  rw [actual_prefix_sensitivity (PrefixAnc pref) U ho p loss suffix hc z hz ds dl hs hl]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro o h'o
  ring

end ActualPrefix

section MatrixVariation

variable {X I J : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

-- Exact Frobenius norm, not the default norm on a nested Pi table.

def frobeniusSq (M : I→J→ℝ) : ℝ := ∑ i,∑ j,(M i j)^2

def frobeniusNorm (M : I→J→ℝ) : ℝ := Real.sqrt (frobeniusSq M)

theorem frobeniusSq_nonneg (M : I→J→ℝ) : 0≤frobeniusSq M :=
  Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))

theorem frobeniusNorm_pos (M : I→J→ℝ) (h : ∃ i j,M i j≠0) :
    0<frobeniusNorm M := by
  obtain ⟨i,j,hij⟩ := h
  have h1 : (M i j)^2≤∑ j', (M i j')^2 :=
    Finset.single_le_sum (fun j' _=>sq_nonneg _) (mem_univ j)
  have h2 : (∑ j', (M i j')^2)≤frobeniusSq M :=
    Finset.single_le_sum (fun i' _=>Finset.sum_nonneg (fun j' _=>sq_nonneg _)) (mem_univ i)
  exact Real.sqrt_pos.2 ((sq_pos_of_ne_zero hij).trans_le (h1.trans h2))

/- Paper statement 330 (full). -/
theorem actual_inactive_matrix_variation (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ)
    (a : X→J→ℝ) (L : (X→I→ℝ)→L[ℝ] ℝ)
    (hR : HasFDerivAt R L b) (hm : ∃ i j,matrixSignal L a i j≠0) :
    let M := matrixSignal L a
    let n := frobeniusNorm M
    HasDerivAt (fun t:ℝ=>R (slotTable b (t • (fun i j=> -M i j/n)) a)) (-n) 0 := by
  dsimp
  let M := matrixSignal L a
  let n := frobeniusNorm M
  let dA : I→J→ℝ := fun i j=> -M i j/n
  have hn : 0<n := frobeniusNorm_pos M hm
  have hnorm : n^2=frobeniusSq M := Real.sq_sqrt (frobeniusSq_nonneg M)
  have hR' : HasFDerivAt R L (slotTable b (0:I→J→ℝ) a) := by
    rw [show slotTable b (0:I→J→ℝ) a = b from slot_zero_table b a]
    exact hR
  have H := slot_matrix_direction R b 0 dA a L hR'
  have he : (∑ i,∑ j,M i j*dA i j)= -n := by
    calc
      _ = ∑ i,∑ j,(-1/n)*(M i j)^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [dA]
        ring
      _ = (-1/n)*frobeniusSq M := by simp [frobeniusSq,Finset.mul_sum]
      _ = -n := by rw [← hnorm]; field_simp [hn.ne']; ring
  rw [show (∑ i,∑ j,matrixSignal L a i j*dA i j)= -n from he] at H
  simpa [M,n,dA] using H

end MatrixVariation

section HeadBalance

variable {X A I : Type*} [Fintype X] [Fintype A] [Nonempty A] [Fintype I]
  [DecidableEq A] [DecidableEq I]

def actualHeadRisk (pfx : X→ℝ) (p : X→A→ℝ) (h : X→I→ℝ)
    (W : A→I→ℝ) (b : A→ℝ) : ℝ :=
  ∑ x,pfx x*LTIntRelease.LTInt.P04.crossEntropy (p x)
    (softmaxLaw (headLogits W b (h x)))

theorem actual_head_risk_direction (pfx : X→ℝ) (p : X→A→ℝ)
    (hp : ∀ x,∑ a,p x a=1) (h : X→I→ℝ)
    (W dW : A→I→ℝ) (b db : A→ℝ) :
    HasDerivAt (fun t:ℝ=>actualHeadRisk pfx p h (W+t • dW) (b+t • db))
      (∑ x,pfx x*∑ a,(softmaxLaw (headLogits W b (h x)) a-p x a)*
        (db a+∑ i,dW a i*h x i)) 0 := by
  unfold actualHeadRisk
  apply HasDerivAt.sum
  intro x hx
  have hw : ∀ a i,HasDerivAt (fun t:ℝ=>(W+t • dW) a i) (dW a i) 0 := by
    intro a i
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (dW a i)).const_add (W a i)
  have hb : ∀ a,HasDerivAt (fun t:ℝ=>(b+t • db) a) (db a) 0 := by
    intro a
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (db a)).const_add (b a)
  simpa using (affine_head_parameter_score (p x) (hp x)
    (fun t:ℝ=>W+t • dW) (fun t:ℝ=>b+t • db) (h x) dW db 0 hw hb).const_mul (pfx x)

-- Both W and b are independent actual trainable slots. Local
-- minimality is of the whole prefix risk, never of a selected class.

/- Paper statement 340 (partial). -/
theorem actual_head_stationary (pfx : X→ℝ) (p : X→A→ℝ)
    (hp : ∀ x,∑ a,p x a=1) (h : X→I→ℝ) (W : A→I→ℝ) (b : A→ℝ)
    (hmin : IsLocalMin (fun wb : (A→I→ℝ)×(A→ℝ)=>
      actualHeadRisk pfx p h wb.1 wb.2) (W,b)) :
    let q := fun x=>softmaxLaw (headLogits W b (h x))
    (∀ a,∑ x,pfx x*(q x a-p x a)=0) ∧
      (∀ a i,∑ x,pfx x*(q x a-p x a)*h x i=0) := by
  dsimp
  have hdir : ∀ (dW : A → I → ℝ) (db : A → ℝ),(∑ x,pfx x*∑ a,(softmaxLaw (headLogits W b (h x)) a-p x a)*
      (db a+∑ i,dW a i*h x i))=0 := by
    intro dW db
    let path : ℝ→(A→I→ℝ)×(A→ℝ) := fun t=>(W+t • dW,b+t • db)
    have hp' : Continuous path :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))
    have hmin' : IsLocalMin (fun wb : (A→I→ℝ)×(A→ℝ)=>
        actualHeadRisk pfx p h wb.1 wb.2) (path 0) := by simpa [path] using hmin
    exact (hmin'.comp_continuous hp'.continuousAt).hasDerivAt_eq_zero
      (actual_head_risk_direction pfx p hp h W dW b db)
  constructor
  · intro a
    simpa [coordBasis,mul_ite] using hdir (0:A→I→ℝ) (coordBasis a)
  · intro a i
    simpa [tableBasis,Prod.mk.injEq,mul_ite,ite_mul,mul_assoc,ite_and] using
      hdir (tableBasis (a,i)) (0:A→ℝ)

/- Paper statement 340 (partial). -/
theorem actual_head_class_mean_match {S : Type*} [Fintype S] [DecidableEq S]
    (pfx : X→ℝ) (p : X→A→ℝ) (hp : ∀ x,∑ a,p x a=1)
    (h : X→I→ℝ) (W : A→I→ℝ) (b : A→ℝ)
    (hmin : IsLocalMin (fun wb : (A→I→ℝ)×(A→ℝ)=>
      actualHeadRisk pfx p h wb.1 wb.2) (W,b))
    (tag : X→Option S) (s : S) (c : I→ℝ) (c0 : ℝ)
    (hrep : ∀ x,(if tag x=some s then (1:ℝ) else 0)=c0+∑ i,c i*h x i) :
    ∀ a,classMean tag pfx (fun x=>softmaxLaw (headLogits W b (h x)) a) (some s)=
      classMean tag pfx (fun x=>p x a) (some s) := by
  obtain ⟨hb,hW⟩ := actual_head_stationary pfx p hp h W b hmin
  exact zone_class_mean_match pfx p (fun x=>softmaxLaw (headLogits W b (h x)))
    tag s h c c0 hrep hb hW

end HeadBalance

end

end LTIntRelease.LTInt.P05

