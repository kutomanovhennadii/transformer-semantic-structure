/- Formation and reuse of semantic structures.
In the paper: Section 6.9; Appendix G.1.
Related paper statements: Theorem 668, Lemma 815, Lemma 816, Proposition 817. -/
import LTIntRelease.Chapter06.Core.LegacySemanticSmoothInterpolation

import LTIntRelease.Support.LTabs.A11.FiniteSpline

import LTIntRelease.Support.Literature.ModernLocalMaps

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open LTIntRelease.Literature.ModernCausal

open LocalMaps AnchorSimulation

open scoped BigOperators

noncomputable section

-- The entire new vector has one normalization denominator.

def semanticVectorSquare {J : Type*} [Fintype J] (v : J→ℝ) : ℝ :=
  ∑ j,v j^2

def semanticVectorWriteScale {J : Type*} [Fintype J]
    (d a : ℝ) (v : J→ℝ) : ℝ :=
  Real.sqrt (a/(1-semanticVectorSquare v/d))

def semanticVectorWrite {J : Type*} [Fintype J]
    (d a : ℝ) (v : J→ℝ) : J→ℝ :=
  fun j=>v j*semanticVectorWriteScale d a v

theorem semantic_vector_square_scale {J : Type*} [Fintype J]
    (v : J→ℝ) (s : ℝ) :
    semanticVectorSquare (fun j=>v j*s)=semanticVectorSquare v*s^2 := by
  unfold semanticVectorSquare
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem semantic_vector_write_exact {J : Type*} [Fintype J]
    (d a : ℝ) (v : J→ℝ) (hd : 0<d) (ha : 0<a)
    (hv : semanticVectorSquare v<d) :
    ∀ j,semanticVectorWrite d a v j/
      Real.sqrt (a+semanticVectorSquare (semanticVectorWrite d a v)/d)=v j := by
  let b := 1-semanticVectorSquare v/d
  let c := semanticVectorWriteScale d a v
  have hb : 0<b := sub_pos.mpr ((div_lt_iff₀ hd).mpr (by simpa using hv))
  have hc : 0<c := Real.sqrt_pos.2 (div_pos ha hb)
  have hc2 : c^2=a/b := Real.sq_sqrt (div_pos ha hb).le
  have hcb : c^2*b=a := (eq_div_iff hb.ne').mp hc2
  have hden : a+semanticVectorSquare v*c^2/d=c^2 := by
    dsimp only [b] at hcb
    linarith only [hcb,show c^2*(1-semanticVectorSquare v/d)=
      c^2-semanticVectorSquare v*c^2/d by ring]
  intro j
  unfold semanticVectorWrite
  rw [semantic_vector_square_scale]
  change v j*c/Real.sqrt (a+semanticVectorSquare v*c^2/d)=v j
  rw [hden,Real.sqrt_sq_eq_abs,abs_of_pos hc]
  field_simp [hc.ne']

-- Concrete simultaneous fresh write in a single positive-epsilon RMS.
-- I: unchanged old coordinates, J: all freshly written coordinates.

def semanticFreshRaw {I J : Type*} [Fintype I] [Fintype J]
    (eps : ℝ) (u : I→ℝ) (v : J→ℝ) : I⊕J→ℝ :=
  let d := (Fintype.card (I⊕J):ℝ)
  let a := semanticVectorSquare u/d+eps
  Sum.elim u (semanticVectorWrite d a v)

/- Paper: Lemma 816 "Rank on natural prefixes" (Appendix G.1). -/
theorem semantic_fresh_rms_new_exact {I J : Type*} [Fintype I] [Fintype J]
    (eps : ℝ) (he : 0<eps) (u : I→ℝ) (v : J→ℝ)
    (hd : 0<(Fintype.card (I⊕J):ℝ))
    (hv : semanticVectorSquare v<(Fintype.card (I⊕J):ℝ)) (j : J) :
    evalMap (rms (fun _ : I⊕J=>1) eps he) (semanticFreshRaw eps u v) (.inr j)=v j := by
  let d := (Fintype.card (I⊕J):ℝ)
  let a := semanticVectorSquare u/d+eps
  let w := semanticVectorWrite d a v
  have ha : 0<a := by
    dsimp only [a]
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (Finset.sum_nonneg (fun i _=>sq_nonneg (u i))) hd.le) he
  rw [rms_eval,one_mul]
  change w j/Real.sqrt ((∑ i:I⊕J,(Sum.elim u w i)^2)/d+eps)=v j
  rw [Fintype.sum_sum_type]
  change w j/Real.sqrt ((semanticVectorSquare u+semanticVectorSquare w)/d+eps)=v j
  rw [show (semanticVectorSquare u+semanticVectorSquare w)/d+eps=
    a+semanticVectorSquare w/d by dsimp [a]; ring]
  exact semantic_vector_write_exact d a v hd ha hv j

-- Gate, up and down matrices below are actual affine LocalMaps,
-- with every bias zero. They implement one standard SwiGLU branch.

def semanticRawDen {d : ℕ} (eps : ℝ) (x : Fin d→ℝ) : ℝ :=
  Real.sqrt ((∑ j,x j^2)/(d:ℝ)+eps)

theorem semantic_raw_den_positive {d : ℕ} (eps : ℝ) (he : 0<eps)
    (x : Fin d→ℝ) : 0<semanticRawDen eps x := by
  unfold semanticRawDen
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg (fun j _=>sq_nonneg (x j))) (by positivity)) he)

def semanticPhysicalGate {d N : ℕ} (anchor : Fin d)
    (w : Fin d→ℝ) (a : Fin N→ℝ) (k : ℝ) :
    LocalMap (Fin d) (Fin N) :=
  affine (fun j c=>k*(w c-(if c=anchor then a j else 0))) (fun _=>0)

def semanticPhysicalUp {d N : ℕ} (anchor : Fin d) :
    LocalMap (Fin d) (Fin N) :=
  affine (fun _ c=>if c=anchor then 1 else 0) (fun _=>0)

def semanticPhysicalDown {d N : ℕ} (W : Fin d→Fin N→ℝ) (k : ℝ) :
    LocalMap (Fin N) (Fin d) :=
  affine (fun c j=>W c j/k) (fun _=>0)

def semanticPhysicalFF {d N : ℕ} (anchor : Fin d)
    (w : Fin d→ℝ) (a : Fin N→ℝ) (k : ℝ) (W : Fin d→Fin N→ℝ) :
    LocalMap (Fin d) (Fin d) :=
  swiglu (semanticPhysicalGate anchor w a k)
    (semanticPhysicalUp anchor) (semanticPhysicalDown W k)

theorem semantic_affine_after_rms {d : ℕ} {O : Type*}
    (W : O→Fin d→ℝ) (eps : ℝ) (he : 0<eps) (x : Fin d→ℝ) (o : O) :
    evalMap (affine W (fun _=>0)) (evalMap (rms (fun _=>1) eps he) x) o=
      (∑ j,W o j*x j)/semanticRawDen eps x := by
  rw [affine_eval,zero_add]
  simp_rw [rms_eval,one_mul,Fintype.card_fin]
  unfold semanticRawDen
  simp only [← mul_div_assoc, ← Finset.sum_div]

theorem semantic_gate_after_rms {d N : ℕ} (anchor : Fin d)
    (w : Fin d→ℝ) (a : Fin N→ℝ) (k eps : ℝ) (he : 0<eps)
    (x : Fin d→ℝ) (hx : x anchor=1) (j : Fin N) :
    evalMap (semanticPhysicalGate anchor w a k)
      (evalMap (rms (fun _=>1) eps he) x) j=
      k*((1/semanticRawDen eps x)*((∑ c,w c*x c)-a j)) := by
  rw [semanticPhysicalGate,semantic_affine_after_rms]
  have H : (∑ c:Fin d,k*(w c-(if c=anchor then a j else 0))*x c)=
      k*((∑ c,w c*x c)-a j) := by
    calc
      _=∑ c:Fin d,k*(w c*x c-(if c=anchor then a j else 0)*x c) := by
        apply Finset.sum_congr rfl
        intro c _
        ring
      _=_ := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib]
        simp [ite_mul,Finset.sum_ite_eq',hx]
  rw [H]
  ring

theorem semantic_up_after_rms {d N : ℕ} (anchor : Fin d)
    (eps : ℝ) (he : 0<eps) (x : Fin d→ℝ) (hx : x anchor=1) (j : Fin N) :
    evalMap (semanticPhysicalUp anchor)
      (evalMap (rms (fun _=>1) eps he) x) j=1/semanticRawDen eps x := by
  rw [semanticPhysicalUp,semantic_affine_after_rms]
  simp [ite_mul,Finset.sum_ite_eq',hx]

/- Paper: Theorem 668 "Two signs for one law" (Section 6.9). -/
theorem semantic_physical_ff_matrix {d N : ℕ} (anchor : Fin d)
    (x : Fin N→Fin d→ℝ) (w : Fin d→ℝ) (a : Fin N→ℝ) (k eps : ℝ)
    (he : 0<eps) (hk : 0<k) (hx : ∀ i,x i anchor=1)
    (W : Fin d→Fin N→ℝ) (i : Fin N) (c : Fin d) :
    evalMap (semanticPhysicalFF anchor w a k W)
      (evalMap (rms (fun _=>1) eps he) (x i)) c=
      ∑ j,semanticSmoothMatrix (fun i=>∑ c,w c*x i c) a
        (fun i=>1/semanticRawDen eps (x i)) k i j*W c j := by
  unfold semanticPhysicalFF
  rw [swiglu_eval,semanticPhysicalDown,affine_eval,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hG := semantic_gate_after_rms anchor w a k eps he (x i) (hx i) j
  have hU := semantic_up_after_rms (N:=N) anchor eps he (x i) (hx i) j
  change _ * ((evalMap (semanticPhysicalGate anchor w a k)
    (evalMap (rms (fun _=>1) eps he) (x i)) j/
      (1+Real.exp (-evalMap (semanticPhysicalGate anchor w a k)
        (evalMap (rms (fun _=>1) eps he) (x i)) j)))*
      evalMap (semanticPhysicalUp anchor) (evalMap (rms (fun _=>1) eps he) (x i)) j)=_
  rw [hG,hU]
  unfold semanticSmoothMatrix scaledSiLU siluValue
  ring

-- Every protected output row is identically zero as a physical
-- branch, including away from the interpolation table.

theorem semantic_physical_ff_protected {d N : ℕ} (anchor : Fin d)
    (w : Fin d→ℝ) (a : Fin N→ℝ) (k : ℝ) (W : Fin d→Fin N→ℝ)
    (c : Fin d) (h : ∀ j,W c j=0) (x : Fin d→ℝ) :
    evalMap (semanticPhysicalFF anchor w a k W) x c=0 := by
  unfold semanticPhysicalFF
  rw [swiglu_eval,semanticPhysicalDown,affine_eval]
  simp [h]

-- Choose actual thresholds strictly between consecutive sorted nodes.

def semanticThreshold {N : ℕ} (t : Fin N→ℝ) (j : Fin N) : ℝ :=
  if h:0<j.val then (t ⟨j.val-1,by omega⟩+t j)/2 else t j-1

theorem semantic_threshold_diagonal {N : ℕ} (t : Fin N→ℝ)
    (ht : StrictMono t) (j : Fin N) : semanticThreshold t j<t j := by
  unfold semanticThreshold
  split
  · have H := ht (show (⟨j.val-1,by omega⟩:Fin N)<j by
      change j.val-1<j.val; omega)
    linarith
  · linarith

theorem semantic_threshold_triangle {N : ℕ} (t : Fin N→ℝ)
    (ht : StrictMono t) (i j : Fin N) (hij : i<j) :
    t i≤semanticThreshold t j := by
  unfold semanticThreshold
  have h : 0<j.val := by exact Nat.zero_lt_of_lt hij
  rw [dif_pos h]
  have H := ht.monotone (show i≤(⟨j.val-1,by omega⟩:Fin N) by
    change i.val≤j.val-1
    exact Nat.le_pred_of_lt hij)
  have H' := ht (show (⟨j.val-1,by omega⟩:Fin N)<j by
    change j.val-1<j.val; omega)
  linarith

-- Exact finite interpolation in one actual normalized gated branch.
-- Rows are ordinary raw prefix states, not input row identifiers.
-- The same gate/up/down weights serve every state. A protected
-- residual coordinate has zero update on EVERY possible input.

/- Paper: Lemma 815 "Writing on a finite set" (Appendix G.1);
   Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_physical_finite_interpolation {d N : ℕ}
    (anchor : Fin d) (x : Fin N→Fin d→ℝ) (hx : Function.Injective x)
    (ha : ∀ i,x i anchor=1) (eps : ℝ) (he : 0<eps)
    (keep : Finset (Fin d)) (Y : Fin N→Fin d→ℝ)
    (hY : ∀ i c,c∈keep→Y i c=0) :
    ∃ (k : ℝ) (w : Fin d→ℝ) (a : Fin N→ℝ) (W : Fin d→Fin N→ℝ),
      0<k ∧
      (∀ i c,evalMap (semanticPhysicalFF anchor w a k W)
        (evalMap (rms (fun _=>1) eps he) (x i)) c=Y i c) ∧
      (∀ c∈keep,∀ u,evalMap (semanticPhysicalFF anchor w a k W) u c=0) := by
  classical
  obtain ⟨b,hb,hsep⟩ := LTIntRelease.LTabs.A11.bounded_projection x hx
  let w : Fin d→ℝ := fun c=>(b:ℝ)^c.val
  let z : Fin N→ℝ := fun i=>∑ c,w c*x i c
  have hz : Function.Injective z := hsep
  obtain ⟨pi,hpi⟩ := LTIntRelease.LTabs.A11.sort_nodes z hz
  let t := z∘pi
  let a := semanticThreshold t
  let r := fun i=>1/semanticRawDen eps (x (pi i))
  have hr : ∀ i,0<r i := fun i=>div_pos zero_lt_one
    (semantic_raw_den_positive eps he (x (pi i)))
  obtain ⟨k,hk,hdet⟩ := semantic_smooth_matrix_exists t a r hr
    (semantic_threshold_diagonal t hpi) (semantic_threshold_triangle t hpi)
  obtain ⟨W0,hW0⟩ := semantic_smooth_matrix_fit t a r k hdet (fun i=>Y (pi i))
  let W := fun c j=>if c∈keep then 0 else W0 c j
  have hW : ∀ i c,∑ j,semanticSmoothMatrix t a r k i j*W c j=Y (pi i) c := by
    intro i c
    by_cases h:c∈keep
    · simp [W,h,hY (pi i) c h]
    · simpa [W,h] using hW0 i c
  refine ⟨k,w,a,W,hk,?_,?_⟩
  · intro i c
    have H := semantic_physical_ff_matrix anchor (fun i=>x (pi i)) w a k eps he hk
      (fun i=>ha (pi i)) W (pi.symm i) c
    change evalMap (semanticPhysicalFF anchor w a k W)
      (evalMap (rms (fun _=>1) eps he) (x (pi (pi.symm i)))) c=
      ∑ j,semanticSmoothMatrix t a r k (pi.symm i) j*W c j at H
    rw [hW,Equiv.apply_symm_apply] at H
    exact H
  · intro c hc u
    exact semantic_physical_ff_protected anchor w a k W c (fun j=>by simp [W,hc]) u

end

end LTIntRelease.LTInt.P05

