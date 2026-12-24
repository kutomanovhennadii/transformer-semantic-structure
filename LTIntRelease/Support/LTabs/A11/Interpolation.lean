/- Shared formal support for the paper results.
In the paper: Section 1.6; Appendix A.1.
Related paper statements: Theorem 96, Lemma 807, Lemma 808. -/
import LTIntRelease.Support.LTabs.A11.Code
import LTIntRelease.Support.LTabs.A11.FiniteSpline
import LTIntRelease.Support.LTabs.A11.Numeric

/- One explicitly compiled scalar spline, not an assumed table oracle.
   Only the final operation changes relative to the three-step prefix code. -/
namespace LTIntRelease.LTabs.A11
open scoped BigOperators
noncomputable section
open Classical
open LTIntRelease.Literature.ModernCausal
open FiniteReference AnchorSimulation ReferenceBlocks
namespace Interpolation

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A]
  [DecidableEq O] [Nonempty A]

def tagCount (A : Type) [Fintype A] (k : ℕ) : ℕ :=
  Fintype.card (Tag A k)

/- Paper: Lemma 808 "Scalar separation of a finite set" (Appendix A.1). -/
theorem tagCount_eq (A : Type) [Fintype A] (k : ℕ) :
    tagCount A k = k*Fintype.card A := by
  simp [tagCount,Tag]

def tagAt (A : Type) [Fintype A] (k : ℕ) :
    Fin (tagCount A k) ≃ Tag A k :=
  (Fintype.equivFin (Tag A k)).symm

/- Paper: Lemma 807 "Separation of a finite domain" (Appendix A.1);
   Lemma 808 "Scalar separation of a finite set" (Appendix A.1). -/
def codeVector (k : ℕ) (p : List A) : Work (tagCount A k) :=
  fun j => wordCode k p (tagAt A k j).1 (tagAt A k j).2

/- Paper: Lemma 807 "Separation of a finite domain" (Appendix A.1);
   Lemma 808 "Scalar separation of a finite set" (Appendix A.1). -/
theorem codeVector_inj (k : ℕ) (p q : List A)
    (hp : p.length ≤ k) (hq : q.length ≤ k)
    (h : codeVector k p=codeVector k q) : p=q := by
  apply code_injective k p q hp hq
  intro j a
  have hh := congrFun h ((tagAt A k).symm (j,a))
  simpa [codeVector] using hh

def readCode {k : ℕ} (u : Work (dim A O k)) : Work (tagCount A k) :=
  fun j => readReg u (avgReg (tagAt A k j))

def projectionWeights (k : ℕ) (t : ℝ) : Work (dim A O k) :=
  fun c => ∑ j : Fin (tagCount A k), t^j.val*pick (avgReg (tagAt A k j)) c

theorem projection_affine {k : ℕ} (t : ℝ) (u : Work (dim A O k)) :
    A11.affineValue (projectionWeights k t) 0 u =
      linearProjection t (readCode u) := by
  unfold A11.affineValue projectionWeights linearProjection readCode
  rw [zero_add]
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,pick_sum]

theorem readCode_u3 (k : ℕ) (p : List A) :
    readCode (O:=O) (u3 k (FiniteIdeal.streamOf p) p.length)=codeVector k p := by
  funext j
  exact u3_code (O:=O) k p (tagAt A k j).1 (tagAt A k j).2

def splineOut {k n : ℕ} (x : ℕ → ℝ) (v : ℕ → O → ℝ) :
    Reg A O k → Fin (n+1) → ℝ
  | .inr (.inr (.inr (.inr b))), h => A11.hingeCoeff x v b h
  | _,_ => 0

def splineFF {k n : ℕ} (t : ℝ) (x : Fin (n+1) → ℝ)
    (v : Fin (n+1) → O → ℝ) : FFSpec (dim A O k) :=
  ffFrom (H:=Fin (n+1)) (hingeWeight (projectionWeights k t))
    (hingeBias (extendKnots x)) (splineOut (extendKnots x) (extendValues v))

theorem splineFF_width {k n : ℕ} (t : ℝ) (x : Fin (n+1) → ℝ)
    (v : Fin (n+1) → O → ℝ) : (splineFF (A:=A) (k:=k) t x v).width=n+1 := by
  simp [splineFF,ffFrom]

theorem splineFF_read {k n : ℕ} (t : ℝ) (x : Fin (n+1) → ℝ)
    (v : Fin (n+1) → O → ℝ) (u : Work (dim A O k)) (b : O) :
    readReg (idealFF (splineFF t x v) u) (outReg b) =
      spline (extendKnots x) (fun j => extendValues v j b) n
        (linearProjection t (readCode u)) := by
  unfold splineFF
  rw [ffFrom_read,←projection_affine]
  exact hinge_sum_spline (projectionWeights k t) u (extendKnots x) (extendValues v) b

-- Both averages and the positional-token selectors are exactly the
-- existing three operations. Only the last FFSpec is replaced.
def interpolationProgram {k : ℕ} (F : FFSpec (dim A O k)) :
    A11.Program (dim A O k) :=
  Transport.fromProgram
    ⟨4,Fin.cases (.mean (routeMean qRoute))
      (Fin.cases (.ff (tagFF k)) (Fin.cases (.mean (routeMean avgRoute))
        (fun _ => .ff F)))⟩

theorem interpolation_depth {k : ℕ} (F : FFSpec (dim A O k)) :
    (interpolationProgram F).depth=4 := rfl

theorem spline_program_output {k n : ℕ} (t : ℝ) (x : Fin (n+1) → ℝ)
    (v : Fin (n+1) → O → ℝ) (p : List A) (b : O) :
    run (interpolationProgram (splineFF t x v))
      (fun j => embedding (O:=O) k (bosStream (FiniteIdeal.streamOf p) j))
      4 p.length (Reference.outIndex (A:=A) k b) =
        spline (extendKnots x) (fun j => extendValues v j b) n
          (linearProjection t (codeVector k p)) := by
  unfold interpolationProgram
  rw [Transport.from_run]
  let u := u3 (O:=O) k (FiniteIdeal.streamOf p)
  change readReg (u p.length) (outReg b) +
    readReg (idealFF (splineFF t x v) (u p.length)) (outReg b) = _
  have hz : readReg (u p.length) (outReg b)=0 := by
    dsimp [u]
    rw [u3_read]
    rfl
  rw [hz,zero_add,splineFF_read]
  rw [show readCode (u p.length)=codeVector k p from readCode_u3 (O:=O) k p]

-- Construct one program for an arbitrary indexed nonempty finite table.
-- Projection is on the kq code coordinates, not on all working registers.
theorem indexed_exact (k n : ℕ) (w : Fin (n+1) → List A)
    (hw : Function.Injective w) (hlen : ∀ i, (w i).length ≤ k)
    (v : List A → O → ℝ) :
    ∃ F : FFSpec (dim A O k), F.width=n+1 ∧ ∀ i b,
      run (interpolationProgram F)
        (fun j => embedding (O:=O) k (bosStream (FiniteIdeal.streamOf (w i)) j))
        4 (w i).length (Reference.outIndex (A:=A) k b)=v (w i) b := by
  have hinj : Function.Injective (fun i => codeVector k (w i)) := by
    intro i j h
    exact hw (codeVector_inj k (w i) (w j) (hlen i) (hlen j) h)
  obtain ⟨t,ht,hproj⟩ := bounded_projection (fun i => codeVector k (w i)) hinj
  let z : Fin (n+1) → ℝ := fun i => linearProjection (t:ℝ) (codeVector k (w i))
  obtain ⟨π,hπ⟩ := sort_nodes z hproj
  let x := z ∘ π
  let y : Fin (n+1) → O → ℝ := fun i => v (w (π i))
  refine ⟨splineFF (t:ℝ) x y,splineFF_width _ _ _,?_⟩
  intro i b
  rw [spline_program_output]
  have hx : x (π.symm i)=linearProjection (t:ℝ) (codeVector k (w i)) := by
    simp [x,z]
  rw [←hx,finite_spline_nodes x y hπ (π.symm i) b]
  simp [y]

-- The empty table is vacuous; use a disabled final FF branch of width one.
/- Paper: Theorem 96 "Finite interpolation" (Section 1.6). -/
theorem finite_exact (D : Finset (List A)) (k : ℕ)
    (hlen : ∀ p ∈ D,p.length≤k) (v : List A → O → ℝ) :
    ∃ F : FFSpec (dim A O k), F.width=max 1 D.card ∧ ∀ p ∈ D,∀ b,
      run (interpolationProgram F)
        (fun j => embedding (O:=O) k (bosStream (FiniteIdeal.streamOf p) j))
        4 p.length (Reference.outIndex (A:=A) k b)=v p b := by
  by_cases hD : D.Nonempty
  · let n := D.card-1
    have hc : n+1=D.card := by
      have := Finset.card_pos.mpr hD
      dsimp [n]; omega
    let e : Fin (n+1) ≃ ↥D := Fintype.equivOfCardEq (by
      simpa using hc)
    let w : Fin (n+1) → List A := fun i => (e i).val
    have hw : Function.Injective w := by
      intro i j h
      exact e.injective (Subtype.ext h)
    obtain ⟨F,hF,h⟩ := indexed_exact k n w hw (fun i => hlen _ (e i).property) v
    refine ⟨F,?_,?_⟩
    · rw [hF,hc,max_eq_right (Finset.card_pos.mpr hD)]
    · intro p hp b
      let i := e.symm ⟨p,hp⟩
      have he : w i=p := by simp [w,i]
      simpa only [he] using h i b
  · have hD' : D=∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst D
    refine ⟨zeroFF _,?_,?_⟩
    · simp [zeroFF]
    · simp

def tableInput (p : List A) : ℕ → Option A :=
  bosStream (FiniteIdeal.streamOf p)

def tableValid (D : Finset (List A)) (s : ℕ → Option A) (i : ℕ) : Prop :=
  ∃ p ∈ D,s=tableInput p ∧ i=p.length

def recoveredWord (s : ℕ → Option A) (i : ℕ) : List A :=
  content (fun j => (s (j+1)).getD (Classical.choice (inferInstance : Nonempty A))) i

theorem recover_word (p : List A) : recoveredWord (tableInput p) p.length=p := by
  unfold recoveredWord tableInput
  have h : (fun j => (bosStream (FiniteIdeal.streamOf p) (j+1)).getD
      (Classical.choice (inferInstance : Nonempty A))) = FiniteIdeal.streamOf p := by
    funext j; rfl
  rw [h,FiniteIdeal.content_streamOf]

/- Paper: Theorem 96 "Finite interpolation" (Section 1.6). -/
theorem finite_numeric (D : Finset (List A)) (k : ℕ)
    (hlen : ∀ p ∈ D,p.length≤k) (v : List A → O → ℝ)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, Stack P (Option A) O → Prop)
    (hc : NumericClassContract (Option A) O belongs) (η : ℝ) (hη : 0<η) :
    ∃ F : FFSpec (dim A O k), F.width=max 1 D.card ∧
      ∃ M : Stack (interpolationProgram F) (Option A) O, belongs M ∧
        ∀ p∈D,∀ b, |Reference.wordLogits M p b-v p b|≤η := by
  obtain ⟨F,hF,h⟩ := finite_exact D k hlen v
  let target := fun s i => v (recoveredWord s i)
  have he : ∀ s i,tableValid D s i → ∀ b,
      run (interpolationProgram F) (fun t => embedding (O:=O) k (s t))
        (interpolationProgram F).depth i (Reference.outIndex (A:=A) k b)=target s i b := by
    intro s i hv b
    obtain ⟨p,hp,rfl,rfl⟩ := hv
    simp only [target,recover_word]
    simpa [tableInput,interpolation_depth] using h p hp b
  obtain ⟨M,hmem,hm⟩ := abstract_numeric belongs hc (interpolationProgram F)
    (embedding (O:=O) k) (Reference.outIndex (A:=A) k) 1 zero_le_one
    (embedding_bound k) (tableValid D) target he η hη
  refine ⟨F,hF,M,hmem,?_⟩
  intro p hp b
  have hh := hm (tableInput p) p.length ⟨p,hp,rfl,rfl⟩ b
  simp only [target,recover_word] at hh
  simpa [Reference.wordLogits,tableInput] using hh

-- Weak positive-affine C4 is sufficient for strict labels. Numerical
-- closeness is NOT required for this conclusion.
/- Paper: Theorem 96 "Finite interpolation" (Section 1.6). -/
theorem finite_labels (D : Finset (List A)) (k : ℕ)
    (hlen : ∀ p ∈ D,p.length≤k) (f : List A → O)
    (belongs : ∀ {d : ℕ} {P : A11.Program d}, Stack P (Option A) O → Prop)
    (hc : ClassContract (Option A) O belongs) :
    ∃ F : FFSpec (dim A O k), F.width=max 1 D.card ∧
      ∃ M : Stack (interpolationProgram F) (Option A) O, belongs M ∧
        ∃ γ : ℝ, 0<γ ∧ ∀ p∈D,∀ b,b≠f p →
          γ≤Reference.wordLogits M p (f p)-Reference.wordLogits M p b := by
  let v : List A → O → ℝ := fun p b => if b=f p then 1 else 0
  obtain ⟨F,hF,h⟩ := finite_exact D k hlen v
  let target := fun s i => f (recoveredWord s i)
  have he : ∀ s i,tableValid D s i → ∀ b,b≠target s i →
      (1:ℝ)≤run (interpolationProgram F) (fun t => embedding (O:=O) k (s t))
        (interpolationProgram F).depth i (Reference.outIndex (A:=A) k (target s i)) -
      run (interpolationProgram F) (fun t => embedding (O:=O) k (s t))
        (interpolationProgram F).depth i (Reference.outIndex (A:=A) k b) := by
    intro s i hv b hb
    obtain ⟨p,hp,rfl,rfl⟩ := hv
    change b≠f (recoveredWord (tableInput p) p.length) at hb
    rw [recover_word] at hb
    change (1:ℝ)≤run (interpolationProgram F) _ 4 p.length
      (Reference.outIndex (A:=A) k (f (recoveredWord (tableInput p) p.length))) -
      run (interpolationProgram F) _ 4 p.length (Reference.outIndex (A:=A) k b)
    rw [recover_word]
    change (1:ℝ)≤run (interpolationProgram F)
      (fun t => embedding (O:=O) k (bosStream (FiniteIdeal.streamOf p) t))
      4 p.length (Reference.outIndex (A:=A) k (f p)) -
      run (interpolationProgram F)
      (fun t => embedding (O:=O) k (bosStream (FiniteIdeal.streamOf p) t))
      4 p.length (Reference.outIndex (A:=A) k b)
    rw [h p hp (f p),h p hp b]
    simp [v,hb]
  obtain ⟨M,hmem,γ,hγ,hm⟩ := abstract_margin belongs hc (interpolationProgram F)
    (embedding (O:=O) k) (Reference.outIndex (A:=A) k) 1 zero_le_one
    (embedding_bound k) (tableValid D) target he
  refine ⟨F,hF,M,hmem,γ,hγ,?_⟩
  intro p hp b hb
  have hb' : b≠target (tableInput p) p.length := by simpa [target,recover_word] using hb
  have hh := hm (tableInput p) p.length ⟨p,hp,rfl,rfl⟩ b hb'
  simp only [target,recover_word] at hh
  simpa [Reference.wordLogits,tableInput] using hh

end Interpolation
end
end LTIntRelease.LTabs.A11
