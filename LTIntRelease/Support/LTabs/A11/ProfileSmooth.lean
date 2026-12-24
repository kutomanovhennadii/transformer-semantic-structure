/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Theorem 97. -/
import LTIntRelease.Support.LTabs.A11.ParameterProfile
import LTIntRelease.Support.LTabs.A04.ImplementationBridges

namespace LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section
open scoped BigOperators
open LTIntRelease.Literature.ModernCausal
open DenseHeads DenseDecoder LocalMaps HeadKernel

section Calculus
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- Coordinatewise proofs concern the exact formulas, not the auxiliary
-- max/floor expressions used to certify boundedness of LocalMaps.
theorem affine_C1 {I J : Type*} [Fintype I]
    (W : X → J → I → ℝ) (x : X → I → ℝ)
    (hW : ∀ j i,ContDiff ℝ 1 (fun z=>W z j i))
    (hx : ∀ i,ContDiff ℝ 1 (fun z=>x z i)) (j : J) :
    ContDiff ℝ 1 (fun z=>evalMap (affine (W z) (fun _=>0)) (x z) j) := by
  simp only [affine_eval,zero_add]
  apply ContDiff.sum
  intro i hi
  exact (hW j i).mul (hx i)

theorem rms_C1 {I : Type*} [Fintype I]
    (ε : ℝ) (he : 0 < ε) (g x : X → I → ℝ)
    (hg : ∀ i,ContDiff ℝ 1 (fun z=>g z i))
    (hx : ∀ i,ContDiff ℝ 1 (fun z=>x z i)) (i : I) :
    ContDiff ℝ 1 (fun z=>evalMap (rms (g z) ε he) (x z) i) := by
  simp only [rms_eval]
  have hsum : ContDiff ℝ 1 (fun z=>∑ j : I,(x z j)^2) := by
    apply ContDiff.sum
    intro j hj
    exact (hx j).pow 2
  have hq : ContDiff ℝ 1 (fun z=>(∑ j : I,(x z j)^2)/(Fintype.card I:ℝ)+ε) :=
    (hsum.div_const _).add contDiff_const
  have hp : ∀ z,0 < (∑ j : I,(x z j)^2)/(Fintype.card I:ℝ)+ε := by
    intro z
    exact add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg
      (fun j _=>sq_nonneg _)) (by positivity)) he
  have hd := hq.sqrt (fun z=>ne_of_gt (hp z))
  exact ((hg i).mul (hx i)).div hd (fun z=>ne_of_gt (Real.sqrt_pos.2 (hp z)))

theorem silu_C1 (f : X → ℝ) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun z=>f z/(1+Real.exp (-f z))) := by
  exact hf.div (contDiff_const.add hf.neg.exp)
    (fun z=>ne_of_gt (by positivity))

theorem positional_C1 {d : ℕ} (P : PositionOp d) (i : ℕ)
    (x : X → V d) (hx : ∀ b,ContDiff ℝ 1 (fun z=>x z b)) (a : Fin d) :
    ContDiff ℝ 1 (fun z=>posEval P i (x z) a) := by
  unfold posEval
  apply ContDiff.sum
  intro b hb
  exact contDiff_const.mul (hx b)

theorem headCoord_C1 (S : Finset ℕ) (hS : S.Nonempty)
    (s v : X → ℕ → ℝ)
    (hs : ∀ j∈S,ContDiff ℝ 1 (fun z=>s z j))
    (hv : ∀ j∈S,ContDiff ℝ 1 (fun z=>v z j)) :
    ContDiff ℝ 1 (fun z=>headCoord S (s z) (v z)) := by
  unfold headCoord LTIntRelease.Literature.CausalPrediction.Resources.scalarMean
    LTIntRelease.Propagation.mean
  apply ContDiff.div
  · apply ContDiff.sum
    intro j hj
    exact (hs j hj).exp.mul (hv j hj)
  · apply ContDiff.sum
    intro j hj
    exact (hs j hj).exp
  · intro z
    obtain ⟨j,hj⟩ := hS
    exact ne_of_gt ((Real.exp_pos (s z j)).trans_le
      (Finset.single_le_sum (fun k _=>(Real.exp_pos (s z k)).le) hj))

-- V/O are not tied to the zero-score construction. The proof covers
-- arbitrary matrices in the whole profile.
theorem score_C1 {d w : ℕ} (p : X → BlockSlot d w → ℝ)
    (x y : X → V (d+1)) (hp : ∀ j,ContDiff ℝ 1 (fun z=>p z j))
    (hx : ∀ j,ContDiff ℝ 1 (fun z=>x z j))
    (hy : ∀ j,ContDiff ℝ 1 (fun z=>y z j)) (i j : ℕ) :
    ContDiff ℝ 1 (fun z=>score (headOf (p z)) i j (x z) (y z)) := by
  have hq : ∀ a : Fin 2,ContDiff ℝ 1 (fun z=>qvec (headOf (p z)) i (x z) a) := by
    intro a
    change ContDiff ℝ 1 (fun z=>posEval (rope 2 (fun _=>true) (fun _=>1)) i
      (evalMap (affine (queryKey (p z) false) (fun _=>0)) (x z)) a)
    apply positional_C1
    intro b
    apply affine_C1 _ _ _ hx
    intro b c
    exact hp _
  have hk : ∀ a : Fin 2,ContDiff ℝ 1 (fun z=>kvec (headOf (p z)) j (y z) a) := by
    intro a
    change ContDiff ℝ 1 (fun z=>posEval (rope 2 (fun _=>true) (fun _=>1)) j
      (evalMap (affine (queryKey (p z) true) (fun _=>0)) (y z)) a)
    apply positional_C1
    intro b
    apply affine_C1 _ _ _ hy
    intro b c
    exact hp _
  change ContDiff ℝ 1 (fun z=> (1/Real.sqrt 2)*
    (∑ a : Fin 2,qvec (headOf (p z)) i (x z) a*
      kvec (headOf (p z)) j (y z) a)+0)
  apply ContDiff.add _ contDiff_const
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro a ha
  exact (hq a).mul (hk a)

theorem head_C1 {d w : ℕ} (p : X → BlockSlot d w → ℝ)
    (x : X → State (d+1)) (hp : ∀ j,ContDiff ℝ 1 (fun z=>p z j))
    (hx : ∀ i j,ContDiff ℝ 1 (fun z=>x z i j)) (i : ℕ) (c : Fin (d+1)) :
    ContDiff ℝ 1 (fun z=>headEval (headOf (p z)) (x z) i c) := by
  change ContDiff ℝ 1 (fun z=>evalMap (affine (outMatrix (p z)) (fun _=>0))
    (rawHead (headOf (p z)) (x z) i) c)
  apply affine_C1
  · intro a b
    exact hp _
  · intro b
    change ContDiff ℝ 1 (fun z=>headCoord (Hardy.mask i)
      (fun j=>score (headOf (p z)) i j (x z i) (x z j))
      (fun j=>evalMap (affine (valueMatrix (p z)) (fun _=>0)) (x z j) b))
    apply headCoord_C1
    · exact ⟨i, by simp [Hardy.mask]⟩
    · intro j hj
      exact score_C1 p (fun z=>x z i) (fun z=>x z j) hp (hx i) (hx j) i j
    · intro j hj
      apply affine_C1 _ _ _ (hx j)
      intro a k
      exact hp _

theorem ff_C1 {d w : ℕ} (p : X → BlockSlot d w → ℝ)
    (x : X → V (d+1)) (hp : ∀ j,ContDiff ℝ 1 (fun z=>p z j))
    (hx : ∀ j,ContDiff ℝ 1 (fun z=>x z j)) (c : Fin (d+1)) :
    ContDiff ℝ 1 (fun z=>evalMap (ffOf (p z)) (x z) c) := by
  unfold ffOf
  simp_rw [swiglu_eval]
  apply affine_C1
  · intro a b
    exact hp _
  · intro a
    apply ContDiff.mul
    · apply silu_C1
      apply affine_C1 _ _ _ hx
      intro b j
      exact hp _
    · apply affine_C1 _ _ _ hx
      intro b j
      exact hp _

theorem block_C1 {d w : ℕ} (ε : ℝ) (he : 0 < ε)
    (p : X → BlockSlot d w → ℝ) (x : X → State (d+1))
    (hp : ∀ j,ContDiff ℝ 1 (fun z=>p z j))
    (hx : ∀ i j,ContDiff ℝ 1 (fun z=>x z i j)) (i : ℕ) (c : Fin (d+1)) :
    ContDiff ℝ 1 (fun z=>blockEval (blockOf ε he (p z)) (x z) i c) := by
  let u : X → State (d+1) := fun z=>normalized (blockOf ε he (p z)) (x z)
  have hu : ∀ i j,ContDiff ℝ 1 (fun z=>u z i j) := by
    intro i j
    change ContDiff ℝ 1 (fun z=>evalMap (rms (normGain (p z) false) ε he) (x z i) j)
    apply rms_C1 ε he _ _ _ (hx i)
    intro k
    exact hp _
  let y : X → V (d+1) := fun z=>attResidual (blockOf ε he (p z)) (x z) i
  have hy : ∀ j,ContDiff ℝ 1 (fun z=>y z j) := by
    intro j
    have heq : (fun z=>y z j) =
        (fun z=>x z i j+headEval (headOf (p z)) (u z) i j) := by
      funext z
      simp [y,u,attResidual,headSum,blockOf,Fin.sum_univ_one]
    rw [heq]
    exact (hx i j).add (head_C1 p u hp hu i j)
  change ContDiff ℝ 1 (fun z=> y z c+
    evalMap (ffOf (p z)) (evalMap (rms (normGain (p z) true) ε he) (y z)) c)
  apply (hy c).add
  apply ff_C1 _ _ hp
  intro j
  apply rms_C1 ε he _ _ _ hy
  intro k
  exact hp _

end Calculus

-- Joint regularity in the original finite state and all real slots.
theorem finiteStep_C1 {A O : Type*} [Fintype A] [Fintype O]
    {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε) (l n : ℕ) :
    ContDiff ℝ 1 (finiteStep (A:=A) (O:=O) (d:=d) (w:=w) ε he l n) := by
  classical
  by_cases hl:l<L
  · simp (config := { unfoldPartialApp := true }) only [finiteStep,dif_pos hl]
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro c
    apply block_C1 ε he
    · intro j
      exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
    · intro j c'
      by_cases hj:j<n
      · simpa [A01.extendStream,hj] using
          ((contDiff_apply_apply ℝ ℝ (⟨j,hj⟩ : Fin n) c').comp contDiff_fst :
            ContDiff ℝ 1 (fun z : (Fin n→V (d+1)) × Theta A O d L w=>
              z.1 ⟨j,hj⟩ c'))
      · simpa [A01.extendStream,hj] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : (Fin n→V (d+1)) × Theta A O d L w=>(0:ℝ)))
  · simpa (config := { unfoldPartialApp := true }) [finiteStep,hl] using
      (contDiff_fst : ContDiff ℝ 1 (Prod.fst : (Fin n→V (d+1)) × Theta A O d L w→_))

/- Paper: Theorem 97 "Realization bridge" (Section 1.6). -/
theorem family_C1 {A O : Type*} [Fintype A] [Fintype O]
    {d L cap : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε) (l n : ℕ) :
    ContDiffOn ℝ 1 ((family A O d L cap w ε he).steps l n)
      ((family A O d L cap w ε he).domains l n) :=
  (finiteStep_C1 ε he l n).contDiffOn

theorem readout_C1 {A O : Type*} [Fintype A] [Fintype O]
    {d L : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε) :
    ContDiff ℝ 1 (fun z : V (d+1) × Theta A O d L w=>
      evalMap (readoutOf ε he z.2) z.1) := by
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ 1 (fun z : V (d+1) × Theta A O d L w=>
    evalMap (affine (outputMatrix z.2) (fun _=>0))
      (evalMap (rms (finalGain z.2) ε he) z.1) b)
  apply affine_C1
  · intro j k
    exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
  · intro j
    apply rms_C1 ε he
    · intro k
      exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
    · intro k
      exact (contDiff_apply ℝ ℝ k).comp contDiff_fst


-- Reuse the composition theorem for the same family.
-- Parameters remain in the joint state, without re-selection by layer.
theorem family_run_C1 {A O : Type*} [Fintype A] [Fintype O]
    {d L cap : ℕ} {w : Fin L → ℕ} (ε : ℝ) (he : 0 < ε) (n k : ℕ) :
    ContDiffOn ℝ 1
      (A01.runOn (fun l=>(family A O d L cap w ε he).steps l n) k)
      (A01.runDomain (fun l=>(family A O d L cap w ε he).steps l n)
        (fun l=>(family A O d L cap w ε he).domains l n) k) :=
  A01.contDiffOn_run _ _ (fun l=>family_C1 ε he l n) k

-- The embedding is linear in its independent slots for each token.
theorem embedding_C1 {A O : Type*} [Fintype A] [Fintype O]
    {d L : ℕ} {w : Fin L → ℕ} (a : A) :
    ContDiff ℝ 1 (fun θ : Theta A O d L w=>embeddingOf θ a) := by
  apply contDiff_pi.mpr
  intro j
  exact contDiff_apply ℝ ℝ (Sum.inl (a,j))

end
end LTIntRelease.LTabs.A11.ParameterProfile
