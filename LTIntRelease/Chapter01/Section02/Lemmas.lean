/- Auxiliary lemmas for the proofs of Section 1.2 of the paper. They are not statements of the paper;
the statements are in `Section02.lean`. -/
import LTIntRelease.Chapter01.Section02.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open LTIntRelease.LTabs.A03 (PositionHead rowScore rowValue)
open LTIntRelease.LTabs.A04 (Normalizer atomic)
open MeasureTheory
open scoped ENNReal
noncomputable section

/-! ### Lemma 15. Properties of the aggregate -/

section Lemma15

theorem normalizer_nonempty {J : Type*} [Fintype J] (N : Normalizer J) : Nonempty J := by
  by_contra h
  haveI : IsEmpty J := not_nonempty_iff.mp h
  have h1 := N.total (fun _ => 0)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem constant_row {ι : Type*} [DecidableEq ι] (J : Finset ι) (N : Normalizer J)
    (hN : N.Symmetric) (c : ℝ) (j : J) : N.row (fun _ => c) j = 1 / (J.card : ℝ) := by
  rw [N.constant_scores hN c j, Fintype.card_coe]

theorem aggregate_mem_convexHull {J : Type*} [Fintype J] {V : Type*} [AddCommGroup V]
    [Module ℝ V] (N : Normalizer J) (s : J → ℝ) (v : J → V) :
    aggregate N s v ∈ convexHull ℝ (Set.range v) :=
  (convex_convexHull ℝ (Set.range v)).sum_mem (fun j _ => N.nonneg s j) (N.total s)
    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)

theorem aggregate_contDiffOn_domain {J : Type*} [Fintype J] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : Normalizer J) (w : (J → ℝ) → J → ℝ) (hw : IsPositiveBranch N w) (s : X → J → ℝ)
    (v : X → J → V) (D : Set X) (hp : ∀ j, ContDiffOn ℝ 1 (fun x => w (s x) j) D)
    (hv : ∀ j, ContDiffOn ℝ 1 (fun x => v x j) D) :
    ContDiffOn ℝ 1 (fun x => aggregate N (s x) (v x)) D := by
  haveI := normalizer_nonempty N
  have hden : ∀ x, ∑ k, w (s x) k ≠ 0 := fun x =>
    (Finset.sum_pos (fun k _ => hw.1 (s x) k) Finset.univ_nonempty).ne'
  have e : (fun x => aggregate N (s x) (v x)) =
      fun x => ∑ j, (w (s x) j / ∑ k, w (s x) k) • v x j := by
    funext x
    simp only [aggregate, weightedSum, hw.2]
  rw [e]
  refine ContDiffOn.sum fun j _ => ?_
  exact ((hp j).div (ContDiffOn.sum fun k _ => hp k) (fun x _ => hden x)).smul (hv j)

end Lemma15

/-! ### Proposition 16. Measure representation -/

section Measure16
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem dirac_withDensity (p : Y) (f : Y → ℝ≥0∞) :
    (Measure.dirac p).withDensity f = f p • Measure.dirac p := by
  classical
  ext B hB
  rw [withDensity_apply f hB, restrict_dirac, Measure.smul_apply]
  by_cases hp : p ∈ B
  · simp only [hp, if_true]
    rw [Measure.dirac_apply_of_mem hp, smul_eq_mul, mul_one]
    exact lintegral_dirac p f
  · simp [hp, Measure.dirac_apply]

theorem atomic_withDensity {I : Type*} [DecidableEq I] (J : Finset I) (p : I → Y) (m : I → ℝ)
    (f : Y → ℝ) (hm : ∀ j ∈ J, 0 ≤ m j) :
    (atomic J p m).withDensity (fun y => ENNReal.ofReal (f y)) =
      atomic J p (fun j => m j * f (p j)) := by
  induction J using Finset.induction_on with
  | empty => simp [atomic]
  | @insert j J hj ih =>
    have hmf := hm j (Finset.mem_insert_self _ _)
    have h1 := ih (fun k hk => hm k (Finset.mem_insert_of_mem hk))
    simp only [atomic, Finset.sum_insert hj] at h1 ⊢
    rw [withDensity_add_measure, withDensity_smul_measure, dirac_withDensity, smul_smul,
      ← ENNReal.ofReal_mul hmf, h1]

theorem reweighted_atomic {I : Type*} [DecidableEq I] (J : Finset I) (hJ : J.Nonempty)
    (p : I → Y) (m : I → ℝ) (ω : Y → ℝ) (hm : ∀ j ∈ J, 0 < m j) (hω : ∀ j ∈ J, 0 < ω (p j)) :
    reweighted (atomic J p m) ω =
      atomic J p (LTIntRelease.LTabs.A04.weight J (fun j => m j * ω (p j))) := by
  have hint : ∫ y, ω y ∂atomic J p m =
      LTIntRelease.LTabs.A04.mass J (fun j => m j * ω (p j)) := by
    rw [LTIntRelease.LTabs.A04.atomic_integral J p m (fun j hj => (hm j hj).le) ω]
    simp [LTIntRelease.LTabs.A04.avg, LTIntRelease.LTabs.A04.mass, smul_eq_mul]
  have hW : 0 < LTIntRelease.LTabs.A04.mass J (fun j => m j * ω (p j)) :=
    Finset.sum_pos (fun j hj => mul_pos (hm j hj) (hω j hj)) hJ
  unfold reweighted
  rw [hint, atomic_withDensity J p m ω (fun j hj => (hm j hj).le)]
  unfold atomic LTIntRelease.LTabs.A04.weight
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hW.le)]
  congr 2
  ring

end Measure16

/-! ### Proposition 21. Positional signal of the start token -/

section Signal

theorem aggregate_indicator {ι : Type*} [DecidableEq ι] (J : Finset ι) {z : ι} (hz : z ∈ J)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Normalizer J) (hN : N.Symmetric)
    (s : J → ℝ) (c : ℝ) (hs : ∀ j, s j = c) (u : V) :
    aggregate N s (fun j => if (j : ι) = z then u else 0) = (1 / (J.card : ℝ)) • u := by
  have hs' : s = fun _ => c := funext hs
  subst hs'
  unfold aggregate weightedSum
  simp only [constant_row J N hN c]
  rw [← Finset.smul_sum]
  congr 1
  rw [Fintype.sum_eq_single ⟨z, hz⟩]
  · simp
  · intro j hj
    have : (j : ι) ≠ z := fun h => hj (Subtype.ext h)
    simp [this]

/-- The matrix of the value map of the block: it reads the coordinate `c` of the normalized state. -/
def bosWV (d v : ℕ) (hv : 0 < v) (c : Fin d) (den : ℝ) : Matrix (Fin v) (Fin d) ℝ :=
  Matrix.of fun r k => if r = ⟨0, hv⟩ ∧ k = c then den else 0

/-- The output matrix of the block: it writes the first coordinate of the value into the free
coordinate. -/
def bosO (d v : ℕ) (hv : 0 < v) (free : Fin d) : Matrix (Fin d) (Fin v) ℝ :=
  Matrix.of fun c r => if c = free ∧ r = ⟨0, hv⟩ then 1 else 0

theorem bosWV_mulVec (d v : ℕ) (hv : 0 < v) (c : Fin d) (den : ℝ) (x : Fin d → ℝ) :
    (bosWV d v hv c den).mulVec x = fun r => if r = ⟨0, hv⟩ then den * x c else 0 := by
  funext r
  by_cases hr : r = ⟨0, hv⟩ <;> simp [Matrix.mulVec, dotProduct, bosWV, hr]

theorem sum_sq_single {d : ℕ} (c : Fin d) : ∑ j, ((Pi.single c (1 : ℝ) : Fin d → ℝ) j) ^ 2 = 1 := by
  simp [Pi.single_apply]

theorem rms_single {d : ℕ} (ε : ℝ) (c : Fin d) :
    rmsNorm ε (fun _ => 1) (fun _ => 0) (Pi.single c (1 : ℝ) : Fin d → ℝ) =
      fun k => (Pi.single c (1 : ℝ) : Fin d → ℝ) k / Real.sqrt (1 / (d : ℝ) + ε) := by
  funext k
  simp [rmsNorm, normMap, sum_sq_single]

/-- The value of the head of the block at a position with the token `t`: the indicator of the start
token in the first coordinate. -/
theorem bos_value_vec {d : ℕ} (v : ℕ) (hv : 0 < v) {T : Type} (coord : T → Fin d)
    (hcoord : Function.Injective coord) (bos : T) (ε : ℝ) (den : ℝ) (hden0 : den ≠ 0)
    (hden : Real.sqrt (1 / (d : ℝ) + ε) = den) (t : T) [Decidable (t = bos)] :
    (bosWV d v hv (coord bos) den).mulVec
        (rmsNorm ε (fun _ => 1) (fun _ => 0) (Pi.single (coord t) (1 : ℝ) : Fin d → ℝ)) =
      if t = bos then (Pi.single (⟨0, hv⟩ : Fin v) (1 : ℝ) : Fin v → ℝ) else 0 := by
  rw [rms_single, hden, bosWV_mulVec]
  funext r
  by_cases hr : r = ⟨0, hv⟩
  · subst hr
    by_cases ht : t = bos
    · subst ht
      simp [Pi.single_apply, hden0]
    · have h2 : coord bos ≠ coord t := fun h => ht (hcoord h.symm)
      simp [Pi.single_apply, ht, h2]
  · by_cases ht : t = bos
    · simp [hr, ht, Pi.single_apply]
    · simp [hr, ht]

/-- The abstract part of Proposition 21: a head with a full causal mask, equal scores, a symmetric
normalizer and values that read the indicator of the start token has the aggregate `(1/i) u`. -/
theorem bos_abstract {n : ℕ} {Token X Q K V Θ : Type*} [DecidableEq Token] [AddCommGroup V]
    [Module ℝ V] (A : PositionalInterface n Token X Q K V Θ) (N : ∀ i, Normalizer (A.allowed i))
    (hN : ∀ i, (N i).Symmetric) (hm : A.FullCausal) (a : Fin n → Token) (bos : Token) (θ : Θ)
    (x : Fin n → X) (u : V) (hbos : ∀ j, a j = bos ↔ j.val = 0)
    (hs : ∀ i, ∃ c : ℝ, ∀ j : A.allowed i, A.scoreRow x θ i j = c)
    (hv : ∀ i (j : A.allowed i), A.valueRow x θ i j = if a j = bos then u else 0) (i : Fin n) :
    A.aggregate N x θ i = (1 / ((i : ℕ) + 1 : ℝ)) • u := by
  let z : Fin n := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have hz : z ∈ A.allowed i := by
    rw [hm i]
    exact Finset.mem_Iic.mpr (show z ≤ i from Nat.zero_le _)
  obtain ⟨c, hc⟩ := hs i
  have hiff : ∀ j : Fin n, a j = bos ↔ j = z := fun j =>
    (hbos j).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hvals : A.valueRow x θ i = fun j : A.allowed i => if (j : Fin n) = z then u else 0 := by
    funext j
    rw [hv i j]
    exact if_congr (hiff j) rfl rfl
  unfold PositionalInterface.aggregate
  rw [hvals, aggregate_indicator (A.allowed i) hz (N i) (hN i) _ c hc u]
  have hcard : (A.allowed i).card = (i : ℕ) + 1 := by
    rw [hm i]
    exact Fin.card_Iic i
  rw [hcard]
  push_cast
  rfl

/-- The concrete part of Proposition 21: the block with RMS normalization before attention. -/
theorem block_bos_output (d q v : ℕ) (hv : 0 < v) {T : Type} [DecidableEq T] (coord : T → Fin d)
    (hcoord : Function.Injective coord) (free : Fin d) (hfree : ∀ t, coord t ≠ free) (bos : T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (E : T → Fin d → ℝ) (H : HeadMatrices d q v),
      (∀ t, E t = Pi.single (coord t) 1 ∧ E t free = 0) ∧
      ∀ (Nrm : (n : ℕ) → (i : Fin n) → Normalizer (Finset.Iic i)), (∀ n i, (Nrm n i).Symmetric) →
      ∀ (n : ℕ) (a : Fin n → T), (∀ j, a j = bos ↔ j.val = 0) → ∀ (i : Fin n) (c : Fin d),
        (PreNormBlock.mk (fun _ => 1) (fun _ => 0) H (fun _ => 0)).output ε
          (fun _ i => Finset.Iic i) Nrm (fun j => E (a j)) i c =
          E (a i) c + if c = free then 1 / ((i : ℕ) + 1 : ℝ) else 0 := by
  have hd : 0 < d := Fin.pos (coord bos)
  have hε' : 0 < 1 / (d : ℝ) + ε := by positivity
  obtain ⟨den, hden⟩ : ∃ den : ℝ, Real.sqrt (1 / (d : ℝ) + ε) = den := ⟨_, rfl⟩
  have hden0 : den ≠ 0 := by
    rw [← hden]
    exact (Real.sqrt_pos.mpr hε').ne'
  refine ⟨fun t => Pi.single (coord t) 1,
    ⟨0, 0, bosWV d v hv (coord bos) den, bosO d v hv free, 0⟩, ?_, ?_⟩
  · intro t
    refine ⟨rfl, ?_⟩
    simp [Pi.single_apply, (hfree t).symm]
  · intro Nrm hN n a hbos i c
    let z : Fin n := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
    let u0 : Fin v → ℝ := Pi.single ⟨0, hv⟩ 1
    have hz : z ∈ Finset.Iic i := Finset.mem_Iic.mpr (show z ≤ i from Nat.zero_le _)
    have hiff : ∀ j : Fin n, a j = bos ↔ j = z := fun j =>
      (hbos j).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    set B : PreNormBlock d q v :=
      PreNormBlock.mk (fun _ => 1) (fun _ => 0)
        ⟨0, 0, bosWV d v hv (coord bos) den, bosO d v hv free, 0⟩ (fun _ => 0) with hB
    set x : Fin n → Fin d → ℝ := fun j => Pi.single (coord (a j)) 1 with hx
    have hvalue : ∀ j, rowValue (B.positionHead ε n (fun i => Finset.Iic i)) x () i j =
        if j = z then u0 else 0 := by
      intro j
      show (bosWV d v hv (coord bos) den).mulVec
        (rmsNorm ε (fun _ => 1) (fun _ => 0) (Pi.single (coord (a j)) (1 : ℝ) : Fin d → ℝ)) = _
      rw [bos_value_vec v hv coord hcoord bos ε den hden0 hden (a j)]
      exact if_congr (hiff j) rfl rfl
    have hscore : ∀ j, rowScore (B.positionHead ε n (fun i => Finset.Iic i)) x () i j = 0 := by
      intro j
      simp [rowScore, PreNormBlock.positionHead, hB]
    have hagg : aggregate (Nrm n i)
        (fun j => rowScore (B.positionHead ε n (fun i => Finset.Iic i)) x () i j)
        (fun j => rowValue (B.positionHead ε n (fun i => Finset.Iic i)) x () i j) =
        (1 / ((i : ℕ) + 1 : ℝ)) • u0 := by
      have hfun : (fun j : Finset.Iic i =>
          rowValue (B.positionHead ε n (fun i => Finset.Iic i)) x () i j) =
          fun j : Finset.Iic i => if (j : Fin n) = z then u0 else 0 := funext fun j => hvalue j
      rw [hfun, aggregate_indicator (Finset.Iic i) hz (Nrm n i) (hN n i) _ 0
        (fun j => hscore j) u0, Fin.card_Iic i]
      push_cast
      rfl
    have hout : B.output ε (fun _ i => Finset.Iic i) Nrm x i =
        x i + fun c => if c = free then 1 / ((i : ℕ) + 1 : ℝ) else 0 := by
      unfold PreNormBlock.output PreNormBlock.afterAttention
      rw [hagg]
      funext c
      by_cases hc : c = free <;> simp [hB, u0, Matrix.mulVec_smul, bosO, hc]
    have := congrFun hout c
    simpa [hx] using this

/-- Symmetric normalizers on the full causal sets exist (softmax), so the statement about the block is
not vacuous. -/
theorem softmaxNormalizer_symmetric (J : Type*) [Fintype J] [Nonempty J] :
    (softmaxNormalizer J).Symmetric := by
  intro e s j
  have h : ∑ k, Real.exp (s (e k)) = ∑ k, Real.exp (s k) := Equiv.sum_comp e fun k => Real.exp (s k)
  simp [softmaxNormalizer, h]

end Signal

end
end LTIntRelease.LTInt.Ch1
