/- Operational factorization and semantic capacity.
In the paper: Section 3.4; Appendix C.2.
Related paper statements: Theorem 269, Corollary 270, Theorem 273, Proposition 810, Lemma 811. -/
import LTIntRelease.Chapter04.Core.Operator
import LTIntRelease.Chapter04.Core.Supplement
import LTIntRelease.Chapter04.Core.Saturation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import LTIntRelease.Chapter04.Core.FunctionalCompletion
import LTIntRelease.Chapter04.Core.JointExtension
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Sigma

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module
open scoped BigOperators

/- Paper: Proposition 810 "Coefficient image of causal mixing" (Appendix C.2). -/
/-- Each scalar coordinate of the freely selected output maps can be
    chosen independently. This is the exact tensor-span criterion. -/
theorem causalCoefficientImage_eq {I J K : Type*} [Fintype I]
    (A : I → J → ℝ) (B : K → J → ℝ) :
    (∃ O : I → K → ℝ, ∀ k j, B k j = ∑ h, A h j * O h k) ↔
    ∀ k, B k ∈ Submodule.span ℝ (Set.range A) := by
  classical
  constructor
  · rintro ⟨O,hO⟩ k
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).2
    refine ⟨fun h => O h k,?_⟩
    funext j
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using (hO k j).symm
  · intro h
    have hc : ∀ k, ∃ c : I → ℝ, (∑ i, c i • A i) = B k :=
      fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h k)
    choose c hc using hc
    refine ⟨fun h k => c k h,?_⟩
    intro k j
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using
      (congrFun (hc k) j).symm

-- The following tables use LAG coordinates in each row. The row reversal
-- below is the exact permutation to the paper's source-position coordinates.
def lagPrefixSum {N : ℕ} (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, if j ≤ i then a j else 0

private def lagStrictSum {N : ℕ} (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, if j < i then a j else 0

def lagNormalizedTable {N : ℕ} (a : Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => if j ≤ i then a j / lagPrefixSum a i else 0

def causalCoeffSpace (N : ℕ) : Submodule ℝ (Fin N → Fin N → ℝ) where
  carrier := {M | (∀ i j, i < j → M i j = 0) ∧
    ∀ i k, (∑ j, M i j) = ∑ j, M k j}
  zero_mem' := by simp
  add_mem' := by
    rintro M Q ⟨hM,hMs⟩ ⟨hQ,hQs⟩
    constructor
    · intro i j h; simp [hM i j h,hQ i j h]
    · intro i k
      simp only [Pi.add_apply,Finset.sum_add_distrib,hMs i k,hQs i k]
  smul_mem' := by
    rintro c M ⟨hM,hMs⟩
    constructor
    · intro i j h; simp [hM i j h]
    · intro i k
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hMs i k]

private def lagUpdate {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (p : ℝ) :
    Fin N → ℝ := fun j => if j=i then p else a j

private theorem lagPrefixSum_pos {N : ℕ} (a : Fin N → ℝ) (ha : ∀ j, 0 < a j)
    (i : Fin N) : 0 < lagPrefixSum a i := by
  let b : Fin N → ℝ := fun j => if j ≤ i then a j else 0
  have hb (j : Fin N) : 0 ≤ b j := by
    dsimp [b]
    split_ifs <;> linarith [ha j]
  have hle : b i ≤ ∑ j, b j :=
    Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hb j)
      (Finset.mem_univ i)
  have hi : b i = a i := by simp [b]
  rw [hi] at hle
  exact lt_of_lt_of_le (ha i) hle

/- Paper: Lemma 811 "Sufficient condition for completeness of the causal coefficient space" (Appendix C.2). -/
theorem lagNormalization_rowSum {N : ℕ} (a : Fin N → ℝ)
    (ha : ∀ j, 0 < a j) (i : Fin N) :
    (∑ j, lagNormalizedTable a i j) = 1 := by
  have he : (∑ j, lagNormalizedTable a i j) =
      ∑ j, (if j ≤ i then a j else 0) * (lagPrefixSum a i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold lagNormalizedTable
    split_ifs <;> simp [div_eq_mul_inv]
  rw [he,← Finset.sum_mul]
  change lagPrefixSum a i * (lagPrefixSum a i)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (lagPrefixSum_pos a ha i))

private theorem lagNormalized_mem {N : ℕ} (a : Fin N → ℝ) (ha : ∀ j, 0 < a j) :
    lagNormalizedTable a ∈ causalCoeffSpace N := by
  constructor
  · intro i j h; simp [lagNormalizedTable,not_le_of_gt h]
  · intro i k; rw [lagNormalization_rowSum a ha i,lagNormalization_rowSum a ha k]

private theorem lagPrefixSum_update_self {N : ℕ} (a : Fin N → ℝ)
    (i : Fin N) (p : ℝ) :
    lagPrefixSum (lagUpdate a i p) i = lagStrictSum a i + p := by
  unfold lagPrefixSum lagStrictSum
  calc
    (∑ j, if j ≤ i then lagUpdate a i p j else 0) =
      ∑ j, ((if j < i then a j else 0) + (if j=i then p else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy j i with h|h|h
        · simp [lagUpdate,h,le_of_lt h,ne_of_lt h]
        · subst j; simp [lagUpdate]
        · simp [lagUpdate,not_le_of_gt h,not_lt_of_ge h.le,ne_of_gt h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem lagPrefixSum_update_before {N : ℕ} (a : Fin N → ℝ)
    (i r : Fin N) (p : ℝ) (h : r < i) :
    lagPrefixSum (lagUpdate a i p) r = lagPrefixSum a r := by
  unfold lagPrefixSum
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ r
  · simp [hj,lagUpdate,ne_of_lt (lt_of_le_of_lt hj h)]
  · simp [hj]

private def lagStep {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (p q : ℝ) :
    Fin N → Fin N → ℝ :=
  ((lagStrictSum a i+p)*(lagStrictSum a i+q)/(q-p)) •
    (lagNormalizedTable (lagUpdate a i q)-lagNormalizedTable (lagUpdate a i p))

private theorem lagStep_before {N : ℕ} (a : Fin N → ℝ)
    (i r : Fin N) (p q : ℝ) (h : r < i) (j : Fin N) :
    lagStep a i p q r j = 0 := by
  unfold lagStep
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,lagNormalizedTable,
    lagPrefixSum_update_before a i r p h,lagPrefixSum_update_before a i r q h]
  by_cases hj : j ≤ r
  · simp [hj,lagUpdate,ne_of_lt (lt_of_le_of_lt hj h)]
  · simp [hj]

private theorem lagStep_row {N : ℕ} (a : Fin N → ℝ) (i j : Fin N)
    (p q : ℝ) (ha : ∀ k, 0 < a k) (hp : 0 < p) (hq : 0 < q) (hpq : p < q) :
    lagStep a i p q i j =
      if j=i then lagStrictSum a i else if j < i then -a j else 0 := by
  have hS : 0 ≤ lagStrictSum a i := by
    unfold lagStrictSum
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> linarith [ha k]
  have hP : lagStrictSum a i+p ≠ 0 := by linarith
  have hQ : lagStrictSum a i+q ≠ 0 := by linarith
  have hD : q-p ≠ 0 := by linarith
  unfold lagStep
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,lagNormalizedTable,
    lagPrefixSum_update_self]
  rcases lt_trichotomy j i with h|h|h
  · simp [h,le_of_lt h,ne_of_lt h,lagUpdate]
    field_simp [hP,hQ,hD]
    <;> ring
  · subst j
    simp [lagUpdate]
    field_simp [hP,hQ,hD]
    <;> ring
  · simp [not_le_of_gt h,not_lt_of_ge h.le,ne_of_gt h]

private def rowSumLinear (N : ℕ) :
    (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun M i := ∑ j,M i j
  map_add' := by intro M Q; funext i; exact Finset.sum_add_distrib
  map_smul' := by
    intro c M; funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    exact (Finset.mul_sum _ _ _).symm

private theorem lagStep_zeroRows {N : ℕ} (a : Fin N → ℝ) (i : Fin N)
    (p q : ℝ) (ha : ∀ k, 0 < a k) (hp : 0 < p) (hq : 0 < q) :
    lagStep a i p q ∈ LinearMap.ker (rowSumLinear N) := by
  have hpos (t : ℝ) (ht : 0 < t) (k : Fin N) : 0 < lagUpdate a i t k := by
    unfold lagUpdate
    split_ifs
    · exact ht
    · exact ha k
  have hrow (t : ℝ) (ht : 0 < t) :
      rowSumLinear N (lagNormalizedTable (lagUpdate a i t)) = 1 := by
    funext r
    exact lagNormalization_rowSum _ (hpos t ht) r
  change rowSumLinear N (lagStep a i p q) = 0
  unfold lagStep
  rw [map_smul,map_sub,hrow q hq,hrow p hp,sub_self,smul_zero]

def lagBox {N : ℕ} (lo hi a : Fin N → ℝ) : Prop :=
  ∀ j, lo j < a j ∧ a j < hi j

private theorem lagBox_update {N : ℕ} {lo hi a : Fin N → ℝ}
    (h : lagBox lo hi a) (i : Fin N) (t : ℝ) (ht : lo i < t ∧ t < hi i) :
    lagBox lo hi (lagUpdate a i t) := by
  intro j
  by_cases hj : j=i
  · subst j; simpa [lagUpdate] using ht
  · simpa [lagUpdate,hj] using h j

def positiveLagSet {N : ℕ} (lo hi : Fin N → ℝ) : Set (Fin N → Fin N → ℝ) :=
  {M | ∃ a, lagBox lo hi a ∧ M=lagNormalizedTable a}

private theorem lagStep_mem_span {N : ℕ} {lo hi a : Fin N → ℝ}
    (h : lagBox lo hi a) (i : Fin N) (p q : ℝ)
    (hp : lo i < p ∧ p < hi i) (hq : lo i < q ∧ q < hi i) :
    lagStep a i p q ∈ Submodule.span ℝ (positiveLagSet lo hi) := by
  let S := Submodule.span ℝ (positiveLagSet lo hi)
  have hP : lagNormalizedTable (lagUpdate a i p) ∈ S :=
    Submodule.subset_span ⟨_,lagBox_update h i p hp,rfl⟩
  have hQ : lagNormalizedTable (lagUpdate a i q) ∈ S :=
    Submodule.subset_span ⟨_,lagBox_update h i q hq,rfl⟩
  exact S.smul_mem _ (S.sub_mem hQ hP)

-- Elementary row correction: earlier rows vanish, strict-lower part of
-- the target row is one negative unit entry, and every row sum is zero.
-- Later rows are allowed to change and are corrected in the next steps.
private theorem lag_row_correction {N : ℕ} (lo hi : Fin N → ℝ)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j,lo j < hi j)
    (i k : Fin N) (hk : k < i) :
    ∃ E ∈ Submodule.span ℝ (positiveLagSet lo hi),
      E ∈ LinearMap.ker (rowSumLinear N) ∧
      (∀ r, r < i → ∀ j,E r j=0) ∧
      (∀ j, j < i → E i j = if j=k then -1 else 0) := by
  classical
  let a : Fin N → ℝ := fun j => (lo j+hi j)/2
  let b : Fin N → ℝ := fun j => (a j+hi j)/2
  have ha : lagBox lo hi a := fun j => by dsimp [a]; constructor <;> linarith [hbox j]
  have hb : lagBox lo hi b := fun j => by
    dsimp [b]
    constructor <;> linarith [(ha j).1,(ha j).2,hbox j]
  have hab (j : Fin N) : a j < b j := by dsimp [b]; linarith [(ha j).2]
  have hpa (j : Fin N) : 0 < a j := lt_of_le_of_lt (hlo j) (ha j).1
  have hpb (j : Fin N) : 0 < b j := lt_trans (hpa j) (hab j)
  let a' := lagUpdate a k (b k)
  have ha' : lagBox lo hi a' := lagBox_update ha k _ (hb k)
  have hpa' (j : Fin N) : 0 < a' j := lt_of_le_of_lt (hlo j) (ha' j).1
  let P := lagStep a i (a i) (b i)
  let Q := lagStep a' i (a i) (b i)
  let E := (b k-a k)⁻¹ • (Q-P)
  let S := Submodule.span ℝ (positiveLagSet lo hi)
  have hP : P ∈ S := lagStep_mem_span ha i _ _ (ha i) (hb i)
  have hQ : Q ∈ S := lagStep_mem_span ha' i _ _ (ha i) (hb i)
  have hP0 : P ∈ LinearMap.ker (rowSumLinear N) :=
    lagStep_zeroRows a i _ _ hpa (hpa i) (hpb i)
  have hQ0 : Q ∈ LinearMap.ker (rowSumLinear N) :=
    lagStep_zeroRows a' i _ _ hpa' (hpa i) (hpb i)
  refine ⟨E,S.smul_mem _ (S.sub_mem hQ hP),
    (LinearMap.ker (rowSumLinear N)).smul_mem _
      ((LinearMap.ker (rowSumLinear N)).sub_mem hQ0 hP0),?_,?_⟩
  · intro r hr j
    simp [E,P,Q,lagStep_before a i r (a i) (b i) hr j,
      lagStep_before a' i r (a i) (b i) hr j]
  · intro j hj
    have h1 := lagStep_row a i j (a i) (b i) hpa (hpa i) (hpb i) (hab i)
    have h2 := lagStep_row a' i j (a i) (b i) hpa' (hpa i) (hpb i) (hab i)
    simp [ne_of_lt hj,hj] at h1 h2
    change (b k-a k)⁻¹ * (Q i j-P i j) = _
    rw [show Q i j = -a' j from h2,show P i j = -a j from h1]
    by_cases h : j=k
    · subst j
      have hn : b k-a k ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hab k))
      simp [a',lagUpdate]
      field_simp [hn]
      <;> ring
    · simp [a',lagUpdate,h]

private theorem same_row_of_other_entries {N : ℕ}
    (u v : Fin N → ℝ) (i : Fin N)
    (hs : (∑ j,u j) = ∑ j,v j) (h : ∀ j,j≠i → u j=v j) :
    u i=v i := by
  classical
  have he : (∑ j ∈ Finset.univ.erase i,u j) =
      ∑ j ∈ Finset.univ.erase i,v j := by
    apply Finset.sum_congr rfl
    intro j hj; exact h j (Finset.mem_erase.1 hj).1
  have hu := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) u (Finset.mem_univ i)
  have hv := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) v (Finset.mem_univ i)
  linarith

/- Paper: Lemma 811 "Sufficient condition for completeness of the causal coefficient space" (Appendix C.2). -/
/-- Exact finite span in lag coordinates; no limiting attention,
    no zero potential, no unproved independence of head weights. -/
theorem positiveLag_span_eq {n : ℕ} (lo hi : Fin (n+1) → ℝ)
    (hlo : ∀ j,0 ≤ lo j) (hbox : ∀ j,lo j < hi j) :
    Submodule.span ℝ (positiveLagSet lo hi) = causalCoeffSpace (n+1) := by
  classical
  let N := n+1
  let S := Submodule.span ℝ (positiveLagSet lo hi)
  let T := causalCoeffSpace N
  let Z := LinearMap.ker (rowSumLinear N)
  have hST : S ≤ T := by
    apply Submodule.span_le.2
    rintro M ⟨a,ha,rfl⟩
    exact lagNormalized_mem a fun j => lt_of_le_of_lt (hlo j) (ha j).1
  have hcorr (i k : Fin N) (hk : k < i) :
      ∃ E ∈ S ⊓ Z, (∀ r,r < i → ∀ j,E r j=0) ∧
        ∀ j,j < i → E i j = if j=k then -1 else 0 := by
    obtain ⟨E,hE,hZ,hbefore,hrow⟩ := lag_row_correction lo hi hlo hbox i k hk
    exact ⟨E,⟨hE,hZ⟩,hbefore,hrow⟩
  have hzero (M : Fin N → Fin N → ℝ) (hM : M∈T) (hMZ : M∈Z) : M∈S := by
    have approx : ∀ m ≤ N, ∃ Q∈S⊓Z, ∀ r : Fin N, r.val < m → Q r = M r := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0,(S⊓Z).zero_mem,fun r hr => (Nat.not_lt_zero _ hr).elim⟩
      | succ m ih =>
        intro hm
        obtain ⟨Q,hQ,hprev⟩ := ih (by omega)
        let i : Fin N := ⟨m,by omega⟩
        let K := {k : Fin N // k < i}
        have he (k : K) : ∃ E∈S⊓Z,
            (∀ r,r < i → ∀ j,E r j=0) ∧
            ∀ j,j < i → E i j=if j=k.val then -1 else 0 :=
          hcorr i k.val k.property
        choose E hE hEprev hErow using he
        let C := ∑ k : K, (Q i k.val-M i k.val) • E k
        let Q' := Q+C
        have hC : C∈S⊓Z := (S⊓Z).sum_mem fun k _ =>
          (S⊓Z).smul_mem _ (hE k)
        have hQ' : Q'∈S⊓Z := (S⊓Z).add_mem hQ hC
        have hQT : Q'∈T := hST hQ'.1
        have hzeroQ : rowSumLinear N Q'=0 := hQ'.2
        have hzeroM : rowSumLinear N M=0 := hMZ
        have hbelow (j : Fin N) (hj : j < i) : Q' i j=M i j := by
          let k₀ : K := ⟨j,hj⟩
          have hCij : C i j = -(Q i j-M i j) := by
            unfold C
            simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hErow _ j hj]
            rw [Finset.sum_eq_single k₀]
            · simp [k₀]
            · intro k _ hk
              have hne : j ≠ k.val := fun h => hk (Subtype.ext h.symm)
              simp [hne]
            · simp
          change Q i j+C i j=M i j
          rw [hCij]; ring
        have hsame (j : Fin N) (hj : j≠i) : Q' i j=M i j := by
          rcases lt_or_gt_of_ne hj with h|h
          · exact hbelow j h
          · rw [hQT.1 i j h,hM.1 i j h]
        have hdiag : Q' i i=M i i := same_row_of_other_entries (Q' i) (M i) i
          (by
            have h1 := congrFun hzeroQ i
            have h2 := congrFun hzeroM i
            exact h1.trans h2.symm) hsame
        refine ⟨Q',hQ',?_⟩
        intro r hr
        funext j
        by_cases hri : r=i
        · subst r
          by_cases hji : j=i
          · subst j; exact hdiag
          · exact hsame j hji
        · have hlt : r < i := by
            have hne : r.val≠m := fun h => hri (Fin.ext h)
            change r.val < m
            omega
          have hC0 : C r j=0 := by
            simp [C,Finset.sum_apply,hEprev _ r hlt j]
          change Q r j+C r j=M r j
          rw [hC0,add_zero]
          exact congrFun (hprev r hlt) j
    obtain ⟨Q,hQ,h⟩ := approx N le_rfl
    have he : Q=M := funext fun r => h r r.isLt
    exact he ▸ hQ.1
  apply le_antisymm hST
  intro M hM
  let a : Fin N → ℝ := fun j => (lo j+hi j)/2
  have ha : lagBox lo hi a := fun j => by dsimp [a]; constructor <;> linarith [hbox j]
  have hap (j : Fin N) : 0 < a j := lt_of_le_of_lt (hlo j) (ha j).1
  let A := lagNormalizedTable a
  have hA : A∈S := Submodule.subset_span ⟨a,ha,rfl⟩
  let s : ℝ := ∑ j,M 0 j
  let M₀ := M-s•A
  have hM₀ : M₀∈T := T.sub_mem hM (T.smul_mem _ (hST hA))
  have hM₀Z : M₀∈Z := by
    change rowSumLinear N (M-s•A)=0
    rw [map_sub,map_smul]
    funext r
    change (∑ j,M r j)-s*(∑ j,A r j)=0
    rw [lagNormalization_rowSum a hap r,hM.2 r 0]
    change s-s*1=0
    ring
  have hm := hzero M₀ hM₀ hM₀Z
  have hm' := S.add_mem hm (S.smul_mem s hA)
  have hEq : M₀+s•A=M := by dsimp [M₀]; abel
  rwa [hEq] at hm'

-- Reversal of the active coordinates of a row is an involution.
private def reverseLagIndex {N : ℕ} (i j : Fin N) : Fin N :=
  if h : j ≤ i then ⟨i.val-j.val,by omega⟩ else j

private theorem reverseLagIndex_involutive {N : ℕ} (i : Fin N) :
    Function.Involutive (reverseLagIndex i) := by
  intro j
  by_cases hj : j ≤ i
  · have hj' : reverseLagIndex i j ≤ i := by
      simp only [reverseLagIndex,dif_pos hj]
      change i.val-j.val ≤ i.val
      omega
    apply Fin.ext
    have hval (k : Fin N) (hk : k ≤ i) :
        (reverseLagIndex i k).val = i.val - k.val := by
      unfold reverseLagIndex
      rw [dif_pos hk]
    rw [hval _ hj', hval _ hj]
    omega
  · simp [reverseLagIndex,hj]

def lagPositionEquiv (N : ℕ) :
    (Fin N → Fin N → ℝ) ≃ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun M i j := M i (reverseLagIndex i j)
  invFun M i j := M i (reverseLagIndex i j)
  left_inv := by
    intro M; funext i j
    change M i (reverseLagIndex i (reverseLagIndex i j)) = M i j
    rw [reverseLagIndex_involutive]
  right_inv := by
    intro M; funext i j
    change M i (reverseLagIndex i (reverseLagIndex i j)) = M i j
    rw [reverseLagIndex_involutive]
  map_add' := by intro M Q; rfl
  map_smul' := by intro c M; rfl

theorem lagPositionEquiv_preserves_space {N : ℕ} :
    (causalCoeffSpace N).map (lagPositionEquiv N).toLinearMap = causalCoeffSpace N := by
  have hmem (M : Fin N → Fin N → ℝ) (hm : M∈causalCoeffSpace N) :
      lagPositionEquiv N M∈causalCoeffSpace N := by
    constructor
    · intro i j h
      change M i (reverseLagIndex i j)=0
      simpa [reverseLagIndex,not_le_of_gt h] using hm.1 i j h
    · intro i k
      let e (r : Fin N) : Fin N ≃ Fin N :=
        ⟨reverseLagIndex r, reverseLagIndex r, reverseLagIndex_involutive r,
          reverseLagIndex_involutive r⟩
      change (∑ j,M i (e i j))=∑ j,M k (e k j)
      rw [(e i).sum_comp,(e k).sum_comp]
      exact hm.2 i k
  apply le_antisymm
  · rintro M ⟨Q,hQ,rfl⟩; exact hmem Q hQ
  · intro M hM
    exact ⟨lagPositionEquiv N M,hmem M hM,
      (lagPositionEquiv N).left_inv M⟩



/- Paper: Lemma 811 "Sufficient condition for completeness of the causal coefficient space" (Appendix C.2). -/
/-- Explicit source-position form of the normalized lag table. -/
theorem lagPositionEquiv_table {N : ℕ} (a : Fin N → ℝ) (i j : Fin N) :
    lagPositionEquiv N (lagNormalizedTable a) i j =
      if h : j ≤ i then a ⟨i.val-j.val,by omega⟩ / lagPrefixSum a i else 0 := by
  by_cases hj : j ≤ i
  · have hlag : (⟨i.val-j.val,by omega⟩ : Fin N) ≤ i := by
      change i.val-j.val ≤ i.val; omega
    simp [lagPositionEquiv,reverseLagIndex,lagNormalizedTable,hj,hlag]
  · simp [lagPositionEquiv,reverseLagIndex,lagNormalizedTable,hj]

/- Paper: Lemma 811 "Sufficient condition for completeness of the causal coefficient space" (Appendix C.2). -/
theorem positiveSourceLag_span_eq {n : ℕ} (lo hi : Fin (n+1) → ℝ)
    (hlo : ∀ j,0 ≤ lo j) (hbox : ∀ j,lo j < hi j) :
    Submodule.span ℝ ((lagPositionEquiv (n+1)) '' positiveLagSet lo hi) =
      causalCoeffSpace (n+1) := by
  change Submodule.span ℝ ((lagPositionEquiv (n+1)).toLinearMap '' positiveLagSet lo hi) = _
  rw [← Submodule.map_span,positiveLag_span_eq lo hi hlo hbox,
    lagPositionEquiv_preserves_space]

private abbrev StrictLowerCoord (N : ℕ) :=
  {p : Fin N × Fin N // p.2 < p.1}

private def strictLowerSigmaEquiv (N : ℕ) :
    StrictLowerCoord N ≃ (Σ i : Fin N, Fin i.val) where
  toFun p := ⟨p.val.1,⟨p.val.2.val,p.property⟩⟩
  invFun p := ⟨(p.1,⟨p.2.val,lt_trans p.2.isLt p.1.isLt⟩),p.2.isLt⟩
  left_inv := by intro p; apply Subtype.ext; apply Prod.ext <;> rfl
  right_inv := by intro p; cases p; rfl

private theorem strictLowerCoord_card (N : ℕ) :
    Fintype.card (StrictLowerCoord N)=N*(N-1)/2 := by
  classical
  have hsum (m : ℕ) : 2*(∑ i : Fin m,i.val)=m*(m-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc,Fin.val_last]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one] at ih ⊢
        nlinarith [ih]
  calc
    Fintype.card (StrictLowerCoord N) =
        Fintype.card (Σ i : Fin N,Fin i.val) :=
      Fintype.card_congr (strictLowerSigmaEquiv N)
    _ = ∑ i : Fin N,i.val := by simp [Fintype.card_sigma]
    _ = N*(N-1)/2 := by have h := hsum N; omega

-- A row sum and the strict lower coordinates are independent coordinates
-- of exactly the common-row-sum lower-triangular space.
private def coefficientCoordinates (n : ℕ) :
    causalCoeffSpace (n+1) ≃ₗ[ℝ] ℝ × (StrictLowerCoord (n+1) → ℝ) := by
  classical
  let N := n+1
  let L : causalCoeffSpace N →ₗ[ℝ] ℝ × (StrictLowerCoord N → ℝ) :=
    { toFun := fun M => (∑ j,M.val 0 j,fun p => M.val p.val.1 p.val.2)
      map_add' := by
        intro M Q
        apply Prod.ext
        · change (∑ j : Fin N, (M.val 0 j + Q.val 0 j)) =
            (∑ j : Fin N, M.val 0 j) + (∑ j : Fin N, Q.val 0 j)
          exact Finset.sum_add_distrib
        · rfl
      map_smul' := by
        intro c M
        apply Prod.ext
        · change (∑ j : Fin N, (c * M.val 0 j)) = c * (∑ j : Fin N, M.val 0 j)
          exact (Finset.mul_sum _ _ _).symm
        · rfl }
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro M Q h
    apply Subtype.ext
    funext i j
    have hs0 : (∑ k,M.val 0 k)=∑ k,Q.val 0 k := congrArg Prod.fst h
    have hs : (∑ k,M.val i k)=∑ k,Q.val i k := by
      rw [M.property.2 i 0,Q.property.2 i 0,hs0]
    have hother (k : Fin N) (hk : k≠i) : M.val i k=Q.val i k := by
      rcases lt_or_gt_of_ne hk with hlt|hgt
      · exact congrFun (congrArg Prod.snd h) ⟨(i,k),hlt⟩
      · rw [M.property.1 i k hgt,Q.property.1 i k hgt]
    by_cases hj : j=i
    · subst j; exact same_row_of_other_entries (M.val i) (Q.val i) i hs hother
    · exact hother j hj
  · rintro ⟨s,c⟩
    let D (i : Fin N) := ∑ j : Fin N, if h : j < i then c ⟨(i,j),h⟩ else 0
    let M : Fin N → Fin N → ℝ := fun i j =>
      if h : j < i then c ⟨(i,j),h⟩ else if j=i then s-D i else 0
    have hr (i : Fin N) : (∑ j,M i j)=s := by
      calc
        (∑ j,M i j) =
          ∑ j, ((if h : j < i then c ⟨(i,j),h⟩ else 0) +
            (if j=i then s-D i else 0)) := by
              apply Finset.sum_congr rfl
              intro j _
              rcases lt_trichotomy j i with h|h|h
              · simp [M,h,ne_of_lt h]
              · subst j; simp [M]
              · simp [M,ne_of_gt h,not_lt_of_ge h.le]
        _ = s := by
          rw [Finset.sum_add_distrib]
          change D i + (∑ j : Fin N, if j=i then s-D i else 0)=s
          simp
    have hM : M∈causalCoeffSpace N := by
      constructor
      · intro i j h; simp [M,ne_of_gt h,not_lt_of_ge h.le]
      · intro i k; rw [hr i,hr k]
    refine ⟨⟨M,hM⟩,?_⟩
    apply Prod.ext
    · exact hr 0
    · funext p
      simp [L,M,p.property]

/- Paper: Lemma 811 "Sufficient condition for completeness of the causal coefficient space" (Appendix C.2). -/
/-- Finite positive context cap. For N=n+1 this is 1+N(N-1)/2. -/
theorem causalCoeffSpace_finrank (n : ℕ) :
    finrank ℝ (causalCoeffSpace (n+1)) = 1+(n+1)*n/2 := by
  classical
  rw [(coefficientCoordinates n).finrank_eq,Module.finrank_prod,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card,strictLowerCoord_card]
  simp

/- Paper: Lemma 811 "Sufficient condition for completeness of the causal coefficient space" (Appendix C.2). -/
/-- A basis is chosen from the ACTUAL positive lag tables in the declared
    open box. Its cardinality, not just an upper bound, is the head count. -/
theorem finiteLag_basis_exists {n : ℕ} (lo hi : Fin (n+1) → ℝ)
    (hlo : ∀ j,0 ≤ lo j) (hbox : ∀ j,lo j < hi j) :
    ∃ t : Finset (Fin (n+1) → Fin (n+1) → ℝ),
      (↑t : Set _) ⊆ (lagPositionEquiv (n+1)) '' positiveLagSet lo hi ∧
      t.card=1+(n+1)*n/2 ∧
      Submodule.span ℝ (↑t : Set _) = causalCoeffSpace (n+1) ∧
      LinearIndepOn ℝ (id : (Fin (n+1) → Fin (n+1) → ℝ) → (Fin (n+1) → Fin (n+1) → ℝ))
        (↑t : Set (Fin (n+1) → Fin (n+1) → ℝ)) := by
  classical
  obtain ⟨t,ht,hn,hspan,hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ ((lagPositionEquiv (n+1)) '' positiveLagSet lo hi)
  rw [positiveSourceLag_span_eq lo hi hlo hbox,causalCoeffSpace_finrank] at hn
  rw [positiveSourceLag_span_eq lo hi hlo hbox] at hspan
  exact ⟨t,ht,hn,hspan,hli⟩

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4). -/
/-- Complete invariant under a free anchored correction. Pi may be the
    orthogonal projection onto ker H; the proof uses precisely its range.
    Arbitrary ranks, including H=0, are covered. -/
theorem anchorShift_projected_complete
    {X A Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ X] [FiniteDimensional ℝ A]
    [AddCommGroup Y] [Module ℝ Y]
    (H : X →ₗ[ℝ] A) (Pi : X →ₗ[ℝ] X)
    (hPi : LinearMap.range Pi = LinearMap.ker H)
    (Z Z' : X →ₗ[ℝ] Y) :
    (∃ D : A →ₗ[ℝ] Y, Z'=Z+D.comp H) ↔ Z'.comp Pi=Z.comp Pi := by
  constructor
  · rintro ⟨D,rfl⟩
    ext x
    have hK : Pi x ∈ LinearMap.ker H := by rw [← hPi]; exact ⟨x,rfl⟩
    have h0 : H (Pi x)=0 := hK
    change Z (Pi x)+D (H (Pi x))=Z (Pi x)
    rw [h0,map_zero,add_zero]
  · intro h
    let delta := Z'-Z
    have hz (x : X) (hx : x∈LinearMap.ker H) : delta x=0 := by
      rw [← hPi] at hx
      obtain ⟨u,rfl⟩ := hx
      change Z' (Pi u)-Z (Pi u)=0
      exact sub_eq_zero.mpr (congrArg (fun f : X →ₗ[ℝ] Y => f u) h)
    obtain ⟨lift,hlift⟩ := reader_range_lift H
    obtain ⟨U,hU⟩ := (LinearMap.range H).exists_isCompl
    let e := Submodule.prodEquivOfIsCompl (LinearMap.range H) U hU
    let proj : A →ₗ[ℝ] LinearMap.range H :=
      (LinearMap.fst ℝ (LinearMap.range H) U).comp e.symm.toLinearMap
    let D := delta.comp (lift.comp proj)
    have hp (x : X) : proj (H x) = ⟨H x,⟨x,rfl⟩⟩ := by
      let z : LinearMap.range H := ⟨H x,⟨x,rfl⟩⟩
      change (e.symm (z : A)).1 = z
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    refine ⟨D,?_⟩
    ext x
    have hK : x-lift ⟨H x,⟨x,rfl⟩⟩∈LinearMap.ker H := by
      change H (x-lift ⟨H x,⟨x,rfl⟩⟩)=0
      rw [map_sub,hlift,sub_self]
    have he := hz _ hK
    rw [map_sub,sub_eq_zero] at he
    change Z' x=Z x+delta (lift (proj (H x)))
    rw [hp,← he]
    change Z' x=Z x+(Z' x-Z x)
    abel

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4). -/
/-- An independently available opposite shift preserves any subsequent
    external observation on the common domain. -/
theorem anchorShift_preserves_observation {A L Y : Type*} [AddCommGroup L]
    (p : A → L) (r : A × L → Y) :
    r ∘ anchorShear (-p) ∘ anchorShear p = r := by
  funext x
  change r (anchorShear (-p) (anchorShear p x))=r x
  rw [(anchorShear_inverse p x).1]

abbrev AnchorLabels := Fin 3 → Fin 3

def anchorValue (i : Fin 3) (a : AnchorLabels) : ℝ := (a i).val

def anchorOld : AnchorLabels → Fin 4 → ℝ :=
  fun a => ![anchorValue 0 a,anchorValue 1 a,anchorValue 2 a,0]

def anchorNew (f : ℝ → ℝ) : AnchorLabels → Fin 4 → ℝ :=
  fun a => ![anchorValue 0 a,anchorValue 1 a,anchorValue 2 a,
    f (anchorValue 1 a)-f (anchorValue 0 a)]

private def anchorBase4 : Fin 4 → AnchorLabels → ℝ :=
  ![1,anchorValue 0,anchorValue 1,anchorValue 2]

private def anchorBase5 (f : ℝ → ℝ) : Fin 5 → AnchorLabels → ℝ :=
  ![1,anchorValue 0,anchorValue 1,anchorValue 2,
    fun a => f (anchorValue 1 a)-f (anchorValue 0 a)]

private theorem anchorBase4_independent : LinearIndependent ℝ anchorBase4 := by
  apply Fintype.linearIndependent_iff.2
  intro g h i
  have hEval (a : AnchorLabels) : g 0 * 1 + g 1 * anchorValue 0 a + g 2 * anchorValue 1 a + g 3 * anchorValue 2 a = 0 := by
    simpa only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply,
      show anchorBase4 0 a = 1 from rfl,
      show anchorBase4 1 a = anchorValue 0 a from rfl,
      show anchorBase4 2 a = anchorValue 1 a from rfl,
      show anchorBase4 3 a = anchorValue 2 a from rfl] using congrFun h a
  have h0 := hEval (fun _ : Fin 3 => (0 : Fin 3))
  have h1 := hEval (fun j : Fin 3 => if j = 0 then (1 : Fin 3) else 0)
  have h2 := hEval (fun j : Fin 3 => if j = 1 then (1 : Fin 3) else 0)
  have h3 := hEval (fun j : Fin 3 => if j = 2 then (1 : Fin 3) else 0)
  norm_num [anchorValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2 h3
  have hz0 : g 0 = 0 := by linarith
  have hz1 : g 1 = 0 := by linarith
  have hz2 : g 2 = 0 := by linarith
  have hz3 : g 3 = 0 := by linarith
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3

private theorem anchorBase5_independent (f : ℝ → ℝ)
    (hf : f 2-f 1≠f 1-f 0) : LinearIndependent ℝ (anchorBase5 f) := by
  apply Fintype.linearIndependent_iff.2
  intro g h i
  have hEval (a : AnchorLabels) : g 0 * 1 + g 1 * anchorValue 0 a + g 2 * anchorValue 1 a + g 3 * anchorValue 2 a + g 4 * (f (anchorValue 1 a) - f (anchorValue 0 a)) = 0 := by
    simpa only [Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply,
      show (anchorBase5 f) 0 a = 1 from rfl,
      show (anchorBase5 f) 1 a = anchorValue 0 a from rfl,
      show (anchorBase5 f) 2 a = anchorValue 1 a from rfl,
      show (anchorBase5 f) 3 a = anchorValue 2 a from rfl,
      show (anchorBase5 f) 4 a = (f (anchorValue 1 a) - f (anchorValue 0 a)) from rfl] using congrFun h a
  have h0 := hEval (fun _ : Fin 3 => (0 : Fin 3))
  have h1 := hEval (fun j : Fin 3 => if j = 0 then (1 : Fin 3) else 0)
  have h2 := hEval (fun j : Fin 3 => if j = 1 then (1 : Fin 3) else 0)
  have h3 := hEval (fun j : Fin 3 => if j = 2 then (1 : Fin 3) else 0)
  have h4 := hEval (fun j : Fin 3 => if j = 1 then (2 : Fin 3) else 0)
  norm_num [anchorValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2 h3 h4
  have hnonzero : f 2-2*f 1+f 0≠0 := by
    intro h'; apply hf; linarith
  have hp : g 4 * (f 2-2*f 1+f 0)=0 := by
    linear_combination h4-2*h2+h0
  have hg : g 4=0 := (mul_eq_zero.mp hp).resolve_right hnonzero
  simp [hg] at h1 h2
  have hz0 : g 0 = 0 := by linarith
  have hz1 : g 1 = 0 := by linarith
  have hz2 : g 2 = 0 := by linarith
  have hz3 : g 3 = 0 := by linarith
  have hz4 : g 4 = 0 := by exact hg
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3
  · exact hz4

private theorem anchorOld_span :
    affineSpace anchorOld = Submodule.span ℝ (Set.range anchorBase4) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro g (⟨j,rfl⟩ | h)
    · fin_cases j
      · exact Submodule.subset_span ⟨1,rfl⟩
      · exact Submodule.subset_span ⟨2,rfl⟩
      · exact Submodule.subset_span ⟨3,rfl⟩
      · exact (Submodule.span ℝ (Set.range anchorBase4)).zero_mem
    · have hg : g=1 := h
      subst g; exact Submodule.subset_span ⟨0,rfl⟩
  · apply Submodule.span_le.2
    rintro g ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.subset_span (Or.inr rfl)
    · exact Submodule.subset_span (Or.inl ⟨0,rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨1,rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨2,rfl⟩)

private theorem anchorNew_span (f : ℝ → ℝ) :
    affineSpace (anchorNew f) = Submodule.span ℝ (Set.range (anchorBase5 f)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro g (⟨j,rfl⟩ | h)
    · fin_cases j
      · exact Submodule.subset_span ⟨1,rfl⟩
      · exact Submodule.subset_span ⟨2,rfl⟩
      · exact Submodule.subset_span ⟨3,rfl⟩
      · exact Submodule.subset_span ⟨4,rfl⟩
    · have hg : g=1 := h
      subst g; exact Submodule.subset_span ⟨0,rfl⟩
  · apply Submodule.span_le.2
    rintro g ⟨j,rfl⟩
    fin_cases j
    · exact Submodule.subset_span (Or.inr rfl)
    · exact Submodule.subset_span (Or.inl ⟨0,rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨1,rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨2,rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨3,rfl⟩)

-- Keep all original coordinates and one independent late channel. This
-- is the same fixed dimension before and after the nonlinear shift.
/- Paper: Corollary 270 "The affine hull is not universal" (Section 3.4). -/
theorem nonlinear_anchor_affine_rank_change (f : ℝ → ℝ)
    (hf : f 2-f 1≠f 1-f 0) :
    finrank ℝ (affineSpace anchorOld)=4 ∧
      finrank ℝ (affineSpace (anchorNew f))=5 ∧
      SameFibers anchorOld (anchorNew f) := by
  have hOld : Function.Injective anchorOld := by
    intro a b h
    funext i
    apply Fin.ext
    fin_cases i
    · have he : anchorValue 0 a=anchorValue 0 b := congrFun h 0
      dsimp [anchorValue] at he
      exact_mod_cast he
    · have he : anchorValue 1 a=anchorValue 1 b := congrFun h 1
      dsimp [anchorValue] at he
      exact_mod_cast he
    · have he : anchorValue 2 a=anchorValue 2 b := congrFun h 2
      dsimp [anchorValue] at he
      exact_mod_cast he
  have hNew : Function.Injective (anchorNew f) := by
    intro a b h
    funext i
    apply Fin.ext
    fin_cases i
    · have he : anchorValue 0 a=anchorValue 0 b := congrFun h 0
      dsimp [anchorValue] at he
      exact_mod_cast he
    · have he : anchorValue 1 a=anchorValue 1 b := congrFun h 1
      dsimp [anchorValue] at he
      exact_mod_cast he
    · have he : anchorValue 2 a=anchorValue 2 b := congrFun h 2
      dsimp [anchorValue] at he
      exact_mod_cast he
  refine ⟨?_,?_,injective_fiber_comparison hOld hNew⟩
  · rw [anchorOld_span,finrank_span_eq_card anchorBase4_independent]
    simp
  · rw [anchorNew_span,finrank_span_eq_card (anchorBase5_independent f hf)]
    simp

def readerRow (k : Fin 2) : Fin 2 → ℝ := fun j => if j=k then 1 else 0
def readerTable (k : Fin 2) : Fin 2 → Fin 2 → ℝ :=
  fun i j => readerRow k i * readerRow k j

/-- The relation on unmarked late tables permits exactly ONE of the two
    reader rows at a time. It is not their generated additive group. -/
def forgottenReaderRelation (Z Z' : Fin 2 → Fin 2 → ℝ) : Prop :=
  ∃ k : Fin 2, ∃ u : Fin 2 → ℝ, ∀ i j,
    Z' i j-Z i j=u i*readerRow k j

/- Paper: Theorem 273 "Necessity of preserving the reading interface" (Section 3.4). -/
theorem readerForgotten_not_transitive :
    ¬ Transitive forgottenReaderRelation := by
  intro h
  have hAB : forgottenReaderRelation (readerTable 0) 0 := by
    refine ⟨0,fun i => -readerRow 0 i,?_⟩
    intro i j; simp [readerTable]
  have hBC : forgottenReaderRelation 0 (readerTable 1) := by
    refine ⟨1,readerRow 1,?_⟩
    intro i j; simp [readerTable]
  obtain ⟨k,u,he⟩ := h hAB hBC
  have h00 := he 0 0
  have h01 := he 0 1
  have h10 := he 1 0
  have h11 := he 1 1
  have hn (a b : Fin 2) : readerTable 1 a b-readerTable 0 a b =
      if a=b then (if a=0 then -1 else 1) else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [readerTable,readerRow]
  rw [hn] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  have h00' : u 0 * readerRow k 0 = -1 := by linarith [h00]
  have h01' : u 0 * readerRow k 1 = 0 := mul_eq_zero.mpr h01
  have h10' : u 1 * readerRow k 0 = 0 := mul_eq_zero.mpr h10
  have h11' : u 1 * readerRow k 1 = 1 := by linarith [h11]
  have hminor := outer_product_minor (u 0) (u 1) (readerRow k 0) (readerRow k 1)
  rw [h00',h01',h10',h11'] at hminor
  norm_num at hminor

end
end LTIntRelease.LTInt.P03
