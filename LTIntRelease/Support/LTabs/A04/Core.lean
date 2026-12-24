/- Shared formal support for the paper results.
In the paper: Sections 1.2, 1.4.
Related paper statements: Definition 13, Proposition 16, Theorem 56. -/
import LTIntRelease.Support.LTabs.A01
import LTIntRelease.Support.LTabs.A03.Margin

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2);
   Proposition 16 "Measure representation" (Section 1.2). -/
def mass (J : Finset I) (w : I → ℝ) : ℝ := ∑ j ∈ J, w j
/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2);
   Proposition 16 "Measure representation" (Section 1.2). -/
def weight (J : Finset I) (w : I → ℝ) (j : I) : ℝ := w j / mass J w
def logits (w : I → ℝ) : I → ℝ := fun j => Real.log (w j)
/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
def soft (J : Finset I) (u : I → ℝ) : I → ℝ := weight J (fun j => Real.exp (u j))
/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
def avg (J : Finset I) (a : I → ℝ) (v : I → F) : F := ∑ j ∈ J, a j • v j
/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
def kernel (J : Finset I) (w : I → ℝ) (v : I → F) : F := avg J (weight J w) v
def attend (J : Finset I) (u : I → ℝ) (v : I → F) : F := avg J (soft J u) v

/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
def ProbRow (J : Finset I) (a : I → ℝ) : Prop :=
  (∀ j ∈ J, 0 ≤ a j) ∧ mass J a = 1

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
def zeroWeight (J : Finset I) (w : I → ℝ) (j : I) : ℝ :=
  if j ∈ J then weight J w j else 0

theorem mass_pos (J : Finset I) (hJ : J.Nonempty) (w : I → ℝ)
    (hw : ∀ j ∈ J, 0 < w j) : 0 < mass J w := Finset.sum_pos hw hJ

theorem weight_pos (J : Finset I) (hJ : J.Nonempty) (w : I → ℝ)
    (hw : ∀ j ∈ J, 0 < w j) (j : I) (hj : j ∈ J) :
    0 < weight J w j := div_pos (hw j hj) (mass_pos J hJ w hw)

theorem weight_mass (J : Finset I) (w : I → ℝ) (hw : mass J w ≠ 0) :
    mass J (weight J w) = 1 := by
  unfold weight mass at *
  rw [← Finset.sum_div, div_self hw]

/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
theorem weight_prob (J : Finset I) (hJ : J.Nonempty) (w : I → ℝ)
    (hw : ∀ j ∈ J, 0 < w j) : ProbRow J (weight J w) := by
  exact ⟨fun j hj => (weight_pos J hJ w hw j hj).le,
    weight_mass J w (mass_pos J hJ w hw).ne'⟩

/- Paper: Definition 13 "Normalization and aggregation of attention" (Section 1.2). -/
theorem soft_prob (J : Finset I) (hJ : J.Nonempty) (u : I → ℝ) :
    ProbRow J (soft J u) :=
  weight_prob J hJ _ (fun _ _ => Real.exp_pos _)

theorem soft_pos (J : Finset I) (hJ : J.Nonempty) (u : I → ℝ) (j : I)
    (hj : j ∈ J) : 0 < soft J u j :=
  weight_pos J hJ _ (fun _ _ => Real.exp_pos _) j hj

theorem soft_log (J : Finset I) (w : I → ℝ)
    (hw : ∀ j ∈ J, 0 < w j) (j : I) (hj : j ∈ J) :
    soft J (logits w) j = weight J w j := by
  unfold soft logits weight mass
  beta_reduce
  rw [Real.exp_log (hw j hj)]
  congr 1
  exact Finset.sum_congr rfl (fun k hk => Real.exp_log (hw k hk))

/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
theorem weight_scale (J : Finset I) (w : I → ℝ) (c : ℝ)
    (hc : 0 < c) (hw : mass J w ≠ 0) (j : I) :
    weight J (fun k => c * w k) j = weight J w j := by
  unfold weight mass at *
  rw [← Finset.mul_sum]
  field_simp [hc.ne', hw]
  ring

theorem soft_shift (J : Finset I) (hJ : J.Nonempty) (u : I → ℝ)
    (c : ℝ) (j : I) : soft J (fun k => u k + c) j = soft J u j := by
  unfold soft
  have h : (fun k => Real.exp (u k+c)) = fun k => Real.exp c * Real.exp (u k) := by
    funext k; rw [Real.exp_add, mul_comm]
  rw [h, weight_scale J _ _ (Real.exp_pos c)
    (mass_pos J hJ _ (fun _ _ => Real.exp_pos _)).ne']

theorem singleton_weight (j : I) (w : I → ℝ) (hw : w j ≠ 0) :
    weight {j} w j = 1 := by simp [weight, mass, hw]

theorem avg_const (J : Finset I) (a : I → ℝ) (ha : mass J a = 1) (v : F) :
    avg J a (fun _ => v) = v := by
  unfold avg
  rw [← Finset.sum_smul, ← mass, ha, one_smul]

theorem avg_congr (J : Finset I) (a b : I → ℝ) (v z : I → F)
    (ha : ∀ j ∈ J, a j = b j) (hv : ∀ j ∈ J, v j = z j) :
    avg J a v = avg J b z := by
  exact Finset.sum_congr rfl (fun j hj => by rw [ha j hj, hv j hj])

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem avg_sub (J : Finset I) (a b : I → ℝ) (v z : I → F) :
    avg J b z - avg J a v =
      avg J a (fun j => z j-v j) + avg J (fun j => b j-a j) v +
      avg J (fun j => b j-a j) (fun j => z j-v j) := by
  unfold avg
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem avg_sub_left (J : Finset I) (a b : I → ℝ) (v z : I → F) :
    avg J b z - avg J a v =
      avg J b (fun j => z j-v j) + avg J (fun j => b j-a j) v := by
  unfold avg
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem avg_sub_right (J : Finset I) (a b : I → ℝ) (v z : I → F) :
    avg J b z - avg J a v =
      avg J a (fun j => z j-v j) + avg J (fun j => b j-a j) z := by
  unfold avg
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem center_zero (J : Finset I) (b : I → ℝ) (v : I → F)
    (h : mass J b = 0) (c : F) :
    avg J b (fun j => v j-c) = avg J b v := by
  unfold avg
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, ← mass, h, zero_smul, sub_zero]

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem extend_row (J K : Finset I) (h : J ⊆ K) (w : I → ℝ) (v : I → F) :
    avg K (zeroWeight J w) v = kernel J w v := by
  unfold avg kernel zeroWeight
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
  · intro j hj hj'
    simp [hj']

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem union_difference (J K : Finset I) (w z : I → ℝ) (v v' : I → F) :
    kernel K z v' - kernel J w v =
      avg (J ∪ K) (zeroWeight J w) (fun j => v' j-v j) +
      avg (J ∪ K) (fun j => zeroWeight K z j-zeroWeight J w j) v +
      avg (J ∪ K) (fun j => zeroWeight K z j-zeroWeight J w j)
        (fun j => v' j-v j) := by
  rw [← extend_row K (J ∪ K) Finset.subset_union_right z v',
      ← extend_row J (J ∪ K) Finset.subset_union_left w v]
  exact avg_sub _ _ _ _ _

/-- Causal contract for whole families is A01.DependsOnOn; this local
    lemma is its exact interface equality, not an assumption on future inputs. -/
theorem kernel_congr (J : Finset I) (w z : I → ℝ) (v v' : I → F)
    (hw : ∀ j ∈ J, w j=z j) (hv : ∀ j ∈ J, v j=v' j) :
    kernel J w v=kernel J z v' := by
  have hd : mass J w=mass J z := Finset.sum_congr rfl hw
  apply avg_congr
  · intro j hj; simp only [weight, hw j hj, hd]
  · exact hv

end
end LTIntRelease.LTabs.A04
