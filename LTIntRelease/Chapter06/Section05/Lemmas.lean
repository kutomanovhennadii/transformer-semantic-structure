/- Auxiliary lemmas for Section 6.5 of the paper. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section05.Definitions
import LTIntRelease.Chapter06.Section04.Lemmas.Contrasts

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Option S₀ → X → C → E)

theorem rho_nonneg (t : Option S₀) : 0 ≤ D.rho W t := D.tnorm_nonneg _

theorem rho_le_max (t : Option S₀) : D.rho W t ≤ D.rhoMax W :=
  le_ciSup (Set.finite_range (D.rho W)).bddAbove t

/-- The deviation of the recipient class means from the response to the record. -/
def dev (t : Option S₀) (s' : S₀) : C → E :=
  D.PC fun c => D.recipientMean W t s' c - D.valueResponse W t c

theorem Q_response (t : Option S₀) : D.Q (W t) = fun x => D.dev W t (D.S x) := by
  funext x c
  exact D.Q_row (W t) x c

/-- The second expression of Definition 617. -/
theorem rho_sq (t : Option S₀) :
    D.rho W t ^ 2 = ∑ s', D.mass s' * D.cnorm (D.dev W t s') ^ 2 := by
  unfold rho
  rw [Q_response]
  exact D.tnorm_sq_class (D.dev W t)

theorem dev_sum (t : Option S₀) (c : C) : ∑ s', D.mass s' • D.dev W t s' c = 0 := by
  have h1 : ∀ s', D.dev W t s' c =
      D.PC (fun c => D.recipientMean W t s' c) c - D.PC (fun c => D.valueResponse W t c) c :=
    fun s' => D.PC_sub _ _ c
  simp only [h1, smul_sub, sum_sub_distrib]
  rw [← sum_smul, D.mass_sum, one_smul, sub_eq_zero]
  have h2 : ∀ s', D.PC (fun c => D.recipientMean W t s' c) c =
      D.classMean (fun y => D.PC (W t y) c) s' := fun s' => (D.PC_classMean (W t) s' c).symm
  simp only [h2]
  rw [← D.mean_eq_classes]
  exact D.PC_mean (W t) c

/-- The deviation of one class through the repeated recognition. -/
theorem dev_diagonal (s : S₀) :
    D.mass s * D.cnorm (D.dev W (some s) s) ^ 2 ≤ (1 - D.mass s) * D.rho W (some s) ^ 2 := by
  rw [rho_sq, cnorm_sq]
  have h1 : ∀ c, D.mass s * ‖D.dev W (some s) s c‖ ^ 2 ≤
      (1 - D.mass s) * ∑ k, D.mass k * ‖D.dev W (some s) k c‖ ^ 2 := fun c =>
    centered_value_le D.mass (fun k => (D.mass_pos k).le) D.mass_sum (fun k => D.dev W (some s) k c)
      (D.dev_sum W (some s) c) s
  have h2 : ∑ k, D.mass k * D.cnorm (D.dev W (some s) k) ^ 2 =
      ∑ c, D.ν c * ∑ k, D.mass k * ‖D.dev W (some s) k c‖ ^ 2 := by
    simp only [cnorm_sq, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
  rw [h2, mul_sum, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h3 := mul_le_mul_of_nonneg_left (h1 c) (D.ν_pos c).le
  linarith

theorem dev_diagonal_le (s : S₀) : D.cnorm (D.dev W (some s) s) ≤
    Real.sqrt ((1 - D.mass s) / D.mass s) * D.rho W (some s) := by
  have hm := D.mass_pos s
  have h1 : 0 ≤ (1 - D.mass s) / D.mass s := div_nonneg (sub_nonneg.2 (D.mass_le_one s)) hm.le
  refine price_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) (D.rho_nonneg W _)) ?_
  rw [mul_pow, Real.sq_sqrt h1, div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
  exact D.dev_diagonal W s

/-- The norm of the table of the diagonal deviations. -/
theorem dev_table_le : D.tnorm (fun x => D.dev W (some (D.S x)) (D.S x)) ≤ D.rhoHat W := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [D.tnorm_sq_class fun s => D.dev W (some s) s]
  exact sum_le_sum fun s _ => D.dev_diagonal W s

/-- Item 1 of Theorem 621. -/
theorem natural_sub_value :
    D.tnorm (D.Q (D.natural W) - D.Q (D.valueTable W)) ≤ D.rhoHat W := by
  have h1 : D.Q (D.natural W) - D.Q (D.valueTable W) =
      D.project .U (fun x => D.dev W (some (D.S x)) (D.S x)) := by
    have h2 : D.Q (D.natural W) - D.Q (D.valueTable W) = D.Q (D.natural W - D.valueTable W) :=
      (D.project_sub .Q _ _).symm
    rw [h2]
    funext x c
    show D.PU (fun y => D.PC ((D.natural W - D.valueTable W) y) c) x =
      D.PU (fun y => D.dev W (some (D.S y)) (D.S y) c) x
    refine congrFun (D.PU_congr fun s => ?_) x
    rw [D.classMean_class fun s => D.dev W (some s) s c, D.PC_classMean]
    unfold dev
    congr 1
    funext c
    show D.classMean (fun y => D.natural W y c - D.valueTable W y c) s = _
    have h3 : D.classMean (fun y => D.valueTable W y c) s = D.valueResponse W (some s) c :=
      D.classMean_class (fun s => D.valueResponse W (some s) c) s
    rw [D.classMean_sub, h3]
    congr 1
    refine D.classMean_congr fun y hy => ?_
    show W (some (D.S y)) y c = W (some s) y c
    rw [hy]
  rw [h1]
  exact (D.tnorm_projectU_le _).trans (D.dev_table_le W)

/-- The error of the class means of the natural table. -/
theorem mean_error_le (f : S₀ → C → E) :
    D.tnorm (fun x => D.PC fun c => D.recipientMean W (some (D.S x)) (D.S x) c - f (D.S x) c) ≤
      D.tnorm (D.natural W - D.target f) := by
  have h1 : (fun x => D.PC fun c => D.recipientMean W (some (D.S x)) (D.S x) c - f (D.S x) c) =
      D.project .C (fun x c =>
        D.classMean (fun y => (D.natural W - D.target f) y c) (D.S x)) := by
    funext x
    show (D.PC fun c => D.recipientMean W (some (D.S x)) (D.S x) c - f (D.S x) c) =
      D.PC fun c => D.classMean (fun y => (D.natural W - D.target f) y c) (D.S x)
    refine congrArg D.PC (funext fun c => ?_)
    show _ = D.classMean (fun y => D.natural W y c - f (D.S y) c) (D.S x)
    rw [D.classMean_sub, D.classMean_class fun s => f s c]
    congr 1
    refine D.classMean_congr fun y hy => ?_
    show W (some (D.S x)) y c = W (some (D.S y)) y c
    rw [hy]
  rw [h1]
  exact (D.tnorm_projectC_le _).trans (D.tnorm_classMean_le _)

/-- The error of the response to the record. -/
def valueDev (f : S₀ → C → E) (s : S₀) : C → E :=
  D.PC fun c => D.valueResponse W (some s) c - f s c

theorem valueDev_eq (f : S₀ → C → E) (s s' : S₀) (c : C) :
    (D.PC fun c => D.recipientMean W (some s) s' c - f s c) c =
      D.dev W (some s) s' c + D.valueDev W f s c := by
  unfold valueDev dev
  rw [PC_sub, PC_sub, PC_sub]
  abel

theorem valueDev_le (f : S₀ → C → E) (s : S₀) : D.cnorm (D.valueDev W f s) ≤ D.meanError W f s := by
  have h1 : D.valueDev W f s = fun c =>
      (D.PC fun c => D.recipientMean W (some s) s c - f s c) c + -D.dev W (some s) s c := by
    funext c
    rw [valueDev_eq]
    abel
  rw [h1]
  refine (D.cnorm_add_le _ _).trans ?_
  rw [cnorm_neg]
  have h2 := D.dev_diagonal_le W s
  unfold meanError
  linarith

/-- Item 3 of Theorem 621. -/
theorem value_error_le (f : S₀ → C → E) :
    Real.sqrt (∑ s, D.mass s * D.cnorm (D.valueDev W f s) ^ 2) ≤
      D.rhoHat W + D.tnorm (D.natural W - D.target f) := by
  rw [← D.tnorm_sq_class (D.valueDev W f), Real.sqrt_sq (D.tnorm_nonneg _)]
  have h1 : (fun x => D.valueDev W f (D.S x)) =
      (fun x => D.PC fun c => D.recipientMean W (some (D.S x)) (D.S x) c - f (D.S x) c) -
        fun x => D.dev W (some (D.S x)) (D.S x) := by
    funext x c
    show D.valueDev W f (D.S x) c =
      (D.PC fun c => D.recipientMean W (some (D.S x)) (D.S x) c - f (D.S x) c) c -
        D.dev W (some (D.S x)) (D.S x) c
    rw [valueDev_eq]
    abel
  rw [h1]
  refine (D.tnorm_sub_le _ _).trans ?_
  have h2 := D.dev_table_le W
  have h3 := D.mean_error_le W f
  linarith

/-- The decomposition of the substitution error into the variance and the bias. -/
theorem swap_sq (f : S₀ → C → E) : D.swapError W f ^ 2 =
    ∑ s, D.mass s * D.rho W (some s) ^ 2 + ∑ s, D.mass s * D.cnorm (D.valueDev W f s) ^ 2 := by
  unfold swapError
  rw [Real.sq_sqrt (sum_nonneg fun s _ => sum_nonneg fun s' _ =>
    mul_nonneg (mul_nonneg (D.mass_pos s).le (D.mass_pos s').le) (sq_nonneg _)), ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h1 : ∀ s', D.mass s * D.mass s' *
      D.cnorm (D.PC fun c => D.recipientMean W (some s) s' c - f s c) ^ 2 = D.mass s *
        ∑ c, D.ν c * (D.mass s' * ‖D.dev W (some s) s' c + D.valueDev W f s c‖ ^ 2) := by
    intro s'
    rw [cnorm_sq, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [valueDev_eq]
    ring
  simp only [h1]
  rw [← mul_sum, sum_comm, ← mul_add]
  congr 1
  have h2 : ∀ c, ∑ s', D.ν c * (D.mass s' * ‖D.dev W (some s) s' c + D.valueDev W f s c‖ ^ 2) =
      ∑ s', D.ν c * (D.mass s' * ‖D.dev W (some s) s' c‖ ^ 2) + D.ν c * ‖D.valueDev W f s c‖ ^ 2 := by
    intro c
    rw [← mul_sum, variance_and_bias D.mass D.mass_sum _ (D.dev_sum W (some s) c), mul_add, mul_sum]
  simp only [h2]
  rw [sum_add_distrib, rho_sq, cnorm_sq, sum_comm]
  congr 1
  refine sum_congr rfl fun s' _ => ?_
  rw [cnorm_sq, mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem participation_ge (ha : 0 < D.size W) : D.size W - D.rho W none ≤ D.participation W :=
  D.direction_ge ha (D.Q (W none))

theorem value_participation (ha : 0 < D.size W) :
    D.valueParticipation W ≤ D.valueSize W ∧ D.size W - D.rhoHat W ≤ D.valueParticipation W := by
  refine ⟨D.direction_le ha _, ?_⟩
  have h1 := D.direction_ge ha (D.Q (D.natural W) - D.Q (D.valueTable W))
  rw [sub_sub_cancel] at h1
  have h2 := D.natural_sub_value W
  exact (sub_le_sub_left h2 _).trans h1

theorem size_ge_target (f : S₀ → C → E) :
    D.tnorm (D.Q (D.target f)) - D.tnorm (D.natural W - D.target f) ≤ D.size W :=
  D.size_ge (D.natural W) (D.target f)

end Contrasts

/-! ### Groups of ports -/

/-- The reading of one coordinate of a joint value. -/
def groupCoord {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (i : ι) : PiLp 2 V →ₗ[ℝ] V i where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The squared size of the joint table of a group is the sum over its ports. -/
theorem Contrasts.group_size {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    (D : Contrasts X C S₀) {ι : Type} [Fintype ι] {V : ι → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (Z : X → C → PiLp 2 V) :
    D.tnorm (D.Q Z) ^ 2 = ∑ i, D.tnorm (D.Q fun x c => Z x c i) ^ 2 := by
  have h1 : ∀ i x c, D.Q Z x c i = D.Q (fun x c => Z x c i) x c := fun i x c =>
    (D.project_map .Q (groupCoord i) Z x c).symm
  have h2 : ∀ x c, D.μ x * D.ν c * ‖D.Q Z x c‖ ^ 2 =
      ∑ i, D.μ x * D.ν c * ‖D.Q (fun x c => Z x c i) x c‖ ^ 2 := by
    intro x c
    rw [PiLp.norm_sq_eq_of_L2, mul_sum]
    exact sum_congr rfl fun i _ => by rw [h1]
  simp only [D.tnorm_sq]
  rw [sum_congr rfl fun x _ => sum_congr rfl fun c _ => h2 x c]
  exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm

end
end LTIntRelease.LTInt.Ch6
