/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.CausalPredictionCore

namespace LTIntRelease.Literature.CausalPrediction.Resources
open scoped BigOperators
open Classical
noncomputable section

-- All bounds use the explicit l1 norm; matrix bound is the sum of entry magnitudes.
def mag (x : Vec2) : ℝ := |x.1| + |x.2|
def sub (x y : Vec2) : Vec2 := (x.1-y.1,x.2-y.2)
def delta (x y : Vec2) : ℝ := mag (sub x y)
def matMag (A : Mat2) : ℝ := mag A.1 + mag A.2

theorem mag_nonneg (x : Vec2) : 0 ≤ mag x := by
  unfold mag
  positivity

theorem matMag_nonneg (A : Mat2) : 0 ≤ matMag A := by
  unfold matMag
  exact add_nonneg (mag_nonneg _) (mag_nonneg _)

theorem delta_nonneg (x y : Vec2) : 0 ≤ delta x y := mag_nonneg _

theorem mag_zero : mag (0,0) = 0 := by simp [mag]

theorem delta_self (x : Vec2) : delta x x = 0 := by simp [delta,sub,mag]

theorem mag_fst (x : Vec2) : |x.1| ≤ mag x := by
  unfold mag
  linarith [abs_nonneg x.2]

theorem mag_snd (x : Vec2) : |x.2| ≤ mag x := by
  unfold mag
  linarith [abs_nonneg x.1]

theorem mag_add_le (x y : Vec2) : mag (add x y) ≤ mag x + mag y := by
  simp only [mag,add,Prod.fst,Prod.snd]
  linarith [abs_add_le x.1 y.1,abs_add_le x.2 y.2]

theorem mag_sub_le (x y : Vec2) : delta x y ≤ mag x + mag y := by
  simp only [delta,mag,sub,Prod.fst,Prod.snd]
  have h₁ : |x.1-y.1| ≤ |x.1|+|y.1| := by
    simpa [sub_eq_add_neg] using abs_add_le x.1 (-y.1)
  have h₂ : |x.2-y.2| ≤ |x.2|+|y.2| := by
    simpa [sub_eq_add_neg] using abs_add_le x.2 (-y.2)
  linarith

theorem mag_smul (a : ℝ) (x : Vec2) : mag (smul a x) = |a| * mag x := by
  simp only [mag,smul,Prod.fst,Prod.snd,abs_mul]
  ring

theorem sub_add_pair (x y u v : Vec2) :
    sub (add x y) (add u v) = add (sub x u) (sub y v) := by
  apply Prod.ext <;> simp [sub,add] <;> ring

theorem sub_smul_same (a b : ℝ) (x : Vec2) :
    sub (smul a x) (smul b x) = smul (a-b) x := by
  apply Prod.ext <;> simp [sub,smul] <;> ring

theorem dot_bound (x y : Vec2) : |dot x y| ≤ mag x * mag y := by
  calc
    |dot x y| ≤ |x.1*y.1| + |x.2*y.2| := abs_add_le _ _
    _ ≤ mag x * mag y := by
      simp only [abs_mul,mag]
      nlinarith [mul_nonneg (abs_nonneg x.1) (abs_nonneg y.2),
        mul_nonneg (abs_nonneg x.2) (abs_nonneg y.1)]

theorem dot_sub_left (x y z : Vec2) :
    dot x z-dot y z = dot (sub x y) z := by
  simp [dot,sub]
  ring

theorem dot_sub_right (x y z : Vec2) :
    dot x y-dot x z = dot x (sub y z) := by
  simp [dot,sub]
  ring

theorem dot_delta_bound (x u y v : Vec2) :
    |dot x y-dot u v| ≤ delta x u*mag y+mag u*delta y v := by
  have he : dot x y-dot u v = dot (sub x u) y+dot u (sub y v) := by
    simp [dot,sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (dot_bound _ _) (dot_bound _ _))

theorem mv_bound (A : Mat2) (x : Vec2) : mag (mv A x) ≤ matMag A * mag x := by
  unfold mag mv matMag
  have h₁ := dot_bound A.1 x
  have h₂ := dot_bound A.2 x
  change |dot A.1 x|+|dot A.2 x| ≤ (mag A.1+mag A.2)*mag x
  rw [add_mul]
  exact add_le_add h₁ h₂

theorem mv_sub (A : Mat2) (x y : Vec2) :
    sub (mv A x) (mv A y) = mv A (sub x y) := by
  apply Prod.ext <;> simp [sub,mv,dot] <;> ring

theorem mv_delta_bound (A : Mat2) (x y : Vec2) :
    delta (mv A x) (mv A y) ≤ matMag A * delta x y := by
  unfold delta
  rw [mv_sub]
  exact mv_bound _ _

def vsum {I : Type*} (s : Finset I) (f : I → Vec2) : Vec2 :=
  (∑ j ∈ s, (f j).1, ∑ j ∈ s, (f j).2)

theorem vsum_mag_le {I : Type*} (s : Finset I) (f : I → Vec2) :
    mag (vsum s f) ≤ ∑ j ∈ s, mag (f j) := by
  simp only [mag,vsum,Prod.fst,Prod.snd,Finset.sum_add_distrib]
  exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)

theorem vsum_sub {I : Type*} (s : Finset I) (f g : I → Vec2) :
    sub (vsum s f) (vsum s g) = vsum s (fun j => sub (f j) (g j)) := by
  apply Prod.ext <;> simp [vsum,sub,Finset.sum_sub_distrib]

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left _ _

theorem relu_abs_le (x : ℝ) : |relu x| ≤ |x| := by
  rw [abs_of_nonneg (relu_nonneg x)]
  unfold relu
  exact max_le (abs_nonneg _) (le_abs_self _)

theorem relu_lipschitz (x y : ℝ) : |relu x-relu y| ≤ |x-y| := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp [relu,max_eq_right hx,max_eq_right hy]
    · have hy' : y ≤ 0 := le_of_not_ge hy
      rw [relu,relu,max_eq_right hx,max_eq_left hy']
      rw [sub_zero,abs_of_nonneg hx,abs_of_nonneg (by linarith : 0 ≤ x-y)]
      linarith
  · have hx' : x ≤ 0 := le_of_not_ge hx
    by_cases hy : 0 ≤ y
    · rw [relu,relu,max_eq_left hx',max_eq_right hy]
      rw [zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith
    · have hy' : y ≤ 0 := le_of_not_ge hy
      simp [relu,max_eq_left hx',max_eq_left hy']

def ffLip (F : FF) : ℝ := 1+∑ r : Fin 3, mag (F.W r)*mag (F.U r)
def ffBias (F : FF) : ℝ := ∑ r : Fin 3, mag (F.W r)*|F.b r|

theorem ffLip_nonneg (F : FF) : 0 ≤ ffLip F := by
  unfold ffLip
  exact add_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (mag_nonneg _) (mag_nonneg _)))

theorem ffBias_nonneg (F : FF) : 0 ≤ ffBias F :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (mag_nonneg _) (abs_nonneg _))

theorem ff_as_sum (F : FF) (x : Vec2) :
    ffEval F x = add x (vsum Finset.univ
      (fun r : Fin 3 => smul (relu (dot (F.U r) x+F.b r)) (F.W r))) := by
  unfold ffEval
  congr 1
  apply Prod.ext <;> simp only [vsum,smul,Prod.fst,Prod.snd] <;>
    apply Finset.sum_congr rfl <;> intro r _ <;> ring

theorem ff_bound (F : FF) (x : Vec2) (R : ℝ) (hR : 0 ≤ R)
    (hx : mag x ≤ R) : mag (ffEval F x) ≤ ffLip F*R+ffBias F := by
  rw [ff_as_sum]
  calc
    mag (add x (vsum Finset.univ
      (fun r : Fin 3 => smul (relu (dot (F.U r) x+F.b r)) (F.W r)))) ≤
      mag x+∑ r : Fin 3, mag (smul (relu (dot (F.U r) x+F.b r)) (F.W r)) :=
      (mag_add_le _ _).trans (add_le_add_left (vsum_mag_le _ _) _)
    _ ≤ R+∑ r : Fin 3, mag (F.W r)*(mag (F.U r)*R+|F.b r|) := by
      apply add_le_add hx
      apply Finset.sum_le_sum
      intro r _
      rw [mag_smul]
      have h : |relu (dot (F.U r) x+F.b r)| ≤
          mag (F.U r)*R+|F.b r| :=
        (relu_abs_le _).trans ((abs_add_le _ _).trans
          (add_le_add_right ((dot_bound _ _).trans
            (mul_le_mul_of_nonneg_left hx (mag_nonneg _))) _))
      calc
        _ ≤ (mag (F.U r)*R+|F.b r|)*mag (F.W r) :=
          mul_le_mul_of_nonneg_right h (mag_nonneg _)
        _ = _ := by ring
    _ = ffLip F*R+ffBias F := by
      unfold ffLip ffBias
      rw [add_mul,one_mul,Finset.sum_mul,add_assoc,← Finset.sum_add_distrib]
      apply congrArg (fun t : ℝ => R + t)
      apply Finset.sum_congr rfl
      intro r _
      ring

theorem ff_delta (F : FF) (x y : Vec2) :
    delta (ffEval F x) (ffEval F y) ≤ ffLip F*delta x y := by
  unfold delta
  rw [ff_as_sum,ff_as_sum,sub_add_pair,vsum_sub]
  calc
    mag (add (sub x y) (vsum Finset.univ (fun r : Fin 3 =>
        sub (smul (relu (dot (F.U r) x+F.b r)) (F.W r))
          (smul (relu (dot (F.U r) y+F.b r)) (F.W r))))) ≤
      mag (sub x y)+∑ r : Fin 3,
        mag (sub (smul (relu (dot (F.U r) x+F.b r)) (F.W r))
          (smul (relu (dot (F.U r) y+F.b r)) (F.W r))) :=
      (mag_add_le _ _).trans (add_le_add_left (vsum_mag_le _ _) _)
    _ ≤ mag (sub x y)+∑ r : Fin 3, mag (F.W r)*mag (F.U r)*mag (sub x y) := by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro r _
      rw [sub_smul_same,mag_smul]
      -- Keep the multiplication order explicit rather than change the statement.
      have he : dot (F.U r) x+F.b r-(dot (F.U r) y+F.b r) =
          dot (F.U r) (sub x y) := by rw [← dot_sub_right]; ring
      have hd : |dot (F.U r) x+F.b r-(dot (F.U r) y+F.b r)| ≤
          mag (F.U r)*mag (sub x y) := by rw [he]; exact dot_bound _ _
      have h := (relu_lipschitz (dot (F.U r) x+F.b r)
        (dot (F.U r) y+F.b r)).trans hd
      exact (mul_le_mul_of_nonneg_right h (mag_nonneg (F.W r))).trans
        (le_of_eq (by ring))
    _ = ffLip F*mag (sub x y) := by
      unfold ffLip
      rw [add_mul,one_mul,Finset.sum_mul]

-- Model parameters have finite shape; periodic position table is repeated
-- deterministically and does not store an advice sequence for arbitrary i.
structure ResourceModel (v r : ℕ) where
  token : Word v → Vec2
  position : Fin (r+1) → Vec2
  blocks : List Block
  head : Word v → Vec2

def positionAt {v r : ℕ} (M : ResourceModel v r) (i : ℕ) : Vec2 :=
  M.position ⟨i%(r+1),Nat.mod_lt _ (by omega)⟩

def inputAt {v r : ℕ} (M : ResourceModel v r) (s : ℕ → Word v) : State :=
  fun i => add (M.token (s i)) (positionAt M i)

def logitAt {v r : ℕ} (M : ResourceModel v r) (s : ℕ → Word v)
    (i : ℕ) (a : Word v) : ℝ :=
  dot (M.head a) (run M.blocks (inputAt M s) i)

def prefixLogits {v r : ℕ} (M : ResourceModel v r) (p : List (Word v)) (a : Word v) : ℝ :=
  logitAt M (tok p) (lastIndex p) a

def resourceSlots {v r : ℕ} (M : ResourceModel v r) : ℕ :=
  31*M.blocks.length+4*(v+1)+2*(r+1)

theorem resource_prefix_noninterference {v r : ℕ} (M : ResourceModel v r)
    (s t : ℕ → Word v) (i : ℕ) (h : ∀ j ≤ i, s j=t j) (a : Word v) :
    logitAt M s i a=logitAt M t i a := by
  unfold logitAt
  have hinput : Agree (inputAt M s) (inputAt M t) i := by
    intro j hj
    simp [inputAt,h j hj]
  rw [run_prefix M.blocks _ _ i hinput i le_rfl]

def inputBound {v r : ℕ} (M : ResourceModel v r) : ℝ :=
  (∑ a : Word v, mag (M.token a)) + ∑ j : Fin (r+1), mag (M.position j)

theorem inputBound_nonneg {v r : ℕ} (M : ResourceModel v r) : 0 ≤ inputBound M := by
  unfold inputBound
  exact add_nonneg (Finset.sum_nonneg (fun _ _ => mag_nonneg _))
    (Finset.sum_nonneg (fun _ _ => mag_nonneg _))

theorem input_bound {v r : ℕ} (M : ResourceModel v r) (s : ℕ → Word v) (i : ℕ) :
    mag (inputAt M s i) ≤ inputBound M := by
  unfold inputAt inputBound positionAt
  refine (mag_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (fun _ _ => mag_nonneg _) (Finset.mem_univ (s i))
  · exact Finset.single_le_sum (fun _ _ => mag_nonneg _)
      (Finset.mem_univ (⟨i%(r+1),Nat.mod_lt _ (by omega)⟩ : Fin (r+1)))

end
end LTIntRelease.Literature.CausalPrediction.Resources
