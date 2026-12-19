/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernLocalMaps
import LTIntRelease.Support.Literature.ModernCausalSemantics

namespace LTIntRelease.Literature.ModernCausal.DenseHeads
open scoped BigOperators
open Classical LocalMaps HeadKernel
noncomputable section

abbrev V (d : ℕ) := Fin d→ℝ
abbrev State (d : ℕ) := ℕ→V d

structure PositionOp (d : ℕ) where
  matrix : ℕ→Fin d→Fin d→ℝ
  bound : ℝ
  bound_nonneg : 0≤bound
  bounded : ∀ i a b,|matrix i a b|≤bound

def posEval {d : ℕ} (P : PositionOp d) (i : ℕ) (x : V d) : V d :=
  fun a=>∑ b,P.matrix i a b*x b

theorem pos_bound {d : ℕ} (P : PositionOp d) (i : ℕ) (x : V d)
    (R : ℝ) (hR:0≤R) (hx:Cube R x) :
    Cube ((d:ℝ)*P.bound*R) (posEval P i x) := by
  intro a
  unfold posEval
  calc
    _ ≤ ∑ b,|P.matrix i a b*x b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d,P.bound*R := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul (P.bounded i a b) (hx b) (abs_nonneg _) P.bound_nonneg
    _ = _ := by simp; ring

theorem pos_delta_coord {d : ℕ} (P : PositionOp d) (i : ℕ) (x y : V d)
    (a : Fin d) :
    |posEval P i x a-posEval P i y a|≤P.bound*l1Delta x y := by
  unfold posEval l1Delta
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (P.bounded i a b) (abs_nonneg _)

-- Fixed pairwise partial RoPE. Unpaired or inactive coordinates are identity.
-- Each pair uses a common angle omega(pair)*position. No period postulated.
def activePair (d : ℕ) (active : ℕ→Bool) (k : ℕ) : Prop :=
  active (k/2)=true ∧ 2*(k/2)+1<d

def ropeEntry (d : ℕ) (active : ℕ→Bool) (ω : ℕ→ℝ)
    (n : ℕ) (a b : Fin d) : ℝ :=
  if activePair d active a.val then
    if a=b then Real.cos (ω (a.val/2)*(n:ℝ))
    else if a.val/2=b.val/2 then
      if a.val%2=0 then -Real.sin (ω (a.val/2)*(n:ℝ))
      else Real.sin (ω (a.val/2)*(n:ℝ))
    else 0
  else if a=b then 1 else 0

theorem rope_entry_bound (d : ℕ) (active : ℕ→Bool) (ω : ℕ→ℝ)
    (n : ℕ) (a b : Fin d) : |ropeEntry d active ω n a b|≤1 := by
  unfold ropeEntry
  split
  · split
    · exact Real.abs_cos_le_one _
    · split
      · split
        · rw [abs_neg]; exact Real.abs_sin_le_one _
        · exact Real.abs_sin_le_one _
      · norm_num
  · split <;> norm_num

def rope (d : ℕ) (active : ℕ→Bool) (ω : ℕ→ℝ) : PositionOp d :=
  ⟨ropeEntry d active ω,1,zero_le_one,rope_entry_bound d active ω⟩

def posIdentity (d : ℕ) : PositionOp d :=
  ⟨fun _ a b=>if a=b then 1 else 0,1,zero_le_one,by intro i a b; dsimp only; split <;> norm_num⟩

theorem rope_zero (d : ℕ) (active : ℕ→Bool) (ω : ℕ→ℝ) (a b : Fin d) :
    (rope d active ω).matrix 0 a b=(if a=b then 1 else 0) := by
  unfold rope ropeEntry
  simp only [Nat.cast_zero,mul_zero,Real.cos_zero,Real.sin_zero,neg_zero]
  split
  · split
    · simp_all
    · simp_all
  · rfl

theorem rope_eval_zero {d : ℕ} (active : ℕ→Bool) (ω : ℕ→ℝ) (x : V d) :
    posEval (rope d active ω) 0 x=x := by
  funext a
  unfold posEval
  simp_rw [rope_zero]
  simp [ite_mul]

structure ScoreBias where
  eval : ℕ→ℕ→ℝ
  bound : ℝ
  bound_nonneg : 0≤bound
  bounded : ∀ i j,|eval i j|≤bound

def zeroBias : ScoreBias := ⟨fun _ _=>0,0,le_rfl,by intros; simp⟩

-- A head has its own Q/K and value dimensions. GQA/MQA reuse the K,V
-- fields across heads. Its output projection is applied to the averaged V.
structure Head (d : ℕ) where
  qdim : ℕ
  qdim_pos : 0<qdim
  vdim : ℕ
  (query key : LocalMap (Fin d) (Fin qdim))
  value : LocalMap (Fin d) (Fin vdim)
  (qpos kpos : PositionOp qdim)
  bias : ScoreBias
  out : LocalMap (Fin vdim) (Fin d)

def scoreScale {d : ℕ} (h : Head d) : ℝ := 1/Real.sqrt (h.qdim:ℝ)
def qvec {d : ℕ} (h : Head d) (i : ℕ) (x : V d) : V h.qdim :=
  posEval h.qpos i (evalMap h.query x)
def kvec {d : ℕ} (h : Head d) (j : ℕ) (x : V d) : V h.qdim :=
  posEval h.kpos j (evalMap h.key x)
def score {d : ℕ} (h : Head d) (i j : ℕ) (x y : V d) : ℝ :=
  scoreScale h*(∑ c,qvec h i x c*kvec h j y c)+h.bias.eval i j

def qRadius {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  (h.qdim:ℝ)*h.qpos.bound*mapRadius h.query R
def kRadius {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  (h.qdim:ℝ)*h.kpos.bound*mapRadius h.key R
def qLip {d : ℕ} (h : Head d) (R : ℝ) : ℝ := h.qpos.bound*mapLip h.query R
def kLip {d : ℕ} (h : Head d) (R : ℝ) : ℝ := h.kpos.bound*mapLip h.key R

theorem qRadius_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) : 0≤qRadius h R := by
  unfold qRadius
  exact mul_nonneg (mul_nonneg (by positivity) h.qpos.bound_nonneg) (mapRadius_nonneg _ _ hR)
theorem kRadius_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) : 0≤kRadius h R := by
  unfold kRadius
  exact mul_nonneg (mul_nonneg (by positivity) h.kpos.bound_nonneg) (mapRadius_nonneg _ _ hR)
theorem qLip_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) : 0≤qLip h R :=
  mul_nonneg h.qpos.bound_nonneg (mapLip_nonneg _ _ hR)
theorem kLip_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) : 0≤kLip h R :=
  mul_nonneg h.kpos.bound_nonneg (mapLip_nonneg _ _ hR)

theorem q_bound {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (i : ℕ) (x : V d) (hx:Cube R x) : Cube (qRadius h R) (qvec h i x) :=
  pos_bound h.qpos i _ _ (mapRadius_nonneg _ _ hR) (map_bounded _ _ hR _ hx)
theorem k_bound {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (i : ℕ) (x : V d) (hx:Cube R x) : Cube (kRadius h R) (kvec h i x) :=
  pos_bound h.kpos i _ _ (mapRadius_nonneg _ _ hR) (map_bounded _ _ hR _ hx)
theorem q_delta {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (i : ℕ) (x y : V d) (hx:Cube R x) (hy:Cube R y) (c : Fin h.qdim) :
    |qvec h i x c-qvec h i y c|≤qLip h R*l1Delta x y := by
  apply (pos_delta_coord h.qpos i _ _ c).trans
  unfold qLip
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (map_delta _ _ hR _ _ hx hy) h.qpos.bound_nonneg
theorem k_delta {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (i : ℕ) (x y : V d) (hx:Cube R x) (hy:Cube R y) (c : Fin h.qdim) :
    |kvec h i x c-kvec h i y c|≤kLip h R*l1Delta x y := by
  apply (pos_delta_coord h.kpos i _ _ c).trans
  unfold kLip
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (map_delta _ _ hR _ _ hx hy) h.kpos.bound_nonneg

def scoreRadius {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  scoreScale h*(h.qdim:ℝ)*qRadius h R*kRadius h R+h.bias.bound
def scoreLip {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  scoreScale h*(h.qdim:ℝ)*(qRadius h R*kLip h R+kRadius h R*qLip h R)

theorem scoreScale_nonneg {d : ℕ} (h : Head d) : 0≤scoreScale h := by
  unfold scoreScale
  positivity
theorem scoreLip_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) : 0≤scoreLip h R :=
  mul_nonneg (mul_nonneg (scoreScale_nonneg h) (by positivity))
    (add_nonneg (mul_nonneg (qRadius_nonneg _ _ hR) (kLip_nonneg _ _ hR))
      (mul_nonneg (kRadius_nonneg _ _ hR) (qLip_nonneg _ _ hR)))

theorem score_bound {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (i j : ℕ) (x y : V d) (hx:Cube R x) (hy:Cube R y) :
    |score h i j x y|≤scoreRadius h R := by
  have hs : |∑ c,qvec h i x c*kvec h j y c|≤
      (h.qdim:ℝ)*qRadius h R*kRadius h R := by
    calc
      _ ≤ ∑ c,|qvec h i x c*kvec h j y c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin h.qdim,qRadius h R*kRadius h R := by
        apply Finset.sum_le_sum
        intro c _
        rw [abs_mul]
        exact mul_le_mul (q_bound h R hR i x hx c) (k_bound h R hR j y hy c)
          (abs_nonneg _) (qRadius_nonneg _ _ hR)
      _ = _ := by simp; ring
  unfold score scoreRadius
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (scoreScale_nonneg h)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hs (scoreScale_nonneg h))
    (h.bias.bounded i j)).trans (le_of_eq (by ring))

theorem score_delta {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (i j : ℕ) (x x' y y' : V d) (hx:Cube R x) (hx':Cube R x')
    (hy:Cube R y) (hy':Cube R y') :
    |score h i j x y-score h i j x' y'|≤
      scoreLip h R*(l1Delta x x'+l1Delta y y') := by
  have hterm : ∀ c,|qvec h i x c*kvec h j y c-qvec h i x' c*kvec h j y' c|≤
      (qRadius h R*kLip h R+kRadius h R*qLip h R)*(l1Delta x x'+l1Delta y y') := by
    intro c
    apply (mul_delta _ _ _ _ _ _ _ _ (q_bound h R hR i x hx c)
      (k_bound h R hR j y' hy' c) (q_delta h R hR i x x' hx hx' c)
      (k_delta h R hR j y y' hy hy' c)).trans
    nlinarith [mul_nonneg (mul_nonneg (qRadius_nonneg h R hR) (kLip_nonneg h R hR))
      (l1Delta_nonneg x x'),
      mul_nonneg (mul_nonneg (kRadius_nonneg h R hR) (qLip_nonneg h R hR))
      (l1Delta_nonneg y y')]
  unfold score scoreLip
  rw [show scoreScale h*(∑ c,qvec h i x c*kvec h j y c)+h.bias.eval i j-
      (scoreScale h*(∑ c,qvec h i x' c*kvec h j y' c)+h.bias.eval i j)=
      scoreScale h*((∑ c,qvec h i x c*kvec h j y c)-
        (∑ c,qvec h i x' c*kvec h j y' c)) by ring]
  rw [abs_mul,abs_of_nonneg (scoreScale_nonneg h),←Finset.sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (scoreScale_nonneg h)).trans
  have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin h.qdim))) (fun c _=>hterm c)
  apply (mul_le_mul_of_nonneg_left hs (scoreScale_nonneg h)).trans
  simp
  ring_nf
  exact le_rfl

def rawHead {d : ℕ} (h : Head d) (x : State d) (i : ℕ) : V h.vdim :=
  headVector (Hardy.mask i) (fun j=>score h i j (x i) (x j))
    (fun j=>evalMap h.value (x j))
def headEval {d : ℕ} (h : Head d) (x : State d) (i : ℕ) : V d :=
  evalMap h.out (rawHead h x i)

def valueRadius {d : ℕ} (h : Head d) (R : ℝ) : ℝ := mapRadius h.value R
def valueLip {d : ℕ} (h : Head d) (R : ℝ) : ℝ := mapLip h.value R
def outputRadius {d : ℕ} (h : Head d) (R : ℝ) : ℝ := mapRadius h.out (valueRadius h R)

theorem raw_bound {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (x : State d) (hx:∀ i,Cube R (x i)) (i : ℕ) :
    Cube (valueRadius h R) (rawHead h x i) := by
  intro c
  unfold rawHead headVector
  apply head_coord_bounded
  · rw [Hardy.card_mask]; exact Hardy.N_pos _
  · intro j _
    exact map_bounded h.value R hR _ (hx j) c

theorem outputRadius_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) :
    0≤outputRadius h R := mapRadius_nonneg _ _ (mapRadius_nonneg _ _ hR)
theorem head_bounded {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (x : State d) (hx:∀ i,Cube R (x i)) (i : ℕ) :
    Cube (outputRadius h R) (headEval h x i) :=
  map_bounded _ _ (mapRadius_nonneg _ _ hR) _ (raw_bound h R hR x hx i)

def rawLocal {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  (h.vdim:ℝ)*headLocal (scoreRadius h R) (valueRadius h R) (scoreLip h R)
def rawMean {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  (h.vdim:ℝ)*headMean (scoreRadius h R) (valueRadius h R) (valueLip h R) (scoreLip h R)
def outputLocal {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  mapLip h.out (valueRadius h R)*rawLocal h R
def outputMean {d : ℕ} (h : Head d) (R : ℝ) : ℝ :=
  mapLip h.out (valueRadius h R)*rawMean h R

theorem outputLocal_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) :
    0≤outputLocal h R := by
  unfold outputLocal rawLocal
  exact mul_nonneg (mapLip_nonneg _ _ (mapRadius_nonneg _ _ hR))
    (mul_nonneg (by positivity) (headLocal_nonneg _ _ _ (mapRadius_nonneg _ _ hR)
      (scoreLip_nonneg h R hR)))
theorem outputMean_nonneg {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R) :
    0≤outputMean h R := by
  unfold outputMean rawMean
  exact mul_nonneg (mapLip_nonneg _ _ (mapRadius_nonneg _ _ hR))
    (mul_nonneg (by positivity) (headMean_nonneg _ _ _ _ (mapRadius_nonneg _ _ hR)
      (mapLip_nonneg _ _ hR) (scoreLip_nonneg h R hR)))

theorem raw_delta {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (x y : State d) (hx:∀ i,Cube R (x i)) (hy:∀ i,Cube R (y i)) (i : ℕ) :
    l1Delta (rawHead h x i) (rawHead h y i)≤
      rawLocal h R*l1Delta (x i) (y i)+rawMean h R*Hardy.mean i (fun j=>l1Delta (x j) (y j)) := by
  unfold rawHead rawLocal rawMean
  rw [show (h.vdim:ℝ)=(Fintype.card (Fin h.vdim):ℝ) by simp]
  apply head_vector_full i _ _ _ _ _ _ _ _ _
    (mapRadius_nonneg _ _ hR) (mapLip_nonneg _ _ hR) (scoreLip_nonneg h R hR)
  · intro j _; exact score_bound h R hR i j _ _ (hx i) (hx j)
  · intro j _; exact score_bound h R hR i j _ _ (hy i) (hy j)
  · intro j _ c; exact map_bounded _ _ hR _ (hy j) c
  · intro j; exact l1Delta_nonneg _ _
  · intro j _ c
    exact (coord_le_delta _ _ c).trans (map_delta _ _ hR _ _ (hx j) (hy j))
  · intro j _
    exact score_delta h R hR i j _ _ _ _ (hx i) (hy i) (hx j) (hy j)

theorem head_delta {d : ℕ} (h : Head d) (R : ℝ) (hR:0≤R)
    (x y : State d) (hx:∀ i,Cube R (x i)) (hy:∀ i,Cube R (y i)) (i : ℕ) :
    l1Delta (headEval h x i) (headEval h y i)≤
      outputLocal h R*l1Delta (x i) (y i)+outputMean h R*Hardy.mean i (fun j=>l1Delta (x j) (y j)) := by
  unfold headEval outputLocal outputMean
  apply (map_delta h.out _ (mapRadius_nonneg _ _ hR) _ _
    (raw_bound h R hR x hx i) (raw_bound h R hR y hy i)).trans
  exact (mul_le_mul_of_nonneg_left (raw_delta h R hR x y hx hy i)
    (mapLip_nonneg _ _ (mapRadius_nonneg _ _ hR))).trans (le_of_eq (by unfold valueRadius; ring))

theorem raw_constant {d : ℕ} (h : Head d) (x : V d) (i : ℕ) :
    rawHead h (fun _=>x) i=evalMap h.value x := by
  funext c
  unfold rawHead headVector
  apply constant_head_value
  rw [Hardy.card_mask]; exact Hardy.N_pos _
theorem head_constant {d : ℕ} (h : Head d) (x : V d) (i : ℕ) :
    headEval h (fun _=>x) i=evalMap h.out (evalMap h.value x) := by
  unfold headEval
  rw [raw_constant]

theorem head_prefix {d : ℕ} (h : Head d) (x y : State d) (i : ℕ)
    (he:∀ j ≤ i,x j=y j) : headEval h x i=headEval h y i := by
  unfold headEval
  have hraw : rawHead h x i=rawHead h y i := by
    funext c
    unfold rawHead headVector headCoord
    change LTIntRelease.Propagation.mean (Hardy.mask i)
        (fun j=>Real.exp (score h i j (x i) (x j))) (fun j=>evalMap h.value (x j) c)=
      LTIntRelease.Propagation.mean (Hardy.mask i)
        (fun j=>Real.exp (score h i j (y i) (y j))) (fun j=>evalMap h.value (y j) c)
    unfold LTIntRelease.Propagation.mean
    have hscore : ∀ j∈Hardy.mask i,
        score h i j (x i) (x j)=score h i j (y i) (y j) := by
      intro j hj
      rw [he i le_rfl,he j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [hscore j hj,he j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj)]
    · apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [hscore j hj]
  rw [hraw]

-- Concrete dense affine Q/K/V and affine column-block output projection.
def affineHead (d q v : ℕ) (hq:0<q)
    (Q K : Fin q→Fin d→ℝ) (bQ bK : Fin q→ℝ)
    (Vmat : Fin v→Fin d→ℝ) (bV : Fin v→ℝ)
    (O : Fin d→Fin v→ℝ) (Pq Pk : PositionOp q) (B : ScoreBias) : Head d :=
  ⟨q,hq,v,affine Q bQ,affine K bK,affine Vmat bV,Pq,Pk,B,affine O (fun _=>0)⟩

end
end LTIntRelease.Literature.ModernCausal.DenseHeads
