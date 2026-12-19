/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A03.Relative
import LTIntRelease.Support.LTabs.A03.Margin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LTIntRelease.LTabs.A03
open scoped BigOperators
noncomputable section

-- A complex number denotes one real two-dimensional Euclidean plane.
def phase (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩
def rotate (x : ℝ) (q : ℂ) : ℂ := phase x*q

theorem phase_zero : phase 0=1 := by apply Complex.ext <;> simp [phase]
theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  apply Complex.ext <;> simp [phase,Complex.mul_re,Complex.mul_im,Real.cos_add,Real.sin_add] <;> ring
theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by
  have hs : ‖phase x‖^2=1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simpa [phase,pow_two,add_comm] using Real.sin_sq_add_cos_sq x
  nlinarith [norm_nonneg (phase x)]
theorem phase_neg (x : ℝ) : phase (-x)=star (phase x) := by
  apply Complex.ext <;> simp [phase,Real.cos_neg,Real.sin_neg]
theorem phase_one_iff (x : ℝ) : phase x=1 ↔ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=x := by
  constructor
  · intro h
    exact (Real.cos_eq_one_iff x).1 (by simpa [phase] using congrArg Complex.re h)
  · rintro ⟨k,rfl⟩
    have hs : Real.sin ((k:ℝ)*(2*Real.pi)) = 0 := by
      have h2 := Real.sin_int_mul_pi (2*k)
      push_cast at h2
      rw [show (k:ℝ)*(2*Real.pi) = 2*(k:ℝ)*Real.pi by ring]
      exact h2
    apply Complex.ext <;> simp [phase,Real.cos_int_mul_two_pi,hs]
theorem rotate_add (x y : ℝ) (q : ℂ) : rotate x (rotate y q)=rotate (x+y) q := by
  simp [rotate,phase_add,mul_assoc]
theorem rotate_norm (x : ℝ) (q : ℂ) : ‖rotate x q‖=‖q‖ := by
  simp [rotate,norm_mul,phase_norm]
theorem phase_diff_norm_sq (x y : ℝ) : ‖phase x-phase y‖^2=2*(1-Real.cos (x-y)) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [phase,Complex.sub_re,Complex.sub_im,Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq y]
theorem rotate_diff_norm_sq (x y : ℝ) (q : ℂ) :
    ‖rotate x q-rotate y q‖^2=2*(1-Real.cos (x-y))*‖q‖^2 := by
  rw [rotate,rotate,← sub_mul,norm_mul,mul_pow,phase_diff_norm_sq]
theorem phase_collision (x y : ℝ) :
    phase x=phase y ↔ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=x-y := by
  have he : phase (x-y)*phase y=phase x := by rw [← phase_add,sub_add_cancel]
  have hy : phase y≠0 := by intro h; have := phase_norm y; simp [h] at this
  constructor
  · intro h
    apply (phase_one_iff _).1
    exact mul_right_cancel₀ hy (by simpa [he,h])
  · intro h
    have hx := (phase_one_iff _).2 h
    rw [hx,one_mul] at he
    exact he.symm
theorem vector_collision (x y : ℝ) (q : ℂ) :
    rotate x q=rotate y q ↔ q=0 ∨ ∃ k : ℤ, (k:ℝ)*(2*Real.pi)=x-y := by
  by_cases h:q=0
  · simp [h,rotate]
  · rw [or_iff_right h,← phase_collision]
    exact ⟨fun he => mul_right_cancel₀ h he,fun he => by simp [rotate,he]⟩

def rotary {b z : ℕ} (ω : Fin b → ℝ) (i : ℤ) (q : (Fin b → ℂ) × (Fin z → ℝ)) :
    (Fin b → ℂ) × (Fin z → ℝ) :=
  (fun k => rotate ((i:ℝ)*ω k) (q.1 k),q.2)

theorem rotary_comp {b z : ℕ} (ω : Fin b → ℝ) (i j : ℤ)
    (q : (Fin b → ℂ) × (Fin z → ℝ)) :
    rotary ω i (rotary ω j q)=rotary ω (i+j) q := by
  apply Prod.ext
  · funext k
    simp only [rotary,rotate_add,Int.cast_add,add_mul]
  · rfl

theorem rotary_vector_collision {b z : ℕ} (ω : Fin b → ℝ) (i j : ℤ)
    (q : (Fin b → ℂ) × (Fin z → ℝ)) :
    rotary ω i q=rotary ω j q ↔
      ∀ k, q.1 k≠0 → ∃ m : ℤ,(m:ℝ)*(2*Real.pi)=((i-j:ℤ):ℝ)*ω k := by
  constructor
  · intro h k hk
    have hh := congrFun (congrArg Prod.fst h) k
    obtain he|he := (vector_collision _ _ _).1 hh
    · exact (hk he).elim
    · simpa [Int.cast_sub,sub_mul] using he
  · intro h
    apply Prod.ext
    · funext k
      apply (vector_collision _ _ _).2
      by_cases hk:q.1 k=0
      · exact Or.inl hk
      · exact Or.inr (by simpa [Int.cast_sub,sub_mul] using h k hk)
    · rfl

theorem rotary_operator_collision {b z : ℕ} (ω : Fin b → ℝ) (i j : ℤ) :
    (∀ q : (Fin b → ℂ) × (Fin z → ℝ),rotary ω i q=rotary ω j q) ↔
      ∀ k,∃ m : ℤ,(m:ℝ)*(2*Real.pi)=((i-j:ℤ):ℝ)*ω k := by
  constructor
  · intro h k
    exact (rotary_vector_collision ω i j ((fun _=>1),(fun _=>0))).1
      (h _) k (by norm_num)
  · intro h q
    exact (rotary_vector_collision ω i j q).2 (fun k _=>h k)

def blockDot {b z : ℕ} (q k : (Fin b → ℂ) × (Fin z → ℝ)) : ℝ :=
  (∑ l, ((star (q.1 l)) * k.1 l).re) + ∑ l,q.2 l*k.2 l

theorem planar_score (x : ℝ) (q : ℂ) :
    (star q * rotate x q).re=‖q‖^2*Real.cos x := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [rotate,phase,Complex.mul_re,Complex.mul_im]
  ring

theorem rotary_gap {b z : ℕ} (ω : Fin b → ℝ) (r : ℤ)
    (q : (Fin b → ℂ) × (Fin z → ℝ)) :
    blockDot q q-blockDot q (rotary ω r q)=
      ∑ k, ‖q.1 k‖^2*(1-Real.cos ((r:ℝ)*ω k)) := by
  unfold blockDot rotary
  simp only [planar_score]
  have h : ∀ k : Fin b, (star (q.1 k)*q.1 k).re = ‖q.1 k‖^2 := by
    intro k
    simpa [rotate,phase_zero] using planar_score 0 (q.1 k)
  simp_rw [h]
  rw [add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

-- A finite Dirichlet argument using L bins: the final circular bin is
-- already covered by the phase at zero. No irrationality assumption.
def residue (P x : ℝ) : ℝ := x-(⌊x/P⌋:ℤ)*P

theorem residue_range (P x : ℝ) (hP : 0<P) : 0≤residue P x ∧ residue P x<P := by
  have h₁ := Int.floor_le (x/P)
  have h₂ := Int.lt_floor_add_one (x/P)
  unfold residue
  constructor
  · linarith [(le_div_iff₀ hP).mp h₁]
  · linarith [(div_lt_iff₀ hP).mp h₂]

theorem circular_dirichlet (L : ℕ) (hL : 0<L) (ω : ℝ) :
    ∃ r : ℕ, 1≤r ∧ r≤L ∧ ∃ k : ℤ,
      |(r:ℝ)*ω-(k:ℝ)*(2*Real.pi)| ≤ 2*Real.pi/((L:ℝ)+1) := by
  let P : ℝ := 2*Real.pi
  let h : ℝ := P/((L:ℝ)+1)
  have hP : 0<P := by dsimp [P]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have hmul : (L+1:ℝ)*h=P := by
    dsimp [h]; push_cast; field_simp
  let u : Fin (L+1) → ℝ := fun i=>residue P ((i.val:ℝ)*ω)
  have hr : ∀ i,0≤u i ∧ u i<P := fun i=>residue_range P _ hP
  by_contra hn
  have far : ∀ r : ℕ, 1≤r → r≤L → ∀ k : ℤ,
      h < |(r:ℝ)*ω-(k:ℝ)*P| := by
    intro r h1 h2 k
    by_contra! hbad
    exact hn ⟨r,h1,h2,k,hbad⟩
  have hu : ∀ i,u i < (L:ℝ)*h := by
    intro i
    by_cases hi:i.val=0
    · simp [u,residue,hi,show (0:ℝ)/P=0 by simp]
      positivity
    · by_contra! hge
      let k : ℤ := ⌊(i.val:ℝ)*ω/P⌋+1
      have hf := far i.val (by omega) (by omega) k
      have he : (i.val:ℝ)*ω-(k:ℝ)*P=u i-P := by
        simp [u,residue,k]; ring
      rw [he,abs_of_neg (sub_neg.mpr (hr i).2)] at hf
      linarith
  let bin : Fin (L+1) → Fin L := fun i =>
    ⟨⌊u i/h⌋.toNat,by
      have h₀ : 0≤⌊u i/h⌋ := Int.floor_nonneg.mpr (div_nonneg (hr i).1 hh.le)
      have h₁ : (⌊u i/h⌋:ℝ)≤u i/h := Int.floor_le _
      have h₂ : u i/h<(L:ℝ) := (div_lt_iff₀ hh).2 (hu i)
      have h₃ : ⌊u i/h⌋ < (L:ℤ) := by exact_mod_cast h₁.trans_lt h₂
      omega⟩
  have hinj : Function.Injective bin := by
    intro i j hij
    by_contra hne
    have hfi : 0≤⌊u i/h⌋ := Int.floor_nonneg.mpr (div_nonneg (hr i).1 hh.le)
    have hfj : 0≤⌊u j/h⌋ := Int.floor_nonneg.mpr (div_nonneg (hr j).1 hh.le)
    have hfloor : ⌊u i/h⌋=⌊u j/h⌋ := by
      have hv := congrArg Fin.val hij
      dsimp [bin] at hv
      omega
    have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (u i/h))
    have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (u i/h))
    have h₃ := (le_div_iff₀ hh).mp (Int.floor_le (u j/h))
    have h₄ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (u j/h))
    rw [hfloor] at h₁ h₂
    have hab : |u i-u j|<h := by apply abs_lt.mpr; constructor <;> linarith
    have hval : i.val≠j.val := fun e=>hne (Fin.ext e)
    rcases lt_or_gt_of_ne hval with hlt|hlt
    · let k : ℤ := ⌊(j.val:ℝ)*ω/P⌋-⌊(i.val:ℝ)*ω/P⌋
      have he : ((j.val-i.val:ℕ):ℝ)*ω-(k:ℝ)*P=u j-u i := by
        rw [Nat.cast_sub (by omega)]
        simp [k,u,residue]; ring
      have hh' := far (j.val-i.val) (by omega) (by omega) k
      rw [he,abs_sub_comm] at hh'
      linarith
    · let k : ℤ := ⌊(i.val:ℝ)*ω/P⌋-⌊(j.val:ℝ)*ω/P⌋
      have he : ((i.val-j.val:ℕ):ℝ)*ω-(k:ℝ)*P=u i-u j := by
        rw [Nat.cast_sub (by omega)]
        simp [k,u,residue]; ring
      have hh' := far (i.val-j.val) (by omega) (by omega) k
      rw [he] at hh'
      linarith
  have hc := Fintype.card_le_of_injective bin hinj
  simp at hc

theorem finite_rope_gap (L : ℕ) (hL : 0<L) (ω : ℝ) (q : ℂ) :
    ∃ r : ℕ,1≤r ∧ r≤L ∧
      ‖q‖^2*(1-Real.cos ((r:ℝ)*ω)) ≤ 2*Real.pi^2*‖q‖^2/((L:ℝ)+1)^2 := by
  obtain ⟨r,h1,h2,k,hk⟩ := circular_dirichlet L hL ω
  let z := (r:ℝ)*ω-(k:ℝ)*(2*Real.pi)
  have hz : Real.cos ((r:ℝ)*ω)=Real.cos z := by
    rw [← Real.cos_add_int_mul_two_pi z k]
    congr 1
    dsimp [z]; ring
  have hsq : z^2 ≤ (2*Real.pi/((L:ℝ)+1))^2 := by
    have hnon : 0≤2*Real.pi/((L:ℝ)+1) := by positivity
    exact (sq_le_sq₀ (abs_nonneg z) hnon).2 hk |> fun h => by simpa [sq_abs] using h
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=z)
  have hle : 1-Real.cos z ≤ (2*Real.pi/((L:ℝ)+1))^2/2 := by linarith
  refine ⟨r,h1,h2,?_⟩
  rw [hz]
  calc
    _ ≤ ‖q‖^2*((2*Real.pi/((L:ℝ)+1))^2/2) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = _ := by
      have hL1 : (L:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring

theorem rotate_frequency_exact (i : ℤ) (ω δ : ℝ) (q : ℂ) :
    ‖rotate ((i:ℝ)*(ω+δ)) q-rotate ((i:ℝ)*ω) q‖ =
      2*|Real.sin ((i:ℝ)*δ/2)| * ‖q‖ := by
  have hs := rotate_diff_norm_sq ((i:ℝ)*(ω+δ)) ((i:ℝ)*ω) q
  rw [show (i:ℝ)*(ω+δ)-(i:ℝ)*ω=(i:ℝ)*δ by ring] at hs
  have ht := Real.sin_sq_eq_half_sub ((i:ℝ)*δ/2)
  rw [show 2*((i:ℝ)*δ/2)=(i:ℝ)*δ by ring] at ht
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [hs]
  simp only [mul_pow,sq_abs]
  nlinarith [congrArg (fun x : ℝ=>4*x*‖q‖^2) ht]

theorem rotate_frequency_bound (i : ℤ) (ω δ : ℝ) (q : ℂ) :
    ‖rotate ((i:ℝ)*(ω+δ)) q-rotate ((i:ℝ)*ω) q‖ ≤
      min 2 |(i:ℝ)*δ| * ‖q‖ := by
  rw [rotate_frequency_exact]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_min
  · linarith [abs_le.mpr ⟨Real.neg_one_le_sin ((i:ℝ)*δ/2),Real.sin_le_one ((i:ℝ)*δ/2)⟩]
  · have h := Real.abs_sin_le_abs (x:=((i:ℝ)*δ/2))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith

theorem block_frequency_bound {b z : ℕ} (ω δ : Fin b → ℝ) (i : ℤ)
    (q : (Fin b → ℂ) × (Fin z → ℝ)) (B : ℝ) (hB : 0≤B)
    (hb : ∀ k,min 2 |(i:ℝ)*δ k|≤B) :
    (∑ k, ‖(rotary (fun k=>ω k+δ k) i q).1 k-(rotary ω i q).1 k‖^2) ≤
      B^2*(∑ k,‖q.1 k‖^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := (rotate_frequency_bound i (ω k) (δ k) (q.1 k)).trans
    (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).2 h

section Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def opScore (A B : E →L[ℝ] E) (scale bias : ℝ) (q k : E) : ℝ :=
  scale * @inner ℝ E _ (A q) (B k)+bias

theorem positional_score_delta (A B A' B' : E →L[ℝ] E) (scale b b' : ℝ)
    (hs : 0≤scale) (q k : E) :
    |opScore A' B' scale b' q k-opScore A B scale b q k| ≤
      scale*‖q‖*‖k‖*(‖A'-A‖*‖B'‖+‖A‖*‖B'-B‖)+|b'-b| := by
  let u := (A'-A) q
  let v := (B'-B) k
  have he : @inner ℝ E _ (A' q) (B' k)-@inner ℝ E _ (A q) (B k) =
      @inner ℝ E _ u (B' k)+@inner ℝ E _ (A q) v := by
    simp [u,v,inner_sub_left,inner_sub_right]
  have h₁ : |@inner ℝ E _ u (B' k)| ≤ (‖A'-A‖*‖q‖)*(‖B'‖*‖k‖) := by
    have hi : |@inner ℝ E _ u (B' k)| ≤ ‖u‖*‖B' k‖ := by
      simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u (B' k)
    apply hi.trans
    exact mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      (norm_nonneg _) (by positivity)
  have h₂ : |@inner ℝ E _ (A q) v| ≤ (‖A‖*‖q‖)*(‖B'-B‖*‖k‖) := by
    have hi : |@inner ℝ E _ (A q) v| ≤ ‖A q‖*‖v‖ := by
      simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (A q) v
    apply hi.trans
    exact mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      (norm_nonneg _) (by positivity)
  unfold opScore
  rw [show scale * @inner ℝ E _ (A' q) (B' k)+b'-
    (scale * @inner ℝ E _ (A q) (B k)+b) =
      scale*(@inner ℝ E _ (A' q) (B' k)-@inner ℝ E _ (A q) (B k))+(b'-b) by ring,he]
  calc
    _ ≤ |scale*(@inner ℝ E _ u (B' k)+@inner ℝ E _ (A q) v)|+|b'-b| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hs]
      have h := (abs_add_le (@inner ℝ E _ u (B' k)) (@inner ℝ E _ (A q) v)).trans (add_le_add h₁ h₂)
      have hh := mul_le_mul_of_nonneg_left h hs
      linarith [show scale*((‖A'-A‖*‖q‖)*(‖B'‖*‖k‖)+(‖A‖*‖q‖)*(‖B'-B‖*‖k‖)) =
        scale*‖q‖*‖k‖*(‖A'-A‖*‖B'‖+‖A‖*‖B'-B‖) by ring]
end Operator

end
end LTIntRelease.LTabs.A03
