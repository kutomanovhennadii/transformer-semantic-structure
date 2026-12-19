/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Normalizer

/-! Corollary 4.43. Integer geometric ladders attain the leading
coefficient one in the concentration versus sensitivity bound. -/
namespace LTIntRelease.LTabs.A04.Normalizer
open Finset Filter
open scoped Topology
noncomputable section

def ladderCount (b : ℝ) : ℕ → ℕ
  | 0 => 1
  | k+1 => ⌈b * ladderCount b k⌉₊

theorem count_pos {b : ℝ} (hb : 1 < b) (k : ℕ) : 1 ≤ ladderCount b k := by
  induction k with
  | zero => simp [ladderCount]
  | succ k ih =>
    rw [ladderCount, Nat.one_le_ceil_iff]
    exact mul_pos (zero_lt_one.trans hb) (Nat.cast_pos.mpr ih)

theorem count_upper {b : ℝ} (hb : 1 < b) (k : ℕ) :
    (b-1) * ladderCount b k ≤ b^(k+1)-1 := by
  have h := zero_lt_one.trans hb
  induction k with
  | zero => simp [ladderCount]
  | succ k ih =>
    rw [ladderCount]
    have hc := Nat.ceil_lt_add_one (show 0 ≤ b * ladderCount b k by positivity)
    rw [pow_succ _ (k+1)]
    nlinarith [mul_le_mul_of_nonneg_left ih h.le,
      mul_le_mul_of_nonneg_left hc.le (sub_nonneg.mpr hb.le)]

def ladderTotal (b : ℝ) (n : ℕ) :=
  ∑ i : Fin n, (ladderCount b (2*i.val+1) + ladderCount b (2*i.val))

theorem total_upper {b : ℝ} (hb : 1 < b) (n : ℕ) :
    (b-1)^2 * ladderTotal b n ≤ b^(2*n+1)-b := by
  induction n with
  | zero => simp [ladderTotal]
  | succ n ih =>
    unfold ladderTotal at *
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.cast_add]
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, pow_succ b (2*n+1+1), pow_succ b (2*n+1)]
    have h0 := mul_le_mul_of_nonneg_left (count_upper hb (2*n)) (sub_nonneg.mpr hb.le)
    have h1 := mul_le_mul_of_nonneg_left (count_upper hb (2*n+1)) (sub_nonneg.mpr hb.le)
    rw [pow_succ _ (2*n+1)] at h1
    linarith

theorem ladder_general {J : Type*} [Fintype J] (N : Normalizer J)
    {b Δ ε κ : ℝ} (hb : 1 < b) (hΔ : 0 < Δ)
    (hc : N.Concentrated Δ ε) (hk : N.Sensitive κ)
    (k : ℕ) (hfit : ladderTotal b (k+1) ≤ Fintype.card J) :
    4 * ((k:ℝ)+1) * ((b-1-2*b*ε)/(b+1)) ≤ κ * Δ := by
  classical
  let size := fun i : Fin (k+1) => fun c : Bool =>
    ladderCount b (2*i.val + if c then 1 else 0)
  let E := Fin (Fintype.card J - ladderTotal b (k+1))
  have hcard : Fintype.card (Ladder k size E) = Fintype.card J := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_fin, Fintype.sum_bool, size, if_true,
      Bool.false_eq_true, if_false, add_zero, E]
    exact Nat.add_sub_of_le hfit
  let e : Ladder k size E ≃ J := Fintype.equivOfCardEq hcard
  have htk : (N.transport e).Sensitive κ := by
    intro s t r h
    unfold transport
    rw [Equiv.sum_comp e (fun j => |N.row (s ∘ e.symm) j - N.row (t ∘ e.symm) j|)]
    exact hk _ _ _ fun _ => h _
  refine ladder_bound _ (transport_concentrated N e hc) htk hΔ hb ?_ ?_ (fun _ _ => count_pos hb _)
  · intro i
    simp only [size, if_true, Bool.false_eq_true, if_false, add_zero]
    rw [ladderCount]
    exact Nat.le_ceil _
  · intro i
    simp only [size, if_true, Bool.false_eq_true, if_false, add_zero, Fin.val_succ, Fin.coe_castSucc]
    rw [show 2*(i.val+1) = 2*i.val+1+1 by omega]
    exact Nat.le_ceil (b * ladderCount b (2*i.val+1))

theorem ladder_log_bound {J : Type*} [Fintype J] (N : Normalizer J)
    {b Δ ε κ : ℝ} (hb : 1 < b) (hΔ : 0 < Δ)
    (hc : N.Concentrated Δ ε) (hk : N.Sensitive κ)
    (i : ℕ) (hi : 0 < i)
    (hfit : 2*i*Real.log b ≤ Real.log (Fintype.card J) - Real.log (b/(b-1)^2))
    (hn : 0 < Fintype.card J) :
    4*i*((b-1-2*b*ε)/(b+1)) ≤ κ*Δ := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hb1 := sub_pos.mpr hb
  have he : b^(2*i)*(b/(b-1)^2) ≤ (Fintype.card J:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    push_cast
    linarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at he
  have htotal : ladderTotal b i ≤ Fintype.card J := by
    have ht := total_upper hb i
    rw [pow_succ b (2*i)] at ht
    have hh : (ladderTotal b i:ℝ) ≤ Fintype.card J := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb1)
      linarith
    exact_mod_cast hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simpa using ladder_general N hb hΔ hc hk k htotal

theorem asymptotic_sensitivity {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1) :
    ∃ n₀ : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {J : Type*} [Fintype J] (N : Normalizer J) {Δ ε κ : ℝ},
      n₀ ≤ Fintype.card J → 0 < Δ → ε ≤ ε₀ → N.Concentrated Δ ε → N.Sensitive κ →
      (1-δ)*Real.log (Fintype.card J) ≤ κ*Δ := by
  let b := 1+δ/4
  have hb : 1 < b := by unfold b; linarith
  have hb' := zero_lt_one.trans hb
  have hb1 := sub_pos.mpr hb
  have hl := Real.log_pos hb
  let C := Real.log (b/(b-1)^2)
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (Real.exp (max 1 ((C+2*Real.log b)/(δ/2))))
  refine ⟨n₀,δ^2/(32*b),by positivity,?_⟩
  intro J inst N Δ ε κ hn hΔ he hc hk
  have hn' := h₀.trans_le (Nat.cast_le.mpr hn)
  have hnpos : 0 < (Fintype.card J:ℝ) := (Real.exp_pos _).trans hn'
  let L := Real.log (Fintype.card J)
  have hL : 1 < L ∧ (C+2*Real.log b)/(δ/2) < L :=
    max_lt_iff.mp ((Real.lt_log_iff_exp_lt hnpos).mpr hn')
  have hbig := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hL.2
  let i := ⌊(L-C)/(2*Real.log b)⌋₊
  have hi : 0 < i := Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr
    (by nlinarith [hL.1]))
  have hfit : 2*i*Real.log b ≤ L-C := by
    have hm := (Nat.floor_le (show 0 ≤ (L-C)/(2*Real.log b) by
      apply div_nonneg _ (by positivity); nlinarith [hL.1]))
    change (i:ℝ) ≤ _ at hm
    linarith [(le_div_iff₀ (by positivity : 0 < 2*Real.log b)).mp hm]
  have hlo : (1-δ/2)*L ≤ 2*i*Real.log b := by
    have hm : (L-C)/(2*Real.log b) < i+1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*Real.log b)).mp hm]
  have hp : (1-δ/2)*Real.log b ≤ 2*((b-1-2*b*ε)/(b+1)) := by
    rw [← mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb') (by linarith : 0 ≤ 1-δ/2)).trans
    rw [le_div_iff₀ (by positivity)]
    have hh := (le_div_iff₀ (by positivity : 0 < 32*b)).mp he
    unfold b at *
    nlinarith [pow_pos hδ 3]
  apply le_trans _ (ladder_log_bound N hb hΔ hc hk i hi hfit (Nat.cast_pos.mp hnpos))
  calc
    _ ≤ (1-δ/2)*((1-δ/2)*L) := by change (1-δ)*L ≤ _; nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ L by linarith [hL.1])]
    _ ≤ (1-δ/2)*(2*i*Real.log b) := mul_le_mul_of_nonneg_left hlo (by linarith)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 2*i by positivity)]

theorem soft_product_ratio {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    Tendsto (fun n : ℕ => Real.log (((n:ℝ)-1)*(1-ε)/ε) / Real.log n) atTop (𝓝 1) := by
  have ht := (Real.tendsto_log_comp_add_sub_log (-1)).comp tendsto_natCast_atTop_atTop
  have h := ((ht.add_const (Real.log (1-ε) - Real.log ε)).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div (mul_pos (sub_pos.mpr hn') (sub_pos.mpr he1)).ne' he.ne',
    Real.log_mul (sub_pos.mpr hn').ne' (sub_pos.mpr he1).ne']
  simp only [Function.comp_apply, sub_eq_add_neg]
  field_simp [(Real.log_pos hn').ne']
  ring

end
end LTIntRelease.LTabs.A04.Normalizer
