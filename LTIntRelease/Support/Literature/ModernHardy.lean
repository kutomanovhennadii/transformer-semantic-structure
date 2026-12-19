/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Propagation

namespace LTIntRelease.Literature.ModernCausal.Hardy
open scoped BigOperators
open Classical
noncomputable section

-- Scalar positive averaging; this module does not depend on a transformer dimension,
-- period, or a particular choice of positional encoding.
def N (i : ℕ) : ℝ := (i: ℝ)+1
def mask (i : ℕ) : Finset ℕ := Finset.range (i+1)
def mean (i : ℕ) (d : ℕ → ℝ) : ℝ :=
  (∑ j∈mask i,d j)/N i
theorem N_pos (i : ℕ) : 0 < N i := by unfold N; positivity
theorem card_mask (i : ℕ) : ((mask i).card: ℝ)=N i := by simp [mask,N]

def Vanishes (d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, |d i| < ε

theorem vanishes_of_nonneg_le (d e : ℕ → ℝ)
    (hd : ∀ i,0 ≤ d i) (hle : ∀ i,d i ≤ e i) (he : Vanishes e) : Vanishes d := by
  intro ε hε
  obtain ⟨k,hk⟩ := he ε hε
  refine ⟨k,fun i hi => ?_⟩
  rw [abs_of_nonneg (hd i)]
  exact (hle i).trans_lt ((le_abs_self _).trans_lt (hk i hi))

theorem vanish_add (d e : ℕ → ℝ) (hd : Vanishes d) (he : Vanishes e) :
    Vanishes (fun i => d i+e i) := by
  intro ε hε
  obtain ⟨m,hm⟩ := hd (ε/2) (by linarith)
  obtain ⟨n,hn⟩ := he (ε/2) (by linarith)
  refine ⟨max m n,fun i hi => ?_⟩
  have h1 := hm i ((le_max_left m n).trans hi)
  have h2 := hn i ((le_max_right m n).trans hi)
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem vanish_scale (c : ℝ) (d : ℕ → ℝ) (hd : Vanishes d) :
    Vanishes (fun i => c*d i) := by
  intro ε hε
  have hp : 0 < |c| + 1 := by positivity
  obtain ⟨k,hk⟩ := hd (ε/(|c|+1)) (div_pos hε hp)
  refine ⟨k,fun i hi => ?_⟩
  rw [abs_mul]
  have hh := (lt_div_iff₀ hp).mp (hk i hi)
  nlinarith [abs_nonneg (d i),abs_nonneg c]

theorem vanish_invN : Vanishes (fun i => 1/N i) := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  refine ⟨k,fun i hi => ?_⟩
  rw [abs_of_nonneg (div_nonneg zero_le_one (N_pos i).le)]
  have hcast : (k: ℝ) ≤ (i: ℝ) := by exact_mod_cast hi
  have h : 1/ε < N i := by unfold N; linarith
  exact (div_lt_iff₀ (N_pos i)).2 (by
    have hh := (div_lt_iff₀ hε).1 h
    nlinarith)

theorem mean_mono_local (i : ℕ) (d e : ℕ → ℝ)
    (h : ∀ j∈mask i,d j ≤ e j) : mean i d ≤ mean i e := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (N_pos i).le

theorem mean_nonneg_local (i : ℕ) (d : ℕ → ℝ) (h : ∀ j,0 ≤ d j) :
    0 ≤ mean i d := div_nonneg (Finset.sum_nonneg (fun j _ => h j)) (N_pos i).le

theorem mean_add_local (i : ℕ) (d e : ℕ → ℝ) :
    mean i (fun j => d j+e j)=mean i d+mean i e := by
  simp [mean,Finset.sum_add_distrib,add_div]

theorem mean_scale_local (i : ℕ) (d : ℕ → ℝ) (c : ℝ) :
    mean i (fun j => c*d j)=c*mean i d := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_vanishes (d : ℕ → ℝ) (hd : Vanishes d) :
    Vanishes (fun i => mean i d) := by
  intro ε hε
  obtain ⟨k,hk⟩ := hd (ε/2) (by linarith)
  let S : ℝ := ∑ j ∈ Finset.range k,|d j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨m,hm⟩ := (vanish_scale S _ vanish_invN) (ε/2) (by linarith)
  refine ⟨m,fun i hi => ?_⟩
  have hterm : ∀ j∈mask i, |d j| ≤ (if j < k then |d j| else 0)+ε/2 := by
    intro j _
    split
    · linarith
    · have hj : k ≤ j := by omega
      simp only [zero_add]
      exact (hk j hj).le
  have hsmall : (∑ j∈mask i,if j < k then |d j| else 0) ≤ S := by
    rw [← Finset.sum_filter]
    unfold S
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j _ _
      exact abs_nonneg _
  have hsum : (∑ j∈mask i,|d j|) ≤ S+N i*(ε/2) := by
    calc
      _ ≤ ∑ j∈mask i,((if j < k then |d j| else 0)+ε/2) := Finset.sum_le_sum hterm
      _ = (∑ j∈mask i,if j < k then |d j| else 0)+N i*(ε/2) := by
        rw [Finset.sum_add_distrib]
        simp [card_mask]
      _ ≤ _ := add_le_add_right hsmall _
  have hb : |mean i d| ≤ S/N i+ε/2 := by
    unfold mean
    rw [abs_div,abs_of_pos (N_pos i)]
    apply (div_le_iff₀ (N_pos i)).2
    calc
      _ ≤ ∑ j∈mask i,|d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ S+N i*(ε/2) := hsum
      _ = _ := by field_simp [ne_of_gt (N_pos i)] <;> ring
  have hh := hm i hi
  have he : S*(1/N i)=S/N i := by ring
  change |S * (1 / N i)| < ε / 2 at hh
  rw [he,abs_of_nonneg (div_nonneg hS (N_pos i).le)] at hh
  change |mean i d| < ε
  linarith

def spike (j i : ℕ) : ℝ := if i=j then 1 else 0
theorem spike_nonneg (j i : ℕ) : 0 ≤ spike j i := by by_cases h: i=j <;> simp [spike,h]
theorem spike_vanishes (j : ℕ) : Vanishes (spike j) := by
  intro ε hε
  refine ⟨j+1,fun i hi => ?_⟩
  have h : i ≠ j := by omega
  simpa [spike,h] using hε

theorem mean_spike (i j : ℕ) :
    mean i (spike j)=if j ≤ i then 1/N i else 0 := by
  unfold mean spike
  rw [Finset.sum_ite_eq']
  by_cases h: j ≤ i <;> simp [mask,Nat.lt_succ_iff,h]

def harmonic (n : ℕ) : ℝ := ∑ j ∈ Finset.range n,1/N j
theorem harmonic_zero : harmonic 0=0 := by simp [harmonic]
theorem harmonic_succ (n : ℕ) : harmonic (n+1)=harmonic n+1/N n := by
  simp [harmonic,Finset.sum_range_succ]
theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n :=
  Finset.sum_nonneg (fun j _ => div_nonneg zero_le_one (N_pos j).le)
theorem harmonic_mono : Monotone harmonic := by
  intro m n h
  unfold harmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset.mpr h
  · intro j _ _
    exact div_nonneg zero_le_one (N_pos j).le
theorem harmonic_one_le (i : ℕ) : 1 ≤ harmonic (i+1) := by
  have h : harmonic 1=1 := by simp [harmonic,N]
  rw [←h]
  exact harmonic_mono (by omega)
theorem harmonic_log (n : ℕ) (hn: 0 < n) : harmonic n ≤ 1+Real.log (n: ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz: n=0
    · subst n
      norm_num [harmonic,N]
    · have hn' : 0 < n := by omega
      have hr : (0: ℝ) < n := by exact_mod_cast hn'
      have hs : (0: ℝ)<(n: ℝ)+1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr hs)
      rw [Real.log_div (ne_of_gt hr) (ne_of_gt hs)] at hlog
      have he : (n: ℝ)/((n: ℝ)+1)-1= -(1/((n: ℝ)+1)) := by field_simp [ne_of_gt hs] <;> ring
      rw [he] at hlog
      rw [harmonic_succ,N,Nat.cast_succ]
      linarith [ih hn']

def envelope (k i : ℕ) : ℝ := harmonic (i+1)^k/N i
theorem envelope_nonneg (k i : ℕ) : 0 ≤ envelope k i :=
  div_nonneg (pow_nonneg (harmonic_nonneg _) _) (N_pos _).le
theorem envelope_mono (k i : ℕ) : envelope k i ≤ envelope (k+1) i := by
  unfold envelope
  apply div_le_div_of_nonneg_right _ (N_pos i).le
  rw [pow_succ]
  nlinarith [harmonic_one_le i,pow_nonneg (harmonic_nonneg (i+1)) k]
theorem invN_le_envelope (k i : ℕ) : 1/N i ≤ envelope k i := by
  induction k with
  | zero => simp [envelope]
  | succ k ih => exact ih.trans (envelope_mono k i)

theorem mean_envelope (k i : ℕ) :
    mean i (envelope k) ≤ envelope (k+1) i := by
  unfold mean envelope
  apply div_le_div_of_nonneg_right _ (N_pos i).le
  calc
    _ ≤ ∑ j∈mask i,harmonic (i+1)^k*(1/N j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ i := by simpa [mask,Nat.lt_succ_iff] using hj
      have hp : harmonic (j+1)^k ≤ harmonic (i+1)^k :=
        pow_le_pow_left₀ (harmonic_nonneg _) (harmonic_mono (by omega)) _
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right hp (N_pos j).le
    _ = _ := by rw [←Finset.mul_sum,pow_succ]; rfl

-- Lower bound for iterated means via a discrete telescoping inequality.
theorem power_difference (x y : ℝ) (hy: 0 ≤ y) (hxy: y ≤ x) (k : ℕ) :
    x^(k+1)-y^(k+1) ≤ ((k+1: ℕ): ℝ)*x^k*(x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx: 0 ≤ x := hy.trans hxy
    have hp : y^(k+1) ≤ x^(k+1) := pow_le_pow_left₀ hy hxy _
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hxy)
    calc
      x^(k+1+1)-y^(k+1+1)=x*(x^(k+1)-y^(k+1))+y^(k+1)*(x-y) := by
        rw [pow_succ x (k+1),pow_succ y (k+1)]
        ring
      _ ≤ x*(((k+1: ℕ): ℝ)*x^k*(x-y))+x^(k+1)*(x-y) := add_le_add h1 h2
      _ = ((k+1+1: ℕ): ℝ)*x^(k+1)*(x-y) := by
        rw [pow_succ x k]
        push_cast
        ring

theorem harmonic_telescopes (k n : ℕ) :
    harmonic n^(k+1) ≤ ((k+1: ℕ): ℝ)*∑ i∈Finset.range n,envelope k i := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add]
    have h := power_difference (harmonic (n+1)) (harmonic n)
      (harmonic_nonneg n) (harmonic_mono (by omega)) k
    have he : harmonic (n+1)-harmonic n=1/N n := by rw [harmonic_succ]; ring
    rw [he] at h
    change harmonic (n + 1) ^ (k + 1) ≤ ((k+1: ℕ): ℝ) * (∑ i ∈ Finset.range n, envelope k i) + ((k+1: ℕ): ℝ) * envelope k n
    have hh : ((k+1: ℕ): ℝ)*harmonic (n+1)^k*(1/N n) = ((k+1: ℕ): ℝ)*envelope k n := by unfold envelope; ring
    rw [hh] at h
    linarith

def avgPower : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0,d => d
  | k+1,d => fun i => mean i (avgPower k d)

theorem avgPower_nonneg (k : ℕ) (d : ℕ → ℝ) (hd : ∀ i,0 ≤ d i) :
    ∀ i,0 ≤ avgPower k d i := by
  induction k with
  | zero => exact hd
  | succ k ih => exact fun i => mean_nonneg_local i _ ih

theorem avgPower_vanishes (k : ℕ) (d : ℕ → ℝ) (hd : Vanishes d) :
    Vanishes (avgPower k d) := by
  induction k with
  | zero => exact hd
  | succ k ih => exact mean_vanishes _ ih

theorem avgPower_lower (k i : ℕ) :
    envelope k i/((Nat.factorial k: ℕ): ℝ) ≤ avgPower (k+1) (spike 0) i := by
  induction k generalizing i with
  | zero => simp [avgPower,mean_spike,envelope]
  | succ k ih =>
    have hf : (0: ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    have hk : (0: ℝ)<((k+1: ℕ): ℝ) := by positivity
    have hN := N_pos i
    have h := harmonic_telescopes k (i+1)
    have hs := Finset.sum_le_sum (s:=mask i) (fun j _ => ih j)
    change envelope (k+1) i/((Nat.factorial (k+1): ℕ): ℝ) ≤ 
      (∑ j∈mask i,avgPower (k+1) (spike 0) j)/N i
    rw [←Finset.sum_div] at hs
    have ht : harmonic (i+1)^(k+1)/((k+1: ℕ): ℝ) ≤ ∑ j∈mask i,envelope k j := by
      apply (div_le_iff₀ hk).2
      simpa [mask,mul_comm] using h
    calc
      _ = (harmonic (i+1)^(k+1)/((k+1: ℕ): ℝ)/((Nat.factorial k: ℕ): ℝ))/N i := by
        unfold envelope
        rw [Nat.factorial_succ,Nat.cast_mul]
        field_simp [ne_of_gt hN,ne_of_gt hf,ne_of_gt hk] <;> ring <;> simp [Nat.add_comm]
      _ ≤ ((∑ j∈mask i,envelope k j)/((Nat.factorial k: ℕ): ℝ))/N i :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht hf.le) hN.le
      _ ≤ _ := div_le_div_of_nonneg_right hs hN.le

theorem envelope_vanishes (k : ℕ) : Vanishes (envelope k) := by
  have h := vanish_scale ((Nat.factorial k: ℕ): ℝ) _
    (avgPower_vanishes (k+1) (spike 0) (spike_vanishes 0))
  apply vanishes_of_nonneg_le _ _ (envelope_nonneg k) _ h
  intro i
  have hf : (0: ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have hh := (div_le_iff₀ hf).mp (avgPower_lower k i)
  simpa [mul_comm] using hh


theorem harmonic_log_lower (n : ℕ) : Real.log ((n: ℝ)+1) ≤ harmonic n := by
  induction n with
  | zero => norm_num [harmonic]
  | succ n ih =>
    have h0 : (0: ℝ)<(n: ℝ)+1 := by positivity
    have h1 : (0: ℝ)<(n: ℝ)+1+1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h0)
    rw [Real.log_div (ne_of_gt h1) (ne_of_gt h0)] at hlog
    have he : ((n: ℝ)+1+1)/((n: ℝ)+1)-1=1/((n: ℝ)+1) := by
      field_simp [ne_of_gt h0] <;> ring
    rw [he] at hlog
    rw [harmonic_succ,N,Nat.cast_succ]
    linarith

theorem log_envelope_upper (k i : ℕ) :
    envelope k i ≤ (1+Real.log (N i))^k/N i := by
  unfold envelope
  apply div_le_div_of_nonneg_right _ (N_pos i).le
  apply pow_le_pow_left₀ (harmonic_nonneg _) 
  simpa [N,Nat.cast_succ] using harmonic_log (i+1) (by omega)



-- Position-sensitive harmonic tail. It is zero before the edited position.
def harmonicTail (j i : ℕ) : ℝ :=
  ∑ t∈mask i,if j ≤ t then 1/N t else 0
def tailEnvelope (j k i : ℕ) : ℝ :=
  if j ≤ i then harmonicTail j i ^ k/N i else 0

theorem harmonicTail_nonneg (j i : ℕ) : 0 ≤ harmonicTail j i := by
  unfold harmonicTail
  apply Finset.sum_nonneg
  intro t _
  split
  · exact div_nonneg zero_le_one (N_pos t).le
  · exact le_rfl

theorem harmonicTail_mono (j : ℕ) : Monotone (harmonicTail j) := by
  intro i k hik
  unfold harmonicTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset.mpr (by omega)
  · intro t _ _
    split
    · exact div_nonneg zero_le_one (N_pos t).le
    · exact le_rfl

theorem harmonicTail_le_harmonic (j i : ℕ) :
    harmonicTail j i ≤ harmonic (i+1) := by
  unfold harmonicTail harmonic mask
  apply Finset.sum_le_sum
  intro t _
  split
  · exact le_rfl
  · exact div_nonneg zero_le_one (N_pos t).le

theorem harmonicTail_log (j i : ℕ) (hji: j ≤ i) :
    harmonicTail j i ≤ 1+Real.log (N i/N j) := by
  induction i with
  | zero =>
    have hj: j=0 := by omega
    subst j
    norm_num [harmonicTail,mask,N]
  | succ i ih =>
    by_cases h: j=i+1
    · subst j
      have hz : harmonicTail (i+1) i=0 := by
        unfold harmonicTail
        apply Finset.sum_eq_zero
        intro t ht
        have hh : t ≤ i := by simpa [mask,Nat.lt_succ_iff] using ht
        simp [show ¬i+1 ≤ t by omega]
      have he : harmonicTail (i+1) (i+1)=1/N (i+1) := by
        unfold harmonicTail mask
        rw [Finset.sum_range_succ]
        rw [if_pos (Nat.le_refl (i+1))]
        have hzero : (∑ t ∈ Finset.range (i+1), (if i+1 ≤ t then 1/N t else 0))=0 := by
          apply Finset.sum_eq_zero
          intro t ht
          have ht' := Finset.mem_range.mp ht
          rw [if_neg (by omega)]
        rw [hzero,zero_add]
      rw [he,div_self (ne_of_gt (N_pos _)),Real.log_one,add_zero]
      apply (div_le_iff₀ (N_pos _)).2
      unfold N
      push_cast
      have hi : (0:ℝ) ≤ i := by positivity
      linarith
    · have hj: j ≤ i := by omega
      have he : harmonicTail j (i+1)=harmonicTail j i+1/N (i+1) := by
        unfold harmonicTail mask
        rw [Finset.sum_range_succ,if_pos hji]
      have hp := Real.log_le_sub_one_of_pos (div_pos (N_pos i) (N_pos (i+1)))
      rw [Real.log_div (ne_of_gt (N_pos i)) (ne_of_gt (N_pos (i+1)))] at hp
      have hd : N i/N (i+1)-1= -(1/N (i+1)) := by
        have hs : N (i+1)=N i+1 := by simp [N,Nat.cast_succ]
        rw [hs]
        field_simp [show N i+1 ≠ 0 by linarith [N_pos i]] <;> ring
      rw [hd] at hp
      rw [he,Real.log_div (ne_of_gt (N_pos (i+1))) (ne_of_gt (N_pos j))]
      have hh := ih hj
      rw [Real.log_div (ne_of_gt (N_pos i)) (ne_of_gt (N_pos j))] at hh
      linarith

theorem tailEnvelope_nonneg (j k i : ℕ) : 0 ≤ tailEnvelope j k i := by
  unfold tailEnvelope
  split
  · exact div_nonneg (pow_nonneg (harmonicTail_nonneg _ _) _) (N_pos _).le
  · exact le_rfl

theorem tail_mean (j k i : ℕ) :
    mean i (tailEnvelope j k) ≤ tailEnvelope j (k+1) i := by
  by_cases hj: j ≤ i
  · unfold mean tailEnvelope
    rw [if_pos hj]
    apply div_le_div_of_nonneg_right _ (N_pos i).le
    calc
      _ ≤ ∑ t∈mask i,harmonicTail j i^k*(if j ≤ t then 1/N t else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht' : t ≤ i := by simpa [mask,Nat.lt_succ_iff] using ht
        by_cases h: j ≤ t
        · rw [if_pos h,if_pos h,←mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (harmonicTail_nonneg j t) (harmonicTail_mono j ht') _)
            (N_pos t).le
        · simp [h]
      _ = _ := by rw [←Finset.mul_sum,pow_succ]; rfl
  · have hz : ∀ t∈mask i,tailEnvelope j k t=0 := by
      intro t ht
      have ht' : t ≤ i := by simpa [mask,Nat.lt_succ_iff] using ht
      simp [tailEnvelope,show ¬j ≤ t by omega]
    unfold mean
    rw [Finset.sum_eq_zero hz]
    simp [tailEnvelope,hj]

-- A majorant for a layer recurrence, independent of any evaluator.
-- A nonzero value at the edited coordinate must be retained.
def layerMajorant (j : ℕ) (L : ℕ) (a b : ℕ→ℝ) (D : ℝ) : ℕ→ℝ :=
  match L with
  | 0 => fun i=>D*spike j i
  | k+1 => fun i=>a k*layerMajorant j k a b D i+b k*mean i (layerMajorant j k a b D)

theorem majorant_nonneg (j L : ℕ) (a b : ℕ→ℝ) (D : ℝ)
    (ha:∀ l,0 ≤ a l) (hb:∀ l,0 ≤ b l) (hD: 0 ≤ D) (i : ℕ) :
    0 ≤ layerMajorant j L a b D i := by
  induction L generalizing i with
  | zero => exact mul_nonneg hD (spike_nonneg _ _)
  | succ L ih =>
    exact add_nonneg (mul_nonneg (ha L) (ih i))
      (mul_nonneg (hb L) (mean_nonneg_local i _ ih))

theorem recurrence_majorized (d : ℕ→ℕ→ℝ) (j L : ℕ) (a b : ℕ→ℝ) (D : ℝ)
    (ha:∀ l,0 ≤ a l) (hb:∀ l,0 ≤ b l)
    (h0:∀ i,d 0 i ≤ D*spike j i)
    (hs:∀ l < L,∀ i,d (l+1) i ≤ a l*d l i+b l*mean i (d l)) :
    ∀ i,d L i ≤ layerMajorant j L a b D i := by
  induction L with
  | zero => exact h0
  | succ L ih =>
    have h := ih (fun l hl=>hs l (by omega))
    intro i
    apply (hs L (by omega) i).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (ha L))
      (mul_le_mul_of_nonneg_left (mean_mono_local i _ _ (fun k _=>h k)) (hb L))

def coeffBudget (L : ℕ) (a b : ℕ→ℝ) (D : ℝ) : ℝ :=
  D*∏ l∈Finset.range L,(a l+2*b l)
theorem coeffBudget_nonneg (L : ℕ) (a b : ℕ→ℝ) (D : ℝ)
    (ha:∀ l,0 ≤ a l) (hb:∀ l,0 ≤ b l) (hD: 0 ≤ D) :
    0 ≤ coeffBudget L a b D := by
  unfold coeffBudget
  apply mul_nonneg hD
  exact Finset.prod_nonneg (fun l _=>by linarith [ha l,hb l])
theorem coeffBudget_succ (L : ℕ) (a b : ℕ→ℝ) (D : ℝ) :
    coeffBudget (L+1) a b D=(a L+2*b L)*coeffBudget L a b D := by
  unfold coeffBudget
  rw [Finset.prod_range_succ]
  ring

-- Max with one is essential: a harmonic tail can be less than one.
def safeTail (j k i : ℕ) : ℝ :=
  if j ≤ i then (max 1 (harmonicTail j i))^k/N i else 0
theorem safeTail_nonneg (j k i : ℕ) : 0 ≤ safeTail j k i := by
  unfold safeTail
  split
  · exact div_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (N_pos _).le
  · exact le_rfl
theorem safeTail_inc (j k i : ℕ) : safeTail j k i ≤ safeTail j (k+1) i := by
  unfold safeTail
  split
  · apply div_le_div_of_nonneg_right _ (N_pos _).le
    rw [pow_succ]
    nlinarith [le_max_left (1: ℝ) (harmonicTail j i),
      pow_nonneg (le_trans zero_le_one (le_max_left (1: ℝ) (harmonicTail j i))) k]
  · exact le_rfl
theorem safeTail_base (j k i : ℕ) :
    (if j ≤ i then 1/N i else 0) ≤ safeTail j k i := by
  induction k with
  | zero=>simp [safeTail]
  | succ k ih=>exact ih.trans (safeTail_inc j k i)
theorem safeTail_mean (j k i : ℕ) :
    mean i (safeTail j k) ≤ safeTail j (k+1) i := by
  by_cases hj: j ≤ i
  · unfold mean safeTail
    rw [if_pos hj]
    apply div_le_div_of_nonneg_right _ (N_pos i).le
    calc
      _ ≤ ∑ t∈mask i,(max 1 (harmonicTail j i))^k*(if j ≤ t then 1/N t else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht' : t ≤ i := by simpa [mask,Nat.lt_succ_iff] using ht
        by_cases h: j ≤ t
        · rw [if_pos h,if_pos h,←mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
              (max_le_max le_rfl (harmonicTail_mono j ht')) _) (N_pos _).le
        · simp [h]
      _ = (max 1 (harmonicTail j i))^k*harmonicTail j i := by
        rw [←Finset.mul_sum]; rfl
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _)
          (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  · have hz : ∀ t∈mask i,safeTail j k t=0 := by
      intro t ht
      have ht' : t ≤ i := by simpa [mask,Nat.lt_succ_iff] using ht
      simp [safeTail,show ¬j ≤ t by omega]
    unfold mean
    rw [Finset.sum_eq_zero hz]
    simp [safeTail,hj]

theorem majorant_tail (j k : ℕ) (a b : ℕ→ℝ) (D : ℝ)
    (ha:∀ l,0 ≤ a l) (hb:∀ l,0 ≤ b l) (hD: 0 ≤ D) :
    ∀ i,layerMajorant j (k+1) a b D i ≤ 
      coeffBudget (k+1) a b D*(spike j i+safeTail j k i) := by
  induction k with
  | zero =>
    intro i
    have hm : mean i (fun t=>D*spike j t) ≤ D*safeTail j 0 i := by
      rw [mean_scale_local,mean_spike]
      exact mul_le_mul_of_nonneg_left (safeTail_base _ _ _) hD
    change a 0*(D*spike j i)+b 0*mean i (fun t=>D*spike j t) ≤ _
    have h1 := mul_le_mul_of_nonneg_left hm (hb 0)
    rw [coeffBudget_succ]
    simp only [coeffBudget,Finset.range_zero,Finset.prod_empty,mul_one]
    nlinarith [mul_nonneg (mul_nonneg (ha 0) hD) (safeTail_nonneg j 0 i),
      mul_nonneg (mul_nonneg (hb 0) hD) (spike_nonneg j i),
      mul_nonneg (mul_nonneg (hb 0) hD) (safeTail_nonneg j 0 i)]
  | succ k ih =>
    intro i
    let C := coeffBudget (k+1) a b D
    have hC : 0 ≤ C := coeffBudget_nonneg _ _ _ _ ha hb hD
    have hmean := mean_mono_local i _ _ (fun t _=>ih t)
    rw [mean_scale_local,mean_add_local,mean_spike] at hmean
    have hmean' := hmean.trans (mul_le_mul_of_nonneg_left
      (add_le_add (safeTail_base j (k+1) i) (safeTail_mean j k i)) hC)
    have hd := (ih i).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (safeTail_inc j k i) _) hC)
    change a (k+1)*layerMajorant j (k+1) a b D i+
      b (k+1)*mean i (layerMajorant j (k+1) a b D) ≤ _
    rw [coeffBudget_succ]
    have h1 := mul_le_mul_of_nonneg_left hd (ha (k+1))
    have h2 := mul_le_mul_of_nonneg_left hmean' (hb (k+1))
    dsimp [C] at *
    nlinarith [mul_nonneg (mul_nonneg (hb (k+1)) hC) (spike_nonneg j i)]

theorem recurrence_sharp_tail (d : ℕ→ℕ→ℝ) (j k : ℕ)
    (a b : ℕ→ℝ) (D : ℝ) (ha:∀ l,0 ≤ a l) (hb:∀ l,0 ≤ b l) (hD: 0 ≤ D)
    (h0:∀ i,d 0 i ≤ D*spike j i)
    (hs:∀ l < k+1,∀ i,d (l+1) i ≤ a l*d l i+b l*mean i (d l))
    (i : ℕ) (hi: j < i) :
    d (k+1) i ≤ coeffBudget (k+1) a b D*(max 1 (harmonicTail j i))^k/N i := by
  have h := (recurrence_majorized d j (k+1) a b D ha hb h0 hs i).trans
    (majorant_tail j k a b D ha hb hD i)
  simpa [spike,show i ≠ j by omega,safeTail,hi.le,mul_div_assoc] using h

theorem safeTail_le_envelope (j k i : ℕ) :
    safeTail j k i ≤ envelope k i := by
  unfold safeTail envelope
  split
  · apply div_le_div_of_nonneg_right _ (N_pos _).le
    exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
      (max_le (harmonic_one_le i) (harmonicTail_le_harmonic j i)) _
  · exact envelope_nonneg _ _

theorem recurrence_uniform (d : ℕ→ℕ→ℝ) (j k : ℕ)
    (a b : ℕ→ℝ) (D : ℝ) (ha:∀ l,0 ≤ a l) (hb:∀ l,0 ≤ b l) (hD: 0 ≤ D)
    (h0:∀ i,d 0 i ≤ D*spike j i)
    (hs:∀ l < k+1,∀ i,d (l+1) i ≤ a l*d l i+b l*mean i (d l))
    (i : ℕ) (hi: j < i) :
    d (k+1) i ≤ coeffBudget (k+1) a b D*envelope k i := by
  have h := (recurrence_majorized d j (k+1) a b D ha hb h0 hs i).trans
    (majorant_tail j k a b D ha hb hD i)
  simp [spike,show i ≠ j by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_left (safeTail_le_envelope j k i)
    (coeffBudget_nonneg _ _ _ _ ha hb hD))

end
end LTIntRelease.Literature.ModernCausal.Hardy
