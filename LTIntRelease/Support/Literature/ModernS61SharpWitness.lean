/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernProgramSimulation

namespace LTIntRelease.Literature.ModernCausal.S61.SharpWitness
open scoped BigOperators
open Classical Hardy DenseHeads DenseDecoder AnchorSimulation ReferenceBlocks ProgramSimulation LocalMaps
noncomputable section

-- One signal register and one constant anchor, genuine fixed pre-RMSNorm
-- RoPE blocks (Q=K=0), no FF contribution. BOS is a distinct token.
def spec : MeanSpec 1 := ⟨fun _ _=>1,fun _=>0⟩
def program (L : ℕ) : Program 1 := ⟨L,fun _=>.mean spec⟩
def embed (a : Option Bool) : V 1 := fun _=>if a=some true then 1 else 0
def rawModel (L : ℕ) : Model (Option Bool) Bool 2 :=
  compileModel (program L) embed (fun _=>0) 1 zero_lt_one 0
def model (L : ℕ) : Model (Option Bool) Bool 2 :=
  {rawModel L with readout:=fun b=>if b then (rawModel L).readout true else constant 0}

def pulse (j : ℕ) : ℕ→Option Bool :=
  fun i=>if i=0 then none else some (decide (i=j))
def baseline : ℕ→Option Bool := fun i=>if i=0 then none else some false
theorem pulse_edit (j : ℕ) : Edit (pulse j) baseline j := by
  intro i hi
  simp [pulse,baseline,hi]

def gain (x : ℝ) : ℝ := rho 1 1 (fun _ : Fin 1=>x)
def step (u : ℕ→ℝ) (i : ℕ) : ℝ := u i+mean i (fun t=>gain (u t)*u t)
def evol (j : ℕ) : ℕ→ℕ→ℝ
  | 0=>spike j
  | l+1=>step (evol j l)

theorem gain_pos (x : ℝ) : 0<gain x := (rho_range 1 1 zero_lt_one _).1
theorem gain_le_one (x : ℝ) : gain x≤1 := (rho_range 1 1 zero_lt_one _).2
theorem mean_const (i : ℕ) (c : ℝ) : mean i (fun _=>c)=c := by
  unfold mean
  simp [card_mask,ne_of_gt (N_pos i)]

theorem evol_nonneg (j l i : ℕ) : 0≤evol j l i := by
  induction l generalizing i with
  | zero=>exact spike_nonneg _ _
  | succ l ih=>
    exact add_nonneg (ih i) (mean_nonneg_local _ _ (fun t=>mul_nonneg (gain_pos _).le (ih t)))

theorem evol_bound (j l i : ℕ) : evol j l i≤(2:ℝ)^l := by
  induction l generalizing i with
  | zero=>by_cases h:i=j <;> simp [evol,spike,h]
  | succ l ih=>
    have hterm : ∀ t,gain (evol j l t)*evol j l t≤(2:ℝ)^l := by
      intro t
      exact (show gain (evol j l t)*evol j l t≤evol j l t by
        simpa using mul_le_mul_of_nonneg_right (gain_le_one (evol j l t)) (evol_nonneg j l t)).trans (ih t)
    have hm:=mean_mono_local i _ (fun _=>(2:ℝ)^l) (fun t _=>hterm t)
    rw [mean_const] at hm
    change evol j l i+mean i (fun t=>gain (evol j l t)*evol j l t)≤_
    rw [pow_succ]
    linarith [ih i]

def radiusL (L : ℕ) : ℝ := Real.sqrt ((1+((2:ℝ)^L)^2)/2+1)
def lowerGain (L : ℕ) : ℝ := baseDen 1 1/radiusL L
theorem radiusL_pos (L : ℕ) : 0<radiusL L := by unfold radiusL; positivity
theorem lowerGain_pos (L : ℕ) : 0<lowerGain L :=
  div_pos (baseDen_pos _ _ zero_lt_one) (radiusL_pos L)

theorem evol_cube (j l L i : ℕ) (hl:l≤L) :
    Cube ((2:ℝ)^L) (fun _ : Fin 1=>evol j l i) := by
  intro c
  rw [abs_of_nonneg (evol_nonneg j l i)]
  exact (evol_bound j l i).trans (pow_le_pow_right₀ (by norm_num) hl)

theorem den_evol_le (j l L i : ℕ) (hl:l≤L) :
    den 1 1 (fun _ : Fin 1=>evol j l i)≤radiusL L := by
  have h:=den_upper 1 1 ((2:ℝ)^L) zero_lt_one (by positivity) _ (evol_cube j l L i hl)
  simpa [radiusL,one_add_one_eq_two] using h

theorem gain_lower (j l L i : ℕ) (hl:l≤L) :
    lowerGain L≤gain (evol j l i) := by
  unfold lowerGain gain rho
  exact div_le_div_of_nonneg_left (baseDen_pos _ _ zero_lt_one).le
    (den_pos _ _ zero_lt_one _) (den_evol_le j l L i hl)

theorem evol_lower (j l L i : ℕ) (hl:l≤L) :
    (lowerGain L)^l*avgPower l (spike j) i≤evol j l i := by
  induction l generalizing i with
  | zero=>simp [evol,avgPower]
  | succ l ih=>
    have hlt:l≤L:=by omega
    have hterm : ∀ t,(lowerGain L)*((lowerGain L)^l*avgPower l (spike j) t)≤
        gain (evol j l t)*evol j l t := by
      intro t
      exact (mul_le_mul_of_nonneg_left (ih t hlt) (lowerGain_pos L).le).trans
        (mul_le_mul_of_nonneg_right (gain_lower j l L t hlt) (evol_nonneg j l t))
    have hm:=mean_mono_local i _ _ (fun t _=>hterm t)
    rw [mean_scale_local,mean_scale_local] at hm
    change (lowerGain L)^(l+1)*mean i (avgPower l (spike j))≤_
    unfold evol step
    rw [pow_succ,mul_comm ((lowerGain L)^l),mul_assoc]
    exact hm.trans (le_add_of_nonneg_left (evol_nonneg j l i))

-- Shift the pulse from raw position zero to content position one. One
-- extra prefix element costs at most a factor two per averaging layer.
theorem avgPower_shift (l i : ℕ) :
    (1/2:ℝ)^l*avgPower l (spike 0) i≤avgPower l (spike 1) (i+1) := by
  induction l generalizing i with
  | zero=>simp [avgPower,spike]
  | succ l ih=>
    let f:=avgPower l (spike 1)
    let g:=avgPower l (spike 0)
    let c:=(1/2:ℝ)^l
    have hf:∀ t,0≤f t:=avgPower_nonneg _ _ (spike_nonneg _)
    have hg:∀ t,0≤g t:=avgPower_nonneg _ _ (spike_nonneg _)
    have hs : c*(∑ t∈mask i,g t)≤∑ t∈mask (i+1),f t := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ t∈mask i,f (t+1) := Finset.sum_le_sum (fun t _=>ih t)
        _ ≤ _ := by
          unfold mask
          rw [Finset.sum_range_succ' f (i+1)]
          linarith [hf 0]
    have hn : N (i+1)≤2*N i := by unfold N; push_cast; nlinarith
    have hp:0≤c*(∑ t∈mask i,g t) := mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _=>hg t))
    change (1/2:ℝ)^(l+1)*mean i g≤ mean (i+1) f
    unfold mean
    calc
      _ = (c*(∑ t∈mask i,g t))/(2*N i) := by
        unfold c
        rw [pow_succ]
        ring
      _ ≤ (c*(∑ t∈mask i,g t))/N (i+1) :=
        div_le_div_of_nonneg_left hp (N_pos _) hn
      _ ≤ _ := div_le_div_of_nonneg_right hs (N_pos _).le

theorem actual_step_scalar (u : ℕ→ℝ) :
    actualStep (.mean spec) 1 1 1 (fun i (_ : Fin 1)=>u i)=fun i _=>step u i := by
  funext i a
  unfold actualStep afterMean decodedMean affineValue spec step gain
  simp

theorem actual_pulse (L j l : ℕ) (hj:0<j) (hl:l≤L) :
    actualStates (program L) 1 0 (fun i=>embed (pulse j i)) l=fun i _=>evol j l i := by
  induction l with
  | zero=>
    funext i a
    by_cases h:i=0
    · subst i; simp [actualStates,embed,pulse,evol,spike,show 0≠j by omega]
    · simp [actualStates,embed,pulse,evol,spike,h]
  | succ l ih=>
    have h:l<L:=by omega
    have he:=ih (by omega)
    simp only [actualStates,dif_pos (show l<(program L).depth from h),he]
    have hq : BOSCode.q 0=1 := by norm_num [BOSCode.q,N]
    have hN : N 0=1 := by norm_num [N]
    change actualStep (.mean spec) 1 (BOSCode.q 0) (N 0) (fun i _=>evol j l i)=_
    rw [hq,hN,actual_step_scalar]
    rfl

theorem actual_baseline (L l : ℕ) (hl:l≤L) :
    actualStates (program L) 1 0 (fun i=>embed (baseline i)) l=fun _ _=>0 := by
  induction l with
  | zero=>funext i a; by_cases h:i=0 <;> simp [actualStates,embed,baseline,h]
  | succ l ih=>
    have h:l<L:=by omega
    have he:=ih (by omega)
    simp only [actualStates,dif_pos (show l<(program L).depth from h),he]
    have hq:BOSCode.q 0=1:=by norm_num [BOSCode.q,N]
    have hN:N 0=1:=by norm_num [N]
    change actualStep (.mean spec) 1 (BOSCode.q 0) (N 0) (fun _ _=>0)=_
    rw [hq,hN,actual_step_scalar]
    funext i a
    simp [step,mean]

theorem model_states (L : ℕ) (s : ℕ→Option Bool) (l : ℕ) :
    states (model L) s l=states (rawModel L) s l := by
  induction l with
  | zero=>rfl
  | succ l ih=>
    by_cases h:l<L
    · rw [states,dif_pos (show l<(model L).depth from h),ih,states,
        dif_pos (show l<(rawModel L).depth from h)]
      rfl
    · rw [states,dif_neg (show ¬l<(model L).depth from h),ih,states,
        dif_neg (show ¬l<(rawModel L).depth from h)]

theorem model_true (L : ℕ) (s : ℕ→Option Bool) (i : ℕ) :
    logits (model L) s i true=logits (rawModel L) s i true := by
  unfold logits
  rw [show (model L).depth=(rawModel L).depth from rfl,model_states]
  rfl

theorem model_false (L : ℕ) (s : ℕ→Option Bool) (i : ℕ) :
    logits (model L) s i false=0 := rfl

theorem pulse_logit (L j i : ℕ) (hj:0<j) :
    logits (model L) (pulse j) i true=
      evol j L i/den 1 1 (fun _ : Fin 1=>evol j L i) := by
  rw [model_true]
  unfold rawModel
  rw [compile_logits,show (program L).depth=L from rfl,actual_pulse L j L hj le_rfl]
  norm_num [BOSCode.q,N]

theorem baseline_logit (L i : ℕ) :
    logits (model L) baseline i true=0 := by
  rw [model_true]
  unfold rawModel
  rw [compile_logits,show (program L).depth=L from rfl,actual_baseline L L le_rfl]
  simp

-- N=i+1 is the content length; raw length=N+1 includes BOS.
-- The lower bound is for a logit GAP (false logit is exactly zero).
def lowerConstant (k : ℕ) : ℝ :=
  (lowerGain (k+1)/2)^(k+1)/(((Nat.factorial k:ℕ):ℝ)*radiusL (k+1))

theorem lowerConstant_pos (k : ℕ) : 0<lowerConstant k := by
  unfold lowerConstant
  have hF:(0:ℝ)<Nat.factorial k:=by exact_mod_cast Nat.factorial_pos k
  exact div_pos (pow_pos (div_pos (lowerGain_pos _) two_pos) _) (mul_pos hF (radiusL_pos _))

theorem modern_matching_order (k i : ℕ) (hi:0< i) :
    lowerConstant k*envelope k i≤
      (logits (model (k+1)) (pulse 1) (i+1) true-
        logits (model (k+1)) (pulse 1) (i+1) false)-
      (logits (model (k+1)) baseline (i+1) true-
        logits (model (k+1)) baseline (i+1) false) := by
  rw [model_false,model_false,baseline_logit,sub_zero,sub_zero,sub_zero,
    pulse_logit _ _ _ (by decide)]
  let L:=k+1
  have hG:0<lowerGain L:=lowerGain_pos L
  have hB:0<radiusL L:=radiusL_pos L
  have hF:(0:ℝ)<Nat.factorial k:=by exact_mod_cast Nat.factorial_pos k
  have h1:=avgPower_lower k i
  have h2:=avgPower_shift L i
  have h3:=evol_lower 1 L L (i+1) le_rfl
  have h4: (lowerGain L/2)^L*(envelope k i/(Nat.factorial k:ℝ))≤evol 1 L (i+1) := by
    calc
      _ = (lowerGain L)^L*((1/2:ℝ)^L*(envelope k i/(Nat.factorial k:ℝ))) := by simp only [div_pow,one_pow]; ring
      _ ≤ (lowerGain L)^L*((1/2:ℝ)^L*avgPower L (spike 0) i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ ≤ (lowerGain L)^L*avgPower L (spike 1) (i+1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h3
  have h5:=den_evol_le 1 L L (i+1) le_rfl
  have hd:=den_pos 1 1 zero_lt_one (fun _ : Fin 1=>evol 1 L (i+1))
  calc
    _ = ((lowerGain L/2)^L*(envelope k i/(Nat.factorial k:ℝ)))/radiusL L := by
      unfold lowerConstant L
      ring
    _ ≤ evol 1 L (i+1)/radiusL L := div_le_div_of_nonneg_right h4 hB.le
    _ ≤ _ := div_le_div_of_nonneg_left (evol_nonneg _ _ _) hd h5

end
end LTIntRelease.Literature.ModernCausal.S61.SharpWitness
