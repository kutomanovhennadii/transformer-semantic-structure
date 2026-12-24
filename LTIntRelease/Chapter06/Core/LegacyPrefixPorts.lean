/- Formation and reuse of semantic structures.
In the paper: Appendices G.3, G.5.
Related paper statements: Proposition 828, Corollary 829, Corollary 841. -/
import LTIntRelease.Chapter06.Core.LegacyRead

import LTIntRelease.Chapter06.Core.LegacyFixedRole

import LTIntRelease.Chapter06.Core.LiveChainCertificate

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

section Split

variable {P F : Type*} [DecidableEq P] [NormedAddCommGroup F] [NormedSpace ℝ F]

def prefixPortMass (s : Finset P) (score : P→ℝ) : ℝ :=
  ∑ p∈s,Real.exp (score p)

def prefixPortValue (s : Finset P) (score : P→ℝ) (value : P→F) : F :=
  (prefixPortMass s score)⁻¹ • ∑ p∈s,Real.exp (score p) • value p

def prefixPortLogMass (s : Finset P) (score : P→ℝ) : ℝ :=
  Real.log (prefixPortMass s score)

def prefixMixWeight (l r : ℝ) : ℝ :=
  Real.exp l/(Real.exp l+Real.exp r)

def prefixMix (l r : ℝ) (z v : F) : F :=
  prefixMixWeight l r • z+(1-prefixMixWeight l r) • v

theorem prefix_port_mass_pos (s : Finset P) (score : P→ℝ) (hs : s.Nonempty) :
    0<prefixPortMass s score := by
  unfold prefixPortMass
  obtain ⟨p,hp⟩ := hs
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (fun i _=>(Real.exp_pos _).le) hp)

theorem prefix_port_bounds (s : Finset P) (score : P→ℝ) (value : P→F)
    (hs : s.Nonempty) (b R : ℝ)
    (hb : ∀ p∈s,|score p|≤b) (hR : ∀ p∈s,‖value p‖≤R) :
    |prefixPortLogMass s score|≤b+Real.log s.card ∧
      ‖prefixPortValue s score value‖≤R := by
  have hm := prefix_port_mass_pos s score hs
  have hcard : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hb0 : 0≤b := by
    obtain ⟨p,hp⟩ := hs
    exact (abs_nonneg _).trans (hb p hp)
  have hL : Real.exp (-b)≤prefixPortMass s score := by
    obtain ⟨p,hp⟩ := hs
    apply le_trans (Real.exp_le_exp.mpr ((abs_le.mp (hb p hp)).1))
    exact Finset.single_le_sum (fun i _=>(Real.exp_pos _).le) hp
  have hU : prefixPortMass s score≤(s.card:ℝ)*Real.exp b := by
    unfold prefixPortMass
    calc
      _≤∑ p∈s,Real.exp b := Finset.sum_le_sum
        (fun p hp=>Real.exp_le_exp.mpr (abs_le.mp (hb p hp)).2)
      _=_ := by simp [nsmul_eq_mul]
  have hln0 : 0≤Real.log s.card := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hs))
  have hlow := Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) hm hL
  have hupp := Real.strictMonoOn_log.monotoneOn hm (mul_pos hcard (Real.exp_pos _)) hU
  rw [Real.log_exp] at hlow
  rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne',Real.log_exp] at hupp
  constructor
  · exact abs_le.mpr ⟨by unfold prefixPortLogMass; linarith,by unfold prefixPortLogMass; linarith⟩
  · unfold prefixPortValue
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm.le)]
    calc
      _≤(prefixPortMass s score)⁻¹*∑ p∈s,‖Real.exp (score p) • value p‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm.le)
      _≤(prefixPortMass s score)⁻¹*∑ p∈s,Real.exp (score p)*R := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
        apply Finset.sum_le_sum
        intro p hp
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hR p hp) (Real.exp_pos _).le
      _=R := by rw [← Finset.sum_mul]; unfold prefixPortMass; field_simp [hm.ne']

-- The two groups are the actual mask intersection with the old prefix
-- and its complement. No assumption of independent query and prefix.

theorem actual_prefix_port_split (p s : Finset P) (score : P→ℝ) (value : P→F)
    (hdisj : Disjoint p s) (hp : p.Nonempty) (hs : s.Nonempty) :
    prefixPortValue (p∪s) score value=
      prefixMix (prefixPortLogMass p score) (prefixPortLogMass s score)
        (prefixPortValue p score value) (prefixPortValue s score value) := by
  have ha := prefix_port_mass_pos p score hp
  have hb := prefix_port_mass_pos s score hs
  have hm : prefixPortMass (p∪s) score=prefixPortMass p score+prefixPortMass s score := by
    unfold prefixPortMass
    exact Finset.sum_union hdisj
  have hsum := Finset.sum_union (f:=fun i=>Real.exp (score i) • value i) hdisj
  unfold prefixMix prefixMixWeight prefixPortLogMass
  rw [Real.exp_log ha,Real.exp_log hb]
  unfold prefixPortValue
  rw [hm,hsum,smul_add,smul_smul,smul_smul]
  congr 2 <;> field_simp [ha.ne',hb.ne',(add_pos ha hb).ne'] <;> ring

theorem prefix_mix_weight_range (l r : ℝ) :
    0≤prefixMixWeight l r ∧ prefixMixWeight l r≤1 := by
  unfold prefixMixWeight
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_pos r])⟩

theorem prefix_mix_weight_derivative (l r : ℝ) :
    HasDerivAt (fun x=>prefixMixWeight x r)
      (prefixMixWeight l r*(1-prefixMixWeight l r)) l := by
  unfold prefixMixWeight
  convert (Real.hasDerivAt_exp l).div ((Real.hasDerivAt_exp l).add_const (Real.exp r))
    (by positivity : Real.exp l+Real.exp r≠0) using 1
  field_simp [(show Real.exp l+Real.exp r≠0 by positivity)] <;> ring

theorem prefix_mix_derivative_bound (l r : ℝ) :
    |deriv (fun x=>prefixMixWeight x r) l|≤1/4 := by
  rw [(prefix_mix_weight_derivative l r).deriv]
  obtain ⟨h0,h1⟩ := prefix_mix_weight_range l r
  rw [abs_of_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))]
  nlinarith [sq_nonneg (prefixMixWeight l r-1/2)]

theorem prefix_mix_weight_lipschitz (l l' r : ℝ) :
    |prefixMixWeight l r-prefixMixWeight l' r|≤|l-l'|/4 := by
  have hd : Differentiable ℝ (fun x=>prefixMixWeight x r) :=
    fun x=>(prefix_mix_weight_derivative x r).differentiableAt
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _=>hd x)
    (fun x _=>by simpa only [Real.norm_eq_abs] using prefix_mix_derivative_bound x r)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ l') (Set.mem_univ l)
  simpa [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using h

end Split

section Reconstruction

variable {Ω X : Type*} {Z M Q : ℕ→Type*}

variable (initial : X→Z 0)

variable (query : ∀ j,X→Z j→Q j)

variable (oldResponse : ∀ j,Ω→Q j→M j)

variable (updateSuffix : ∀ j,X→Z j→M j→Z (j+1))

-- Z j is the complete suffix-only live state (all positions and caches).
-- M j is one marked old-prefix aggregate; multiple simultaneous heads
-- may be scheduled in any topological order while preserving old Z.

def prefixPhysicalRun (w : Ω) (x : X) : (j : ℕ)→Z j
  | 0=>initial x
  | j+1=>
    let z := prefixPhysicalRun w x j
    updateSuffix j x z (oldResponse j w (query j x z))

def prefixReconstruct (x : X) (m : ∀ j,M j) : (j : ℕ)→Z j
  | 0=>initial x
  | j+1=>updateSuffix j x (prefixReconstruct x m j) (m j)

def actualPrefixMessage (w : Ω) (x : X) (j : ℕ) : M j :=
  oldResponse j w (query j x (prefixPhysicalRun initial query oldResponse updateSuffix w x j))

theorem actual_prefix_reconstruct (w : Ω) (x : X) (j : ℕ) :
    prefixReconstruct initial updateSuffix x (actualPrefixMessage initial query oldResponse updateSuffix w x) j=
      prefixPhysicalRun initial query oldResponse updateSuffix w x j := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change updateSuffix j x (prefixReconstruct initial updateSuffix x
      (actualPrefixMessage initial query oldResponse updateSuffix w x) j)
      (actualPrefixMessage initial query oldResponse updateSuffix w x j)=_
    rw [ih]
    rfl

/- Paper: Proposition 828 "At which step the responses diverge" (Appendix G.3). -/
theorem prefix_reconstruct_eq_of_equal_ports (x : X) (a b : ∀ j,M j) (J : ℕ)
    (he : ∀ j<J,a j=b j) :
    prefixReconstruct initial updateSuffix x a J=prefixReconstruct initial updateSuffix x b J := by
  induction J with
  | zero=>rfl
  | succ J ih=>
    change updateSuffix J x (prefixReconstruct initial updateSuffix x a J) (a J)=
      updateSuffix J x (prefixReconstruct initial updateSuffix x b J) (b J)
    rw [ih (fun j hj=>he j (by omega)),he J (by omega)]

/- Paper: Proposition 828 "At which step the responses diverge" (Appendix G.3);
   Corollary 829 "First access to old memory" (Appendix G.3). -/
theorem actual_prefix_all_routes (readout : X→Z J→ℝ) (w v : Ω) (x : X)
    (he : ∀ j<J,actualPrefixMessage initial query oldResponse updateSuffix w x j=
      actualPrefixMessage initial query oldResponse updateSuffix v x j) :
    readout x (prefixPhysicalRun initial query oldResponse updateSuffix w x J)=
      readout x (prefixPhysicalRun initial query oldResponse updateSuffix v x J) := by
  rw [← actual_prefix_reconstruct initial query oldResponse updateSuffix w x J,
    ← actual_prefix_reconstruct initial query oldResponse updateSuffix v x J]
  exact congrArg (readout x) (prefix_reconstruct_eq_of_equal_ports initial updateSuffix x _ _ J he)

end Reconstruction

section Collective

variable {Ω U : Type*} {J : ℕ} {Y : Fin J→Type*}

variable (u0 : U) (S : ∀ j,Ω→U×U→Y j)

open scoped Classical in

def collectivelySeparate (w : Ω) (j : Fin J) (x : U×U) : Y j :=
  if sep : ∃ r : Fin 3,roleSep u0 S j w r then S j w x else S j w (u0,u0)

theorem collective_all_separate (w : Ω) :
    sepWorld u0 (fun j w x=>collectivelySeparate u0 S w j x) w := by
  classical
  intro j
  by_cases h : ∃ r : Fin 3,roleSep u0 S j w r
  · exact ⟨h.choose,fun x=>by simpa [collectivelySeparate,h] using h.choose_spec x⟩
  · exact ⟨0,fun x=>by simp [collectivelySeparate,h]⟩

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem collective_preserves_separate (w : Ω) (j : Fin J) (x : U×U)
    (h : ∃ r : Fin 3,roleSep u0 S j w r) :
    collectivelySeparate u0 S w j x=S j w x := by
  classical
  simp [collectivelySeparate,h]

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem collective_uses_natural_value (w : Ω) (j : Fin J) (x : U×U) :
    ∃ x' : U×U,collectivelySeparate u0 S w j x=S j w x' := by
  classical
  by_cases h : ∃ r : Fin 3,roleSep u0 S j w r
  · exact ⟨x,by simp [collectivelySeparate,h]⟩
  · exact ⟨(u0,u0),by simp [collectivelySeparate,h]⟩

-- The query is the actual query for fixed B and fixed prefix cache.
-- Its factorization through one role would imply the response factor.

theorem joint_response_forces_joint_query {Q : Type*}
    (j : Fin J) (w : Ω) (q : U×U→Q) (r : Q→Y j)
    (hactual : ∀ x,S j w x=r (q x))
    (hjoint : ¬∃ role : Fin 3,roleSep u0 S j w role) :
    ¬∃ role : Fin 3,∀ x,q x=q (roleAddress u0 role (roleIndex u0 role x)) := by
  rintro ⟨role,hr⟩
  apply hjoint
  refine ⟨role,fun x=>?_⟩
  rw [hactual,hactual,hr x]

-- Strict ordinary risk worsening once the pointwise lower bound
-- is applied to the actual collective replacement.

end Collective

end

end LTIntRelease.LTInt.P05

