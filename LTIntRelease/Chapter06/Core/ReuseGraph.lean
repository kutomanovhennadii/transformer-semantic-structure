/- Formation and reuse of semantic structures.
In the paper: Sections 6.5, 6.6.
Related paper statements: Lemma 620, Theorem 625. -/
import LTIntRelease.Chapter06.Core.ActualReuse
import LTIntRelease.Support.LTabs.A01.Algebra

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section

-- An event may have a different physical port space from every other
-- event. This finite topological graph is instantiated with the complete
-- actual graph (including bypass edges), not a selected subgraph.
inductive FromMarked {n : ℕ} (parents : Fin n → Finset (Fin n))
    (marked : Set (Fin n)) : Fin n → Prop
  | root {i} : i ∈ marked → FromMarked parents marked i
  | step {i j} : j ∈ parents i → FromMarked parents marked j →
      FromMarked parents marked i

section Graph
variable {n : ℕ} {T X C : Type*} {V : Fin n → Type*}

-- The actual local map is allowed to be nonlinear. Its dependence is
-- exactly on the displayed physical parent ports and fixed parameters.
-- Context is fixed in the comparison. A source's response can be nonzero.
theorem non_descendant_fixed (parents : Fin n → Finset (Fin n))
    (marked : Set (Fin n)) (htop : ∀ i j, j ∈ parents i → j.val < i.val)
    (W : (i : Fin n) → T → X → C → V i)
    (op : (i : Fin n) → C → ((j : {j : Fin n // j ∈ parents i}) → V j.val) → V i)
    (hsource : ∀ i, parents i = ∅ → i ∉ marked →
      ∀ t t' x c,W i t x c=W i t' x c)
    (hlocal : ∀ i, parents i ≠ ∅ → ∀ t x c,
      W i t x c=op i c (fun j => W j.val t x c))
    (i : Fin n) (hi : ¬ FromMarked parents marked i) (t t' : T) (x : X) (c : C) :
    W i t x c=W i t' x c := by
  have aux : ∀ k : ℕ, ∀ j : Fin n, j.val=k →
      ¬ FromMarked parents marked j → W j t x c=W j t' x c := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj hjnot
      by_cases hs : parents j=∅
      · exact hsource j hs (fun hm => hjnot (.root hm)) t t' x c
      · rw [hlocal j hs t x c,hlocal j hs t' x c]
        congr 1
        funext l
        have hl : l.val.val<k := by rw [← hj]; exact htop j l.val l.property
        exact ih l.val.val hl l.val rfl
          (fun h => hjnot (.step l.property h))
  exact aux i.val i rfl hi

-- If an actual output changes with the fixed value, at least one of the
-- actual input ports changes. Nothing about small nonlinearities is used.
theorem changed_output_has_changed_input {P : Type*} {U : P → Type*} {Y : Type*}
    (op : ((j : P) → U j) → Y) (x y : (j : P) → U j)
    (hne : op x ≠ op y) :
    ∃ j, x j ≠ y j := by
  classical
  by_contra h
  push_neg at h
  exact hne (congrArg op (funext h))

end Graph

section Affine
variable {X S C H K : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [AddCommGroup H] [Module ℝ H]
  [AddCommGroup K] [Module ℝ K]

theorem weightedMean_linear (p : S → ℝ) (f : S → H) (L : H →ₗ[ℝ] K) :
    weightedMean p (fun s => L (f s)) = L (weightedMean p f) := by
  simp [weightedMean,map_sum,map_smul]

theorem weightedCenter_linear (p : S → ℝ) (f : S → H) (L : H →ₗ[ℝ] K) (s : S) :
    weightedCenter p (fun t => L (f t)) s = L (weightedCenter p f s) := by
  unfold weightedCenter
  rw [weightedMean_linear,map_sub]

theorem weightedCenter_affine (p : S → ℝ) (hp1 : ∑ s,p s=1)
    (f : S → H) (L : H →ₗ[ℝ] K) (b : K) (s : S) :
    weightedCenter p (fun t => L (f t)+b) s = L (weightedCenter p f s) := by
  unfold weightedCenter
  have he : weightedMean p (fun t => L (f t)+b) =
      L (weightedMean p f)+b := by
    unfold weightedMean
    simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hp1,one_smul]
    rw [map_sum]
    simp only [map_smul]
  rw [he,map_sub]
  exact add_sub_add_right_eq_sub _ _ _

theorem classAverage_linear (sigma : X → S) (mu : X → ℝ)
    (f : X → H) (L : H →ₗ[ℝ] K) (s : S) :
    classAverage sigma mu (fun x => L (f x)) s = L (classAverage sigma mu f s) := by
  unfold classAverage classSum
  rw [map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s <;> simp [he,map_smul]

-- Q in raw class/context coordinates; the corresponding weighted L2
-- embedding is the one proved in ActualReuse and WeightedHilbert.
def rawQ (sigma : X → S) (mu : X → ℝ) (nu : C → ℝ)
    (F : X → C → H) (s : S) (c : C) : H :=
  weightedCenter (classMass sigma mu)
    (fun t => classAverage sigma mu (fun x => weightedCenter nu (F x) c) t) s

theorem rawQ_affine (sigma : X → S) (mu : X → ℝ) (nu : C → ℝ)
    (hnu : ∑ c,nu c=1) (F : X → C → H) (L : H →ₗ[ℝ] K)
    (b : K) (s : S) (c : C) :
    rawQ sigma mu nu (fun x c => L (F x c)+b) s c =
      L (rawQ sigma mu nu F s c) := by
  classical
  unfold rawQ
  simp_rw [weightedCenter_affine nu hnu]
  simp_rw [classAverage_linear]
  exact weightedCenter_linear (classMass sigma mu)
    (fun t => classAverage sigma mu (fun x => weightedCenter nu (F x) c) t) L s

-- An affine map of the complete direct sum of inputs cannot
-- create a Q component. The zero condition is on every actual input;
-- for a direct sum use the coordinate projections and their injectivity.
theorem natural_birth_nonaffine (sigma : X → S) (mu : X → ℝ) (nu : C → ℝ)
    (hnu : ∑ c,nu c=1) (F : X → C → H) (Y : X → C → K)
    (hinput : ∀ s c,rawQ sigma mu nu F s c=0)
    (hout : ∃ s c,rawQ sigma mu nu Y s c≠0) :
    ¬ ∃ (L : H →ₗ[ℝ] K) (b : K),∀ x c,Y x c=L (F x c)+b := by
  rintro ⟨L,b,h⟩
  obtain ⟨s,c,hn⟩ := hout
  have he : Y = fun x c => L (F x c)+b := funext fun x => funext (h x)
  apply hn
  rw [he,rawQ_affine sigma mu nu hnu F L b s c,hinput s c,map_zero]

end Affine

section Bypass
variable {S H : Type*} [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- This is the norm-square bound for all unaffected ports in a full
-- marked direct sum; each port is charged exactly once.
theorem bypass_content_bound {P : Type*} [Fintype P] [DecidableEq P]
    (bypass : Finset P) (q : P → H) :
    ∑ i ∈ bypass, ‖q i‖^2 ≤ ∑ i, ‖q i‖^2 := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)

theorem fixed_value_constant_response (p : S → ℝ) (hp1 : ∑ s,p s=1)
    (v : H) : weightedCenter p (fun _ => v) = 0 := by
  funext s
  unfold weightedCenter weightedMean
  rw [← Finset.sum_smul,hp1,one_smul,sub_self]
  rfl

-- Exact classification for an unmarked bypass: all fixed-value rows
-- have the natural response, so its whole class contrast is regeneration.
/- Paper: Lemma 620 "Bypass" (Section 6.5). -/
theorem bypass_all_regeneration (p : S → ℝ) (row : S → H)
    (m : Option S → S → H) (h : ∀ t s,m t s=row s) :
    ∀ t,weightedRMS p (weightedCenter p (m t)) =
      weightedRMS p (weightedCenter p row) := by
  intro t
  rw [show m t=row from funext (h t)]

end Bypass

section Suffix
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- K is Q composed with the SAME real suffix on both arguments. It is
-- permitted to be nonlinear. λ is its actual secant at this deletion,
-- not a global Lipschitz constant and not a fitted coefficient.
def secantGain (K : E → H) (z v : E) : ℝ :=
  ‖K z-K (z-v)‖/‖v‖

/- Paper: Theorem 625 "Use on the complete live boundary" (Section 6.6). -/
theorem suffix_budget (K : E → H) (z v : E) (target : H)
    (e : ℝ) (he : ‖K z-target‖≤e)
    (hg : ‖K (z-v)‖<‖target‖-e) :
    0<‖v‖ ∧ 0<secantGain K z v ∧
      (‖target‖-e-‖K (z-v)‖)/secantGain K z v≤‖v‖ := by
  have htri := norm_add_le (K z-K (z-v)) (K (z-v))
  rw [sub_add_cancel] at htri
  have htarget := value_norm_lower target (K z)
  rw [norm_sub_rev] at htarget
  have hgap : ‖target‖-e-‖K (z-v)‖≤‖K z-K (z-v)‖ := by linarith
  have hv : 0<‖v‖ := by
    by_contra hn
    have hz : v=0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg _))
    rw [hz,sub_zero] at hg
    rw [hz,sub_zero,sub_self,norm_zero] at hgap
    linarith
  have hd : 0<‖K z-K (z-v)‖ := by linarith
  have hl : 0<secantGain K z v := div_pos hd hv
  refine ⟨hv,hl,?_⟩
  apply (div_le_iff₀ hl).mpr
  unfold secantGain
  have heq : ‖v‖*(‖K z-K (z-v)‖/‖v‖)=‖K z-K (z-v)‖ := by field_simp [hv.ne']
  rw [heq]
  exact hgap

-- The actual projected difference aligns with the external constructor
-- up to e+γ, and the directional effect has the stated lower bound.
theorem suffix_output_certificate (K : E → H) (z v : E)
    (target : H) (e : ℝ) (he : ‖K z-target‖≤e)
    (hg : ‖K (z-v)‖<‖target‖-e) :
    ‖K z‖-⟪‖K z‖⁻¹ • K z,K (z-v)⟫_ℝ ≥
      ‖target‖-e-‖K (z-v)‖ ∧
      ‖K z-K (z-v)-target‖≤e+‖K (z-v)‖ := by
  have ht := value_norm_lower target (K z)
  rw [norm_sub_rev] at ht
  have hy : 0<‖K z‖ := by linarith [norm_nonneg (K (z-v))]
  refine ⟨regeneration_gap (K z) (K (z-v)) target hy e ‖K (z-v)‖ he le_rfl,?_⟩
  have H := norm_add_le (K z-target) (-K (z-v))
  rw [norm_neg] at H
  have hx : K z-K (z-v)-target=(K z-target)+(-K (z-v)) := by abel
  rw [hx]
  linarith

/- Paper: Theorem 625 "Use on the complete live boundary" (Section 6.6). -/
theorem suffix_reuse_chain (K : E → H) (z v vval : E) (target : H)
    (e rho : ℝ) (he : ‖K z-target‖≤e)
    (hr : 0≤rho) (hval : ‖v-vval‖≤rho)
    (hl : 0<secantGain K z v)
    (hgap : secantGain K z v*rho+‖K (z-v)‖<‖target‖-e) :
    ‖v‖≥(‖target‖-e-‖K (z-v)‖)/secantGain K z v ∧
    ‖vval‖≥(‖target‖-e-‖K (z-v)‖)/secantGain K z v-rho ∧
    0<‖vval‖ := by
  have hg : ‖K (z-v)‖<‖target‖-e := by
    linarith [mul_nonneg hl.le hr]
  have hb := (suffix_budget K z v target e he hg).2.2
  have hval' := value_norm_lower v vval
  have hpos : rho<(‖target‖-e-‖K (z-v)‖)/secantGain K z v := by
    apply (lt_div_iff₀ hl).mpr
    linarith [show rho*secantGain K z v=secantGain K z v*rho from mul_comm _ _]
  exact ⟨hb,by linarith,by linarith⟩

-- Neutral early value deletion at boundary k, not deletion
-- of the whole upper component at the same boundary (two different tests).
/- Paper: Theorem 625 "Use on the complete live boundary" (Section 6.6). -/
theorem suffix_early_deletion_positive (K : E → H) (z v vminus : E)
    (target : H) (e rho0 : ℝ) (he : ‖K z-target‖≤e)
    (hr : 0≤rho0) (hminus : ‖vminus‖≤rho0)
    (hl : 0<secantGain K z v)
    (hgap : secantGain K z v*rho0+‖K (z-v)‖<‖target‖-e) :
    0<‖v‖-⟪‖v‖⁻¹ • v,vminus⟫_ℝ := by
  have hg : ‖K (z-v)‖<‖target‖-e := by
    linarith [mul_nonneg hl.le hr]
  have hb := suffix_budget K z v target e he hg
  have hpos : rho0<(‖target‖-e-‖K (z-v)‖)/secantGain K z v := by
    apply (lt_div_iff₀ hl).mpr
    linarith [show rho0*secantGain K z v=secantGain K z v*rho0 from mul_comm _ _]
  linarith [hb.2.2,deletion_score_lower v vminus hb.1]

end Suffix

section Max
variable {S H : Type*} [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem max_regeneration_rms (p : S → ℝ) (hp : ∀ s,0<p s)
    (hp1 : ∑ s,p s=1) (m : S → S → H) (k : ℝ)
    (hk : 0≤k) (h : ∀ s,rowRegeneration p m s≤k) :
    regenerationBar p m≤k ∧
      regenerationHat p m≤Real.sqrt ((Fintype.card S:ℝ)-1)*k := by
  have hps : ∀ s,0≤1-p s := by
    intro s
    have hh : p s≤1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun i _ => (hp i).le) (mem_univ s)
    linarith
  have hb : ∀ s,rowRegeneration p m s^2≤k^2 := by
    intro s
    exact pow_le_pow_left₀ (weightedRMS_nonneg _ _) (h s) 2
  have hbar : (∑ s,p s*rowRegeneration p m s^2)≤k^2 := by
    calc
      _ ≤ ∑ s,p s*k^2 :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hb s) (hp s).le)
      _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]
  have hsum : (∑ s, (1-p s))=(Fintype.card S:ℝ)-1 := by
    rw [Finset.sum_sub_distrib,hp1]
    simp
  have hn : 0≤(Fintype.card S:ℝ)-1 := by
    rw [← hsum]
    exact Finset.sum_nonneg (fun s _ => hps s)
  have hhat : (∑ s,(1-p s)*rowRegeneration p m s^2)≤
      ((Fintype.card S:ℝ)-1)*k^2 := by
    calc
      _ ≤ ∑ s,(1-p s)*k^2 :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hb s) (hps s))
      _ = _ := by rw [← Finset.sum_mul,hsum]
  constructor
  · unfold regenerationBar
    exact (Real.sqrt_le_iff).mpr ⟨hk,hbar⟩
  · unfold regenerationHat
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hk,?_⟩
    rw [mul_pow,Real.sq_sqrt hn]
    exact hhat

end Max
end
end LTIntRelease.LTInt.P05
