/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernStochasticTree

namespace LTIntRelease.Literature.ModernCausal.Autoregressive
open scoped BigOperators
open Classical Hardy Stochastic
noncomputable section

def tok {A : Type*} [Inhabited A] (p : List A) (i : ℕ) : A := (p[i]?).getD default
def lastIndex {A : Type*} (p : List A) : ℕ := p.length-1
def nextLogits {A B : Type*} [Inhabited A] (Z : Logits A B) (p : List A) : B→ℝ :=
  Z (tok p) (lastIndex p)
def SingleEdit {A : Type*} [Inhabited A] (p q : List A) (j : ℕ) : Prop :=
  p.length=q.length ∧ j<lastIndex p ∧ Edit (tok p) (tok q) j

theorem tok_append {A : Type*} [Inhabited A] (p w : List A) (i : ℕ) :
    tok (p++w) i=if i<p.length then tok p i else tok w (i-p.length) := by
  unfold tok
  rw [List.getElem?_append]
  split <;> rfl

theorem append_last_mono {A : Type*} (p w : List A) :
    lastIndex p≤lastIndex (p++w) := by
  unfold lastIndex
  simp only [List.length_append]
  omega

theorem singleEdit_append {A : Type*} [Inhabited A] (p q w : List A) (j : ℕ)
    (h:SingleEdit p q j) : SingleEdit (p++w) (q++w) j := by
  obtain ⟨he,hj,ht⟩ := h
  refine ⟨by simp [he],hj.trans_le (append_last_mono p w),?_⟩
  intro l hl
  rw [tok_append,tok_append,he]
  by_cases h:l<q.length
  · rw [if_pos h,if_pos h]
    exact ht l hl
  · rw [if_neg h,if_neg h]

theorem list_singleEdit_sharp {A B : Type*} [Inhabited A] {Z : Logits A B}
    (C : RecurrenceCertificate Z) (p q : List A) (j : ℕ)
    (h:SingleEdit p q j) (b : B) :
    |nextLogits Z p b-nextLogits Z q b|≤
      sensitivityBudget C*envelope (C.depth-1) (lastIndex p) := by
  have hidx : lastIndex p=lastIndex q := by unfold lastIndex; rw [h.1]
  unfold nextLogits
  rw [←hidx]
  exact certificate_sharp C (tok p) (tok q) j (lastIndex p) h.2.2 h.2.1 b

theorem list_singleEdit_eventual {A B : Type*} [Inhabited A] (Z : Logits A B)
    (hZ:UniformVanishing Z) (γ : ℝ) (hγ:0<γ) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ a b : B,Margin (nextLogits Z p) a γ→Margin (nextLogits Z q) b γ→a=b := by
  obtain ⟨k,hk⟩ := hZ γ hγ
  refine ⟨k,?_⟩
  intro p q j he hi a b ha hb
  have hidx : lastIndex p=lastIndex q := by unfold lastIndex; rw [he.1]
  apply separated_labels _ _ a b γ ha hb
  intro c
  unfold nextLogits
  rw [←hidx]
  exact hk (lastIndex p) hi j he.2.1 _ _ he.2.2 c

-- Exact robust greedy trace: every actual generated token has the specified gap.
def RobustTrace {A : Type*} [Inhabited A] (Z : Logits A A) (γ : ℝ) :
    List A→List A→Prop
  | _,[]=>True
  | p,a::ys=>Margin (nextLogits Z p) a γ ∧ RobustTrace Z γ (p++[a]) ys

def Stopped {A : Type*} (stop : A→Bool) : List A→Prop
  | []=>False
  | a::ys=>if stop a then ys=[] else Stopped stop ys

theorem robust_stopped_same {A : Type*} [Inhabited A] (Z : Logits A A)
    (hZ:UniformVanishing Z) (γ : ℝ) (hγ:0<γ) (stop : A→Bool) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ ys zs,RobustTrace Z γ p ys→RobustTrace Z γ q zs→
        Stopped stop ys→Stopped stop zs→ys=zs := by
  obtain ⟨k,hk⟩ := list_singleEdit_eventual Z hZ γ hγ
  refine ⟨k,?_⟩
  intro p q j he hi ys
  induction ys generalizing p q with
  | nil =>
    intro zs hy hz hs ht
    exact False.elim hs
  | cons a ys ih =>
    intro zs hy hz hs ht
    cases zs with
    | nil=>exact False.elim ht
    | cons b zs=>
      have hab : a=b := hk p q j he hi a b hy.1 hz.1
      subst b
      by_cases hs':stop a=true
      · have h1 : ys=[] := by simpa [Stopped,hs'] using hs
        have h2 : zs=[] := by simpa [Stopped,hs'] using ht
        rw [h1,h2]
      · have h1 : Stopped stop ys := by simpa [Stopped,hs'] using hs
        have h2 : Stopped stop zs := by simpa [Stopped,hs'] using ht
        have h := ih (p++[a]) (q++[a]) (singleEdit_append p q [a] j he)
          (hi.trans (append_last_mono p [a])) zs hy.2 hz.2 h1 h2
        rw [h]

theorem robust_extraction_same {A Y : Type*} [Inhabited A] (Z : Logits A A)
    (hZ:UniformVanishing Z) (γ : ℝ) (hγ:0<γ)
    (stop : A→Bool) (extract : List A→Y) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ ys zs,RobustTrace Z γ p ys→RobustTrace Z γ q zs→
        Stopped stop ys→Stopped stop zs→extract ys=extract zs := by
  obtain ⟨k,hk⟩ := robust_stopped_same Z hZ γ hγ stop
  exact ⟨k,fun p q j he hi ys zs hy hz hs ht=>
    congrArg extract (hk p q j he hi ys zs hy hz hs ht)⟩

-- Common generated-token EOS policy represented by a common absorbing kernel.
def pointMass {A : Type*} [DecidableEq A] (e a : A) : ℝ := if a=e then 1 else 0
theorem pointMass_normalized {A : Type*} [Fintype A] [DecidableEq A] (e : A) :
    Normalized (pointMass e) := by
  constructor
  · intro a; by_cases h:a=e <;> simp [pointMass,h]
  · simp [pointMass]

theorem deficit_self {A : Type*} [Fintype A] (p : A→ℝ) (hp:Normalized p) :
    deficit p p=0 := by
  unfold deficit affinity
  have he : ∀ a,Real.sqrt (p a)*Real.sqrt (p a)=p a := by
    intro a
    simpa [pow_two] using Real.sq_sqrt (hp.1 a)
  simp_rw [he]
  rw [hp.2,sub_self]

def sampledKernel {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    (Z : Logits A A) (τ : ℝ) (stop : A→Bool) (absorb : A) (p : List A) :
    Kernel A := fun w=>
  if w.any stop then pointMass absorb else
    softmax (fun a=>nextLogits Z (p++w) a/τ)

theorem sampled_normalized {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    (Z : Logits A A) (τ : ℝ) (stop : A→Bool) (absorb : A) (p : List A) :
    NormalKernel (sampledKernel Z τ stop absorb p) := by
  intro w
  unfold sampledKernel
  split
  · exact pointMass_normalized _
  · exact softmax_normalized _

def scaledEnvelope {A : Type*} {Z : Logits A A}
    (C : RecurrenceCertificate Z) (τ : ℝ) (i : ℕ) : ℝ :=
  sensitivityBudget C*envelope (C.depth-1) i/τ

theorem scaledEnvelope_nonneg {A : Type*} {Z : Logits A A}
    (C : RecurrenceCertificate Z) (τ : ℝ) (hτ:0<τ) (i : ℕ) :
    0≤scaledEnvelope C τ i :=
  div_nonneg (mul_nonneg (sensitivityBudget_nonneg C) (envelope_nonneg _ _)) hτ.le

theorem scaledEnvelope_vanish {A : Type*} {Z : Logits A A}
    (C : RecurrenceCertificate Z) (τ : ℝ) :
    Vanishes (scaledEnvelope C τ) := by
  have h := vanish_scale (sensitivityBudget C/τ) _
    (envelope_vanishes (C.depth-1))
  have he : scaledEnvelope C τ=fun i=>(sensitivityBudget C/τ)*envelope (C.depth-1) i := by
    funext i
    unfold scaledEnvelope
    ring
  rwa [←he] at h

theorem append_last_exact {A : Type*} [Inhabited A] (p q w : List A) (j : ℕ)
    (he:SingleEdit p q j) : lastIndex (p++w)=lastIndex p+w.length := by
  have hj := he.2.1
  unfold lastIndex at *
  simp only [List.length_append]
  omega

theorem sampled_step_deficit {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A)
    (p q : List A) (j : ℕ) (he:SingleEdit p q j)
    (w : List A) (hsmall:scaledEnvelope C τ (lastIndex p+w.length)≤1) :
    deficit (sampledKernel Z τ stop absorb p w) (sampledKernel Z τ stop absorb q w)≤
      (Real.exp 1)^2*(scaledEnvelope C τ (lastIndex p+w.length))^2/2 := by
  unfold sampledKernel
  by_cases hs:w.any stop=true
  · rw [if_pos hs,if_pos hs,deficit_self _ (pointMass_normalized absorb)]
    positivity
  · rw [if_neg hs,if_neg hs]
    apply softmax_deficit_quadratic _ _ _ (scaledEnvelope_nonneg C τ hτ _) hsmall
    intro a
    have h := list_singleEdit_sharp C (p++w) (q++w) j (singleEdit_append p q w j he) a
    rw [append_last_exact p q w j he] at h
    rw [←sub_div,abs_div,abs_of_pos hτ]
    exact div_le_div_of_nonneg_right h hτ.le

-- Elaboration fix: the finite-path Fintype instance of
-- ModernStochasticTree is local to that file; restate the same instance
-- here, exactly as ModernStoppedSampling does, so the sums below use it.
local instance {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

-- Uniform finite-horizon success bound. E,F are arbitrary disjoint events
-- of success in the common generated-token path space; there need not be a
-- unique canonical CoT trace. Nontermination may count as failure.
theorem sampled_success_finite {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A) :
    ∃ k : ℕ,∀ p q : List A,∀ j,SingleEdit p q j→k≤lastIndex p→
      ∀ n : ℕ,∀ E F : Finset (Path A n),Disjoint E F→
      min (eventMass (pathMass (sampledKernel Z τ stop absorb p) n []) E)
        (eventMass (pathMass (sampledKernel Z τ stop absorb q) n []) F)≤
      (1+Real.sqrt (2*∑ t∈Finset.range n,
        (Real.exp 1)^2*(scaledEnvelope C τ (lastIndex p+t))^2/2))/2 := by
  obtain ⟨k,hk⟩ := scaledEnvelope_vanish C τ 1 zero_lt_one
  refine ⟨k,?_⟩
  intro p q j he hi n E F hd
  apply finite_trajectory_bound _ _ (sampled_normalized Z τ stop absorb p)
    (sampled_normalized Z τ stop absorb q)
    (fun t=>(Real.exp 1)^2*(scaledEnvelope C τ (lastIndex p+t))^2/2)
    (fun t=>by positivity) _ n E F hd
  intro w
  have hs := (le_abs_self (scaledEnvelope C τ (lastIndex p+w.length))).trans_lt
    (hk _ (by omega))
  exact sampled_step_deficit C τ hτ stop absorb p q j he w hs.le

-- Finite-horizon approximation to a stopped event:
-- if a common bound B holds for all horizons, the same bound holds for
-- limits of the two success probabilities. This isolates the analytic
-- limiting step from any probability-space construction.
theorem min_limit_bound (u v : ℕ→ℝ) (a b B : ℝ)
    (hu:Vanishes (fun n=>u n-a)) (hv:Vanishes (fun n=>v n-b))
    (h:∀ n,min (u n) (v n)≤B) : min a b≤B := by
  by_contra hn
  have hab : B< min a b := lt_of_not_ge hn
  let ε := (min a b-B)/2
  have hε:0<ε := by unfold ε; linarith
  obtain ⟨m,hm⟩ := hu ε hε
  obtain ⟨n,hn'⟩ := hv ε hε
  let k := max m n
  have h1 := abs_lt.mp (hm k (le_max_left _ _))
  have h2 := abs_lt.mp (hn' k (le_max_right _ _))
  have h3 : B<u k := by unfold ε at h1; linarith [min_le_left a b]
  have h4 : B<v k := by unfold ε at h2; linarith [min_le_right a b]
  exact (not_lt_of_ge (h k)) (lt_min h3 h4)

end
end LTIntRelease.Literature.ModernCausal.Autoregressive
