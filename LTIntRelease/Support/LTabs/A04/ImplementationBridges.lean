/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Contracts

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
noncomputable section
variable {I : Type*} [DecidableEq I]

theorem rate_equality_two_converse (J : Finset I) (p q : I) (hpq : p≠q)
    (hJ : J={p,q}) (a h : I → ℝ) (hap : a p=1/2) (haq : a q=1/2)
    (hh : h p= -h q) :
    (∑ j ∈ J,(rate J a h j)^2)=(∑ j ∈ J,(h j)^2)/4 := by
  subst J
  simp [rate,avg,Finset.sum_insert,hpq,hap,haq,smul_eq_mul,hh]
  ring

theorem soft_singleton (j : I) (u : I → ℝ) :
    soft {j} u j=1 := singleton_weight j _ (Real.exp_pos _).ne'

theorem singleton_rate (j : I) (a h : I → ℝ) (ha : a j=1) :
    rate {j} a h j=0 := by simp [rate,avg,ha]

theorem rate_constant (J : Finset I) (a : I → ℝ) (ha : ProbRow J a)
    (c : ℝ) (j : I) :
    rate J a (fun _ => c) j=0 := by rw [rate,avg_const J a ha.2 c,sub_self,mul_zero]

theorem balanced_soft (j : Fin 2) :
    soft Finset.univ (fun _ : Fin 2 => (0:ℝ)) j=1/2 := by
  norm_num [soft,weight,mass,Fin.sum_univ_two]

theorem sharp_soft_direction (D R : ℝ) :
    avg (Finset.univ : Finset (Fin 2))
      (rate Finset.univ (soft Finset.univ (fun _ => 0)) (fun j => if j=0 then 0 else R))
      (fun j => if j=0 then 0 else D)=D*R/4 := by
  have hs : soft Finset.univ (fun _ : Fin 2 => (0:ℝ)) = fun _ => (1:ℝ)/2 :=
    funext balanced_soft
  rw [hs]
  exact sharp_two_rate D R

theorem bounded_lower_attained (J : Finset I) (t : I) (ht : t∈J)
    (D : ℝ) :
    soft J (fun j => if j=t then 0 else D) t=
      (1+((J.erase t).card:ℝ)*Real.exp D)⁻¹ := by
  rw [soft_target_formula J t ht]
  simp only [if_pos rfl,sub_zero]
  congr 1
  congr 1
  calc
    _ = ∑ j ∈ J.erase t,Real.exp D := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    _ = _ := by simp

theorem bounded_upper_attained (J : Finset I) (t : I) (ht : t∈J)
    (D : ℝ) :
    soft J (fun j => if j=t then 0 else -D) t=
      (1+((J.erase t).card:ℝ)*Real.exp (-D))⁻¹ :=
  bounded_lower_attained J t ht (-D)

section ExtendedLocal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Direct parameter and query-value terms are kept separate before summing.
    This lemma does not presume independent copies of shared parameters. -/
theorem extended_local_rate (J : Finset I) (a : I → ℝ) (ha : ProbRow J a)
    (v dv : I → F) (h B C : I → ℝ)
    (hB : ∀ j∈J,‖dv j‖≤B j) (hC : ∀ j∈J,|h j|≤C j) :
    ‖avg J a dv+avg J a (fun j => h j • (v j-avg J a v))‖≤
      ∑ j ∈ J,a j*(B j+‖v j-avg J a v‖*C j) := by
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_avg_le J a dv ha.1
  have h2 := norm_avg_le J a (fun j => h j • (v j-avg J a v)) ha.1
  have h3 : (∑ j ∈ J,a j*‖dv j‖)≤∑ j ∈ J,a j*B j :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hB j hj) (ha.1 j hj))
  have h4 : (∑ j ∈ J,a j*‖h j • (v j-avg J a v)‖)≤
      ∑ j ∈ J,a j*(‖v j-avg J a v‖*C j) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs,mul_comm (‖v j-avg J a v‖)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hC j hj) (norm_nonneg _)) (ha.1 j hj)
  simp only [mul_add,Finset.sum_add_distrib]
  linarith

end ExtendedLocal

section Realization
open LTIntRelease.LTabs.A02.Modern
variable {n d q v h g : ℕ}

theorem standard_score_bridge (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d) (x : Stream n d)
    (a : Fin h) (i j : Fin n)
    (hs : cfg.scale=1/Real.sqrt (q:ℝ)) :
    (attentionTrace cfg P N x).S a i j=
      (1/Real.sqrt (q:ℝ))*dot ((attentionTrace cfg P N x).Q a i)
        ((attentionTrace cfg P N x).K (cfg.group a) j)+cfg.scoreBias a i j := by
  simp [attentionTrace,evalTrace,hs,LTIntRelease.dot,LTIntRelease.LTabs.A02.Modern.dot]

theorem trace_prefix_interface (cfg : AttentionConfig n q h g)
    (P : AttentionParams d q v h g) (N : NormSpec d)
    (x y : Stream n d) (i : Fin n) (hx : ∀ j ≤ i,x j=y j) :
    (attentionTrace cfg P N x).Z i=(attentionTrace cfg P N y).Z i := by
  funext a
  rw [trace_value_bridge,trace_value_bridge]
  unfold attend
  apply avg_congr
  · intro j hj
    have H : ∀ k∈cfg.allowed i,
        (attentionTrace cfg P N x).S a i k=(attentionTrace cfg P N y).S a i k := by
      intro k hk
      simp [attentionTrace,evalTrace,hx i le_rfl,hx k (cfg.allowed_causal i k hk)]
    unfold soft weight mass
    beta_reduce
    rw [H j hj]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [H k hk]
  · intro j hj
    simp [attentionTrace,evalTrace,hx j (cfg.allowed_causal i j hj)]

/-- A standard fixed positional profile has continuous affine projections
    from the declared joint argument. No smoothness is claimed for arbitrary
    qNorm/kNorm functions in AttentionConfig. -/
theorem projected_head_smooth {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : Finset I) (hJ : J.Nonempty) (U : Set E)
    (s : I → E → ℝ) (v : I → E → F)
    (hs : ∀ j∈J,ContDiffOn ℝ 1 (s j) U)
    (hv : ∀ j∈J,ContDiffOn ℝ 1 (v j) U) :
    ContDiffOn ℝ 1 (fun x => attend J (fun j => s j x) (fun j => v j x)) U :=
  kernel_contDiffOn J hJ (fun j x => Real.exp (s j x)) v U
    (fun j hj => (hs j hj).exp) hv (fun x hx j hj => Real.exp_pos _)

end Realization

section RegressionWitness
theorem union_extension_witness (c : ℝ) :
    kernel ({1}:Finset ℕ) (fun _ => 1) (fun j => if j=1 then 0 else c) = (0:ℝ) ∧
    kernel ({2}:Finset ℕ) (fun _ => 1) (fun j => if j=2 then 1 else 0) = (1:ℝ) ∧
    avg ({1,2}:Finset ℕ)
      (fun j => zeroWeight {2} (fun _ => 1) j-zeroWeight {1} (fun _ => 1) j)
      (fun j => if j=1 then 0 else c)=c := by
  norm_num [kernel,avg,weight,mass,zeroWeight,smul_eq_mul]
end RegressionWitness

end
end LTIntRelease.LTabs.A04
