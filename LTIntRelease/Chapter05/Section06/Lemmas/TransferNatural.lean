/- Helper lemmas of Theorem 509 (Transfer over natural states): the reading as an integral over the
measure on the actual states, the transport estimate, the counting of states and the Hilbert--Schmidt
estimate on a subspace. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongReader

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Transport plans -/

section Plans
variable {S : Type*} [Fintype S]

/-- A signed measure of zero mass has a transport plan. -/
theorem transfer_plan_exists (m : S → ℝ) (h0 : ∑ s, m s = 0) : ∃ π, IsTransportPlan m π := by
  have hsplit : ∀ s, m s = max (m s) 0 - max (-(m s)) 0 := by
    intro s
    rcases le_total (m s) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hM : ∑ s, max (m s) 0 = ∑ s, max (-(m s)) 0 := by
    have : ∑ s, m s = ∑ s, max (m s) 0 - ∑ s, max (-(m s)) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun s _ => hsplit s)
    linarith
  have hMnn : 0 ≤ ∑ s, max (m s) 0 := Finset.sum_nonneg (fun s _ => le_max_right _ _)
  by_cases hM0 : ∑ s, max (m s) 0 = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
    · intro s
      simp only [Finset.sum_const_zero]
      have h1 := Finset.single_le_sum (f := fun s => max (m s) 0) (fun s _ => le_max_right _ _)
        (Finset.mem_univ s)
      simp only at h1
      exact (le_antisymm (by linarith) (le_max_right _ _)).symm
    · intro s'
      simp only [Finset.sum_const_zero]
      have h1 := Finset.single_le_sum (f := fun s => max (-(m s)) 0) (fun s _ => le_max_right _ _)
        (Finset.mem_univ s')
      simp only at h1
      exact (le_antisymm (by linarith) (le_max_right _ _)).symm
  · have hMpos : 0 < ∑ s, max (m s) 0 := lt_of_le_of_ne hMnn (Ne.symm hM0)
    refine ⟨fun s s' => max (m s) 0 * max (-(m s')) 0 / ∑ s, max (m s) 0,
      fun s s' => div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hMnn, ?_, ?_⟩
    · intro s
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hM]
      field_simp
    · intro s'
      rw [← Finset.sum_div, ← Finset.sum_mul]
      exact mul_div_cancel_left₀ _ hM0

/-- The integral of a function over a signed measure with a transport plan, and its estimate. -/
theorem transfer_norm_le_cost {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : S → V)
    (d : S → S → ℝ) (L : ℝ) (hL : ∀ s s', ‖g s - g s'‖ ≤ L * d s s') (m : S → ℝ)
    (π : S → S → ℝ) (hπ : IsTransportPlan m π) :
    ‖∑ s, m s • g s‖ ≤ L * ∑ s, ∑ s', π s s' * d s s' := by
  obtain ⟨h0, hrow, hcol⟩ := hπ
  have hsplit : ∀ s, m s = max (m s) 0 - max (-(m s)) 0 := by
    intro s
    rcases le_total (m s) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h1 : ∑ s, m s • g s = ∑ s, ∑ s', π s s' • (g s - g s') := by
    have hA : ∑ s, max (m s) 0 • g s = ∑ s, ∑ s', π s s' • g s := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← hrow s, Finset.sum_smul]
    have hB : ∑ s', max (-(m s')) 0 • g s' = ∑ s, ∑ s', π s s' • g s' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [← hcol s', Finset.sum_smul]
    calc ∑ s, m s • g s = ∑ s, (max (m s) 0 - max (-(m s)) 0) • g s :=
          Finset.sum_congr rfl (fun s _ => by rw [← hsplit s])
      _ = ∑ s, max (m s) 0 • g s - ∑ s, max (-(m s)) 0 • g s := by
          simp only [sub_smul, Finset.sum_sub_distrib]
      _ = ∑ s, ∑ s', π s s' • g s - ∑ s, ∑ s', π s s' • g s' := by rw [hA, hB]
      _ = ∑ s, ∑ s', π s s' • (g s - g s') := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun s' _ => by rw [smul_sub])
  rw [h1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s' _ => ?_))
  rw [norm_smul, Real.norm_of_nonneg (h0 s s')]
  calc π s s' * ‖g s - g s'‖ ≤ π s s' * (L * d s s') :=
        mul_le_mul_of_nonneg_left (hL s s') (h0 s s')
    _ = L * (π s s' * d s s') := by ring

/-- The estimate by the Kantorovich--Rubinstein norm. -/
theorem transfer_norm_le_kr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : S → V)
    (d : S → S → ℝ) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ s s', ‖g s - g s'‖ ≤ L * d s s') (m : S → ℝ)
    (h0 : ∑ s, m s = 0) : ‖∑ s, m s • g s‖ ≤ L * krNorm d m := by
  obtain ⟨π0, hπ0⟩ := transfer_plan_exists m h0
  have hne : {c | ∃ π, IsTransportPlan m π ∧ c = ∑ s, ∑ s', π s s' * d s s'}.Nonempty :=
    ⟨_, π0, hπ0, rfl⟩
  have hall : ∀ c ∈ {c | ∃ π, IsTransportPlan m π ∧ c = ∑ s, ∑ s', π s s' * d s s'},
      ‖∑ s, m s • g s‖ ≤ L * c := by
    rintro c ⟨π, hπ, rfl⟩
    exact transfer_norm_le_cost g d L hL m π hπ
  unfold krNorm
  rcases hL0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    obtain ⟨c, hc⟩ := hne
    have := hall c hc
    rwa [← h, zero_mul] at this
  · have : ‖∑ s, m s • g s‖ / L ≤ sInf {c | ∃ π, IsTransportPlan m π ∧ c = ∑ s, ∑ s', π s s' * d s s'} := by
      refine le_csInf hne (fun c hc => ?_)
      rw [div_le_iff₀ h]
      have := hall c hc
      linarith
    rw [div_le_iff₀ h] at this
    linarith

end Plans

/-! ### The reader `R` -/

section Reader09
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

open Classical in
/-- Regrouping of a sum over the inputs by the actual states. -/
theorem transfer_fiber_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (v : X → ℝ)
    (ψ : PiLp 2 Zi → V) :
    ∑ s : R.States, (∑ x ∈ univ.filter (fun x => R.Z x = s.1), v x) • ψ s.1 =
      ∑ x, v x • ψ (R.Z x) := by
  have h1 : ∀ s : R.States, (∑ x ∈ univ.filter (fun x => R.Z x = s.1), v x) • ψ s.1 =
      ∑ x, if R.Z x = s.1 then v x • ψ (R.Z x) else 0 := by
    intro s
    rw [Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : R.Z x = s.1
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (⟨R.Z x, Set.mem_range_self x⟩ : R.States)]
  · simp
  · intro s _ hs
    have : R.Z x ≠ s.1 := fun h => hs (Subtype.ext h.symm)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The measure `Λ_l f` has zero mass for a contrast `f`. -/
theorem transfer_stateMeasure_sum (f : R.H) : ∑ s, R.stateMeasure f s = 0 := by
  have h := transfer_fiber_sum R (fun x => R.μ.mass x * (f : WL2 R.μ ℝ) x) (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  unfold JointReader.stateMeasure
  rw [h]
  exact R.H_centered f f.2

theorem transfer_stateMeasure_add (f g : R.H) :
    R.stateMeasure (f + g) = R.stateMeasure f + R.stateMeasure g := by
  funext s
  simp only [JointReader.stateMeasure, Pi.add_apply, ← Finset.sum_add_distrib, Submodule.coe_add,
    WL2.add_apply, mul_add]

theorem transfer_stateMeasure_smul (a : ℝ) (f : R.H) :
    R.stateMeasure (a • f) = a • R.stateMeasure f := by
  funext s
  simp only [JointReader.stateMeasure, Pi.smul_apply, Finset.mul_sum, Submodule.coe_smul,
    WL2.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- The reading is the integral of `g_l` over the measure `Λ_l f`. -/
theorem transfer_opA_eq (f : R.H) : R.opA f = R.integralOver (R.stateMeasure f) := by
  refine Subtype.ext ?_
  funext c
  have hL : ((R.opA f : zeroMean R.ν E) : WL2 R.ν E) c =
      ∑ x, (R.μ.mass x * (f : WL2 R.μ ℝ) x) •
        (R.Gc c (R.Z x) - ∑ c', R.ν.mass c' • R.Gc c' (R.Z x)) := by
    show (∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.Gc c (R.Z y)) -
      ∑ c', R.ν.mass c' • ∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.Gc c' (R.Z y) = _
    simp only [smul_sub, Finset.sum_sub_distrib]
    congr 1
    calc ∑ c', R.ν.mass c' • ∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.Gc c' (R.Z y)
        = ∑ c', ∑ y, R.ν.mass c' • (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.Gc c' (R.Z y) := by
          simp only [Finset.smul_sum]
      _ = ∑ y, ∑ c', R.ν.mass c' • (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.Gc c' (R.Z y) :=
          Finset.sum_comm
      _ = ∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • ∑ c', R.ν.mass c' • R.Gc c' (R.Z y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl (fun c' _ => smul_comm _ _ _)
  have hR : ((R.integralOver (R.stateMeasure f) : zeroMean R.ν E) : WL2 R.ν E) c =
      ∑ s : R.States, R.stateMeasure f s •
        (R.Gc c s.1 - ∑ c', R.ν.mass c' • R.Gc c' s.1) := by
    simp only [JointReader.integralOver, Submodule.coe_sum, Submodule.coe_smul,
      wl2_sum_apply (m := R.ν) (E := E),
      WL2.smul_apply]
    rfl
  rw [hL, hR]
  exact (transfer_fiber_sum R (fun x => R.μ.mass x * (f : WL2 R.μ ℝ) x)
    (fun z => R.Gc c z - ∑ c', R.ν.mass c' • R.Gc c' z)).symm

variable [FiniteDimensional ℝ E]

/-- `‖A f‖ ≤ L ‖Λ_l f‖_KR`. -/
theorem transfer_norm_opA_le (d : PiLp 2 Zi → PiLp 2 Zi → ℝ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ x x' : X, ‖R.gl (R.Z x) - R.gl (R.Z x')‖ ≤ L * d (R.Z x) (R.Z x')) (f : R.H) :
    ‖R.opA f‖ ≤ L * krNorm (R.dStates d) (R.stateMeasure f) := by
  rw [transfer_opA_eq]
  unfold JointReader.integralOver
  refine transfer_norm_le_kr (fun s : R.States => R.gl s.1) (R.dStates d) L hL0 ?_ _
    (transfer_stateMeasure_sum R f)
  intro s s'
  obtain ⟨x, hx⟩ := s.2
  obtain ⟨x', hx'⟩ := s'.2
  have := hL x x'
  rw [hx, hx'] at this
  exact this

/-- `A_* - A = K_{F_* - Y}`. -/
theorem transfer_diff_eq : R.opAstar - R.opA = tabOp R.μ R.ν R.H (R.Fs - R.Y) := by
  unfold JointReader.opAstar JointReader.opA
  rw [strong_tabOp_sub]

/-- `‖A_* f‖ ≤ e ‖f‖ + ‖A f‖`. -/
theorem transfer_norm_opAstar_le (f : R.H) : ‖R.opAstar f‖ ≤ R.e * ‖f‖ + ‖R.opA f‖ := by
  have h2 : ‖(R.opAstar - R.opA) f‖ ≤ R.e * ‖f‖ := by
    rw [transfer_diff_eq]
    refine (strong_norm_le_hs _ f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (strong_hs_tabOp_le R.μ R.ν R.H _).trans ?_
    rw [norm_sub_rev]
    rfl
  have h3 : ‖R.opAstar f‖ ≤ ‖(R.opAstar - R.opA) f‖ + ‖R.opA f‖ := by
    have := norm_add_le ((R.opAstar - R.opA) f) (R.opA f)
    rwa [LinearMap.sub_apply, sub_add_cancel] at this
  linarith

/-- If `Λ_l f = 0` and `f` lies in `V_k` with `σ_k > e`, then `f = 0`. -/
theorem transfer_injective {n : ℕ} (S : SingularSystem R.opAstar n) {k : ℕ} (hk : R.e < S.sv k)
    {f : R.H} (hf : f ∈ S.rightSpan k) (h0 : R.stateMeasure f = 0) : f = 0 := by
  have he : 0 ≤ R.e := norm_nonneg _
  have hkpos : 0 < S.sv k := by linarith
  have hA : R.opA f = 0 := by
    rw [transfer_opA_eq, h0]
    simp [JointReader.integralOver]
  have h1 := S.strong_lower_rightSpan hkpos hf
  have h2 := transfer_norm_opAstar_le R f
  rw [hA, norm_zero, add_zero] at h2
  have h3 : (S.sv k - R.e) * ‖f‖ ≤ 0 := by linarith
  have h4 : ‖f‖ ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos (by linarith : 0 < S.sv k - R.e) hcon
    linarith
  exact norm_le_zero_iff.mp h4

/-- The number of distinct states is at least `k + 1`. -/
theorem transfer_card {n : ℕ} (S : SingularSystem R.opAstar n) {k : ℕ} (hk : R.e < S.sv k) :
    k + 1 ≤ Fintype.card R.States := by
  classical
  have he : 0 ≤ R.e := norm_nonneg _
  have hkpos : 0 < S.sv k := by linarith
  have hkn : k ≤ n := by
    by_contra h
    unfold SingularSystem.sv at hkpos
    rw [dif_neg (by omega)] at hkpos
    exact lt_irrefl _ hkpos
  -- the family `v_0, …, v_{k-1}`
  let w : Fin k → R.H := fun j => S.v (Fin.castLE hkn j)
  have hw : LinearIndependent ℝ w :=
    (S.v.orthonormal.comp _ (Fin.castLE_injective hkn)).linearIndependent
  -- the linear map `f ↦ Λ_l f`
  let T : R.H →ₗ[ℝ] (R.States → ℝ) :=
    { toFun := R.stateMeasure
      map_add' := transfer_stateMeasure_add R
      map_smul' := fun a f => by simpa using transfer_stateMeasure_smul R a f }
  have hspan : Submodule.span ℝ (Set.range w) ≤ S.rightSpan k := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE hkn j, by simp [Fin.castLE], rfl⟩
  have hinj : Set.InjOn T (Submodule.span ℝ (Set.range w)) := by
    intro f hf g hg hfg
    have hmem : f - g ∈ S.rightSpan k := (S.rightSpan k).sub_mem (hspan hf) (hspan hg)
    have h0 : R.stateMeasure (f - g) = 0 := by
      have : T (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      exact this
    exact sub_eq_zero.mp (transfer_injective R S hk hmem h0)
  have hli : LinearIndependent ℝ (T ∘ w) := hw.map_injOn T hinj
  -- the image lies in the hyperplane of the measures of zero mass
  let Z : Submodule ℝ (R.States → ℝ) := LinearMap.ker (∑ s : R.States, LinearMap.proj s)
  have hZ : Submodule.span ℝ (Set.range (T ∘ w)) ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    show (∑ s : R.States, LinearMap.proj s) (T (w j)) = 0
    rw [LinearMap.sum_apply]
    simpa using transfer_stateMeasure_sum R (w j)
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := R.μ.sum_one
    simp at this
  obtain ⟨x0⟩ := hne
  let s0 : R.States := ⟨R.Z x0, Set.mem_range_self x0⟩
  have hZtop : Z < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun h => ?_)
    have : (Pi.single s0 (1 : ℝ) : R.States → ℝ) ∈ Z := by rw [h]; trivial
    have h' : (∑ s : R.States, LinearMap.proj s) (Pi.single s0 (1 : ℝ) : R.States → ℝ) = 0 := this
    simp at h'
  have hlt : Module.finrank ℝ Z < Fintype.card R.States := by
    have := Submodule.finrank_lt hZtop.ne
    simpa using this
  have hk' : k ≤ Module.finrank ℝ Z := by
    have h1 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1
    rw [← h1]
    exact Submodule.finrank_mono hZ
  omega

end Reader09

/-! ### The Hilbert--Schmidt norm on a subspace -/

section ProjSub
variable {X : Type*} [Fintype X] (μ : FinWeight X) (H U : Submodule ℝ (WL2 μ ℝ)) (hUH : U ≤ H)

theorem transfer_projSub_symm : (projSub μ H U hUH).IsSymmetric := by
  intro y z
  show ⟪projU μ U (y : WL2 μ ℝ), (z : WL2 μ ℝ)⟫_ℝ = ⟪(y : WL2 μ ℝ), projU μ U (z : WL2 μ ℝ)⟫_ℝ
  rw [real_inner_comm (projU μ U (z : WL2 μ ℝ)) (y : WL2 μ ℝ),
    strong_inner_projU μ U (y : WL2 μ ℝ) (z : WL2 μ ℝ), strong_inner_projU μ U (z : WL2 μ ℝ) (y : WL2 μ ℝ)]
  exact Finset.sum_congr rfl (fun k _ => real_inner_comm _ _)

theorem transfer_norm_sq_projSub {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℝ U) (y : H) :
    ‖projSub μ H U hUH y‖ ^ 2 = ∑ j, ⟪(⟨f j, hUH (f j).2⟩ : H), y⟫_ℝ ^ 2 := by
  have h := strong_meanOp_sq μ U (y : WL2 μ ℝ) f
  have h1 : ‖projSub μ H U hUH y‖ = ‖projU μ U (y : WL2 μ ℝ)‖ := rfl
  rw [h1, ← h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h2 : meanOp μ U (y : WL2 μ ℝ) (f j) = ⟪(f j : WL2 μ ℝ), (y : WL2 μ ℝ)⟫_ℝ := by
    rw [wl2_real_inner]
    show ∑ ξ, (μ.mass ξ * (f j : WL2 μ ℝ) ξ) • (y : WL2 μ ℝ) ξ = _
    exact Finset.sum_congr rfl (fun ξ _ => by rw [smul_eq_mul]; ring)
  rw [h2, Real.norm_eq_abs, sq_abs]
  rfl

variable [FiniteDimensional ℝ H]

/-- `‖T P_U‖_HS² = ∑_j ‖T f_j‖²` for an orthonormal basis `f` of `U ≤ H`. -/
theorem transfer_hs_projSub {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (T : H →ₗ[ℝ] G) {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℝ U) :
    hsNorm (T ∘ₗ projSub μ H U hUH) ^ 2 = ∑ j, ‖T ⟨f j, hUH (f j).2⟩‖ ^ 2 := by
  have hP := transfer_projSub_symm μ H U hUH
  have hadj : LinearMap.adjoint (T ∘ₗ projSub μ H U hUH) =
      projSub μ H U hUH ∘ₗ LinearMap.adjoint T := by
    rw [LinearMap.adjoint_comp, strong_adjoint_of_symm hP]
  rw [← strong_hs_adjoint (T ∘ₗ projSub μ H U hUH),
    strong_hs_sq_basis _ (stdOrthonormalBasis ℝ G), hadj]
  have h1 : ∀ m, ‖(projSub μ H U hUH ∘ₗ LinearMap.adjoint T) (stdOrthonormalBasis ℝ G m)‖ ^ 2 =
      ∑ j, ⟪T ⟨f j, hUH (f j).2⟩, stdOrthonormalBasis ℝ G m⟫_ℝ ^ 2 := by
    intro m
    rw [LinearMap.comp_apply, transfer_norm_sq_projSub μ H U hUH f]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [LinearMap.adjoint_inner_right]
  rw [Finset.sum_congr rfl (fun m _ => h1 m), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← (stdOrthonormalBasis ℝ G).sum_sq_norm_inner (T ⟨f j, hUH (f j).2⟩)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

end ProjSub

end
end LTIntRelease.LTInt.Ch5
