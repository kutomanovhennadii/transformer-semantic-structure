/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): the velocity
of a prefix computation along a flow and uniqueness of the induced ODE (Theorem 291). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open Filter Topology Set Metric
universe u

section Flow
variable {H O : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] {v : H → H}
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Theorem 291, the chain rule: along the flow the prefix computation has the velocity `V`. -/
theorem velocity_hasDerivAt (F : LocalFlow v) (P : H → O → W)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun θ' => P θ' x) θ) (θ : H) {t : ℝ} (ht : t ∈ F.dom θ)
    (x : O) : HasDerivAt (fun s => P (F.T s θ) x) (prefixVelocity P v (F.T t θ) x) t :=
by
  have h1 : HasFDerivAt (fun θ' => P θ' x) (fderiv ℝ (fun θ' => P θ' x) (F.T t θ)) (F.T t θ) :=
    (hdiff (F.T t θ) x).hasFDerivAt
  exact h1.comp_hasDerivAt t (F.hasDerivAt_T θ t ht)

/-- Theorem 291, uniqueness of the solutions of the induced equation `z' = u(γ(s), z)` on an interval:
two solutions on an open interval `J` that agree at one time agree on all of `J` (Gronwall's
uniqueness, `ODE_solution_unique_of_eventually`, and a continuation argument; `u` is only locally
Lipschitz in the state, locally uniformly in the parameter). -/
theorem ode_eq_on_interval {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) (γ : ℝ → H)
    (hγ : ∀ s ∈ J, ContinuousAt γ s) (u : H → W → W) (hu : LocallyLipschitzInState u)
    (f g : ℝ → W) (hf : ∀ s ∈ J, HasDerivAt f (u (γ s) (f s)) s)
    (hg : ∀ s ∈ J, HasDerivAt g (u (γ s) (g s)) s) {s₀ : ℝ} (hs₀ : s₀ ∈ J) (h0 : f s₀ = g s₀) :
    ∀ s ∈ J, f s = g s := by
  -- local uniqueness at a point of `J` where the two solutions agree
  have local_uniq : ∀ s ∈ J, f s = g s → f =ᶠ[𝓝 s] g := by
    intro s hs hfg
    obtain ⟨K, ε, hε, hlip⟩ := hu (γ s) (f s)
    have hlip' : ∀ᶠ t in 𝓝 s, LipschitzOnWith K (u (γ t)) (ball (f s) ε) :=
      (hγ s hs).eventually hlip
    have hfc : ContinuousAt f s := (hf s hs).continuousAt
    have hgc : ContinuousAt g s := (hg s hs).continuousAt
    have hfb : ∀ᶠ t in 𝓝 s, f t ∈ ball (f s) ε := hfc.eventually (ball_mem_nhds _ hε)
    have hgb : ∀ᶠ t in 𝓝 s, g t ∈ ball (f s) ε := by
      have hmem : g s ∈ ball (f s) ε := by
        rw [← hfg]; exact mem_ball_self hε
      exact hgc.eventually (isOpen_ball.mem_nhds hmem)
    have hJn : ∀ᶠ t in 𝓝 s, t ∈ J := hJo.mem_nhds hs
    refine ODE_solution_unique_of_eventually (v := fun t => u (γ t)) (s := fun _ => ball (f s) ε)
      (K := K) hlip' ?_ ?_ hfg
    · filter_upwards [hJn, hfb] with t ht hft using ⟨hf t ht, hft⟩
    · filter_upwards [hJn, hgb] with t ht hgt using ⟨hg t ht, hgt⟩
  let S : Set ℝ := {t | f =ᶠ[𝓝 t] g}
  have hSo : IsOpen S := isOpen_setOf_eventually_nhds
  have hJS : J ⊆ S := by
    refine (hJc.isPreconnected).subset_of_closure_inter_subset hSo ⟨s₀, hs₀, local_uniq s₀ hs₀ h0⟩ ?_
    rintro s ⟨hsS, hsJ⟩
    have hfreq : ∃ᶠ t in 𝓝 s, f t = g t := by
      have : ∃ᶠ t in 𝓝 s, t ∈ S := mem_closure_iff_frequently.1 hsS
      exact this.mono fun t ht => ht.self_of_nhds
    have hfg : f s = g s :=
      tendsto_nhds_unique_of_frequently_eq (hf s hsJ).continuousAt (hg s hsJ).continuousAt hfreq
    exact local_uniq s hsJ hfg
  exact fun s hs => (hJS hs).self_of_nhds

/-- Theorem 291, Item 3: if the velocity factors through the prefix with a field `u` that is
locally Lipschitz in the state, equal fibers of the prefix at `θ` and at `T_t θ` coincide. -/
theorem fibers_iff (F : LocalFlow v) (P : H → O → W)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun θ' => P θ' x) θ) (u : H → W → W)
    (hfact : ∀ θ x, prefixVelocity P v θ x = u θ (P θ x)) (hu : LocallyLipschitzInState u)
    (θ : H) {t : ℝ} (ht : t ∈ F.dom θ) (x y : O) :
    P θ x = P θ y ↔ P (F.T t θ) x = P (F.T t θ) y := by
  have hγ : ∀ s ∈ F.dom θ, ContinuousAt (fun s => F.T s θ) s := fun s hs =>
    (F.hasDerivAt_T θ s hs).continuousAt
  have hfx : ∀ s ∈ F.dom θ, HasDerivAt (fun s => P (F.T s θ) x) (u (F.T s θ) (P (F.T s θ) x)) s :=
    fun s hs => by
      have := velocity_hasDerivAt F P hdiff θ hs x
      rwa [hfact] at this
  have hfy : ∀ s ∈ F.dom θ, HasDerivAt (fun s => P (F.T s θ) y) (u (F.T s θ) (P (F.T s θ) y)) s :=
    fun s hs => by
      have := velocity_hasDerivAt F P hdiff θ hs y
      rwa [hfact] at this
  have h0 : (0 : ℝ) ∈ F.dom θ := F.zero_mem_dom θ
  constructor
  · intro h
    have h' : P (F.T 0 θ) x = P (F.T 0 θ) y := by rwa [F.T_zero]
    exact ode_eq_on_interval (F.isOpen_dom θ) (F.ordConnected_dom θ) (fun s => F.T s θ) hγ u hu _ _
      hfx hfy h0 h' t ht
  · intro h
    have := ode_eq_on_interval (F.isOpen_dom θ) (F.ordConnected_dom θ) (fun s => F.T s θ) hγ u hu _ _
      hfx hfy ht h 0 h0
    rwa [F.T_zero] at this

/-- Theorem 291, Item 1: a lift that is differentiable in `t` at `0` gives the velocity. -/
theorem velocity_eq_deriv_lift (F : LocalFlow v) (P : H → O → W)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun θ' => P θ' x) θ) (C : ℝ → H → W → W) (θ : H) (x : O)
    (hC : ∀ t ∈ F.dom θ, C t θ (P θ x) = P (F.T t θ) x) :
    prefixVelocity P v θ x = deriv (fun t => C t θ (P θ x)) 0 := by
  have h0 := velocity_hasDerivAt F P hdiff θ (F.zero_mem_dom θ) x
  rw [F.T_zero] at h0
  have hev : (fun t => P (F.T t θ) x) =ᶠ[𝓝 0] fun t => C t θ (P θ x) := by
    filter_upwards [(F.isOpen_dom θ).mem_nhds (F.zero_mem_dom θ)] with t ht using (hC t ht).symm
  exact h0.deriv.symm ▸ (hev.deriv_eq).symm ▸ rfl

/-- Theorem 291, Item 1: if the prefix is fixed by the flow, its velocity is zero. -/
theorem velocity_eq_zero_of_fixed (F : LocalFlow v) (P : H → O → W)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun θ' => P θ' x) θ) (θ : H) (x : O)
    (hfix : ∀ t ∈ F.dom θ, P (F.T t θ) x = P θ x) : prefixVelocity P v θ x = 0 := by
  have h0 := velocity_hasDerivAt F P hdiff θ (F.zero_mem_dom θ) x
  rw [F.T_zero] at h0
  have hc : HasDerivAt (fun _ : ℝ => P θ x) 0 0 := hasDerivAt_const _ _
  have hev : (fun t => P (F.T t θ) x) =ᶠ[𝓝 0] fun _ => P θ x := by
    filter_upwards [(F.isOpen_dom θ).mem_nhds (F.zero_mem_dom θ)] with t ht using hfix t ht
  exact h0.unique (hc.congr_of_eventuallyEq hev)

/-- Theorem 291, Item 3: the vanishing velocity keeps the prefix constant along the flow. -/
theorem fixed_of_velocity_zero (F : LocalFlow v) (P : H → O → W)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun θ' => P θ' x) θ)
    (hV : ∀ θ x, prefixVelocity P v θ x = 0) (θ : H) {t : ℝ} (ht : t ∈ F.dom θ) (x : O) :
    P (F.T t θ) x = P θ x := by
  have hconv : Convex ℝ (F.dom θ) := (F.ordConnected_dom θ).convex
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => P (F.T s θ) x)
    (f' := fun _ => (0 : W)) (s := F.dom θ) (C := 0)
    (fun s hs => by
      have := (velocity_hasDerivAt F P hdiff θ hs x).hasDerivWithinAt (s := F.dom θ)
      rwa [hV] at this)
    (fun _ _ => by simp) hconv (F.zero_mem_dom θ) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, F.T_zero] at h
  exact h

/-- Theorem 291, Item 2: factorization through the prefix is constancy on the fibers. -/
theorem factors_iff_constant {X Y : Type*} [Zero Y] (p : X → Y) (w : X → Y) :
    (∃ u : Y → Y, ∀ x, w x = u (p x)) ↔ ∀ x y, p x = p y → w x = w y := by
  classical
  constructor
  · rintro ⟨u, hu⟩ x y hxy
    rw [hu x, hu y, hxy]
  · intro h
    refine ⟨fun y => if hy : ∃ x, p x = y then w hy.choose else 0, fun x => ?_⟩
    have hex : ∃ x', p x' = p x := ⟨x, rfl⟩
    show w x = if hy : ∃ x', p x' = p x then w hy.choose else 0
    rw [dif_pos hex]
    exact h _ _ hex.choose_spec.symm

/-- Theorem 291, Item 3: two surjections with the same fibers differ by a bijection of the target. -/
theorem exists_equiv_of_same_fibers {X Y : Type*} (p q : X → Y) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y ≃ Y, ∀ x, e (p x) = q x := by
  choose sp hsp using hp
  choose sq hsq using hq
  refine ⟨⟨fun z => q (sp z), fun w => p (sq w), ?_, ?_⟩, ?_⟩
  · intro z
    have h' : p (sq (q (sp z))) = p (sp z) := (h _ _).2 (hsq _)
    show p (sq (q (sp z))) = z
    rw [h', hsp]
  · intro w
    have h' : q (sp (p (sq w))) = q (sq w) := (h _ _).1 (hsp _)
    show q (sp (p (sq w))) = w
    rw [h', hsq]
  · intro x
    exact (h _ _).1 (hsp (p x))

/-- Theorem 291, Item 3: a bijection that intertwines two quotient maps is a homeomorphism. -/
theorem equiv_continuous_of_quotient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : X → Y) (hp : Topology.IsQuotientMap p) (hq : Topology.IsQuotientMap q) (e : Y ≃ Y)
    (he : ∀ x, e (p x) = q x) : Continuous e ∧ Continuous e.symm := by
  constructor
  · rw [hp.continuous_iff]
    have : (e ∘ p) = q := funext he
    rw [this]
    exact hq.continuous
  · rw [hq.continuous_iff]
    have : (e.symm ∘ q) = p := funext fun x => by
      show e.symm (q x) = p x
      rw [← he x]; exact e.symm_apply_apply _
    rw [this]
    exact hp.continuous

end Flow

section Lift
variable {H O : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace O] {v : H → H}
  {W : ℕ → Type u} [∀ l, NormedAddCommGroup (W l)] [∀ l, NormedSpace ℝ (W l)]

omit [TopologicalSpace O] in
/-- Theorem 291, Item 1. -/
theorem lift_necessary (F : LocalFlow v) (L : ℕ) (P : ∀ l, H → O → W l)
    (hdiff : ∀ l θ x, DifferentiableAt ℝ (fun θ' => P l θ' x) θ) (C : ∀ l, ℝ → H → W l → W l)
    (hC : ∀ l ≤ L, ∀ θ, ∀ t ∈ F.dom θ, ∀ x, C l t θ (P l θ x) = P l (F.T t θ) x)
    (hfix : ∀ θ, ∀ t ∈ F.dom θ, ∀ x, P L (F.T t θ) x = P L θ x) :
    (∃ u : ∀ l, H → W l → W l, ∀ l ≤ L, ∀ θ x,
        prefixVelocity (P l) v θ x = u l θ (P l θ x)) ∧
      ∀ θ x, prefixVelocity (P L) v θ x = 0 := by
  refine ⟨⟨fun l θ z => deriv (fun t => C l t θ z) 0, fun l hl θ x => ?_⟩, fun θ x => ?_⟩
  · exact velocity_eq_deriv_lift F (P l) (hdiff l) (C l) θ x (fun t ht => hC l hl θ t ht x)
  · exact velocity_eq_zero_of_fixed F (P L) (hdiff L) θ x (fun t ht => hfix θ t ht x)

/-- Theorem 291, Item 3. -/
theorem lift_exists (F : LocalFlow v) (L : ℕ) (P : ∀ l, H → O → W l)
    (hdiff : ∀ l θ x, DifferentiableAt ℝ (fun θ' => P l θ' x) θ)
    (Fb : ∀ l, H → W l → W (l + 1))
    (hFb : ∀ l < L, ∀ θ x, P (l + 1) θ x = Fb l θ (P l θ x))
    (hsurj : ∀ l ≤ L, ∀ θ, Function.Surjective (P l θ))
    (u : ∀ l, H → W l → W l)
    (hu : ∀ l ≤ L, ∀ θ x, prefixVelocity (P l) v θ x = u l θ (P l θ x))
    (hlip : ∀ l ≤ L, LocallyLipschitzInState (u l))
    (hV : ∀ θ x, prefixVelocity (P L) v θ x = 0) (θ : H) {t : ℝ} (ht : t ∈ F.dom θ) :
    (∀ l ≤ L, ∀ x y, P l θ x = P l θ y ↔ P l (F.T t θ) x = P l (F.T t θ) y) ∧
      ∃ C : ∀ l, l ≤ L → W l ≃ W l,
        (∀ l (hl : l ≤ L) x, C l hl (P l θ x) = P l (F.T t θ) x) ∧
        (∀ l (hl : l < L) z, C (l + 1) hl (Fb l θ z) = Fb l (F.T t θ) (C l (by omega) z)) ∧
        (∀ z, C L le_rfl z = z) ∧
        (∀ l (hl : l ≤ L), Topology.IsQuotientMap (P l θ) →
          Topology.IsQuotientMap (P l (F.T t θ)) →
            Continuous (C l hl) ∧ Continuous (C l hl).symm) := by
  have hfib : ∀ l ≤ L, ∀ x y, P l θ x = P l θ y ↔ P l (F.T t θ) x = P l (F.T t θ) y :=
    fun l hl x y => fibers_iff F (P l) (hdiff l) (u l) (hu l hl) (hlip l hl) θ ht x y
  refine ⟨hfib, ?_⟩
  have hex : ∀ l (hl : l ≤ L), ∃ e : W l ≃ W l, ∀ x, e (P l θ x) = P l (F.T t θ) x :=
    fun l hl => exists_equiv_of_same_fibers _ _ (hsurj l hl θ) (hsurj l hl (F.T t θ)) (hfib l hl)
  choose C hC using hex
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro l hl z
    obtain ⟨x, rfl⟩ := hsurj l (by omega) θ z
    rw [← hFb l hl θ x, hC (l + 1) hl x, hC l (by omega) x]
    exact hFb l hl _ x
  · intro z
    obtain ⟨x, rfl⟩ := hsurj L le_rfl θ z
    rw [hC L le_rfl x]
    exact fixed_of_velocity_zero F (P L) (hdiff L) hV θ ht x
  · intro l hl h1 h2
    exact equiv_continuous_of_quotient _ _ h1 h2 (C l hl) (hC l hl)

end Lift

end

end LTIntRelease.LTInt.Ch3
