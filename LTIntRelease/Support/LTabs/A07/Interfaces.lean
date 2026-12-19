/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A07.Geometry

open Set
open scoped BigOperators ENNReal
noncomputable section
namespace LTIntRelease.LTabs.A07

theorem finite_common_margin {P A : Type*} [Fintype P] [Fintype A]
    (z : P → A → ℝ) (a : P → A)
    (hs : ∀ p b, b ≠ a p → z p b < z p (a p)) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ p b, b ≠ a p → gamma ≤ margin (z p) (a p) b := by
  classical
  let T := (Finset.univ : Finset (P × A)).filter (fun t => t.2 ≠ a t.1)
  let f : P × A → ℝ := fun t => margin (z t.1) (a t.1) t.2
  by_cases hT : T.Nonempty
  · refine ⟨T.inf' hT f,?_,?_⟩
    · obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_inf' hT f
      rw [he]
      exact sub_pos.mpr (hs t.1 t.2 (by simpa [T] using ht))
    · intro p b hb
      have hmem : (p,b) ∈ T := by simp [T,hb]
      exact Finset.inf'_le f hmem
  · refine ⟨1,by norm_num,?_⟩
    intro p b hb
    exact False.elim (hT ⟨(p,b),by simp [T,hb]⟩)

theorem finite_common_score_safe {P A : Type*} [Fintype P] [Fintype A]
    (z w : P → A → ℝ) (a : P → A) (gamma e : ℝ)
    (hm : ∀ p b, b ≠ a p → gamma ≤ margin (z p) (a p) b)
    (he : ∀ p b, |w p b-z p b| ≤ e) (hg : 2*e < gamma) :
    ∀ p b, b ≠ a p → w p b < w p (a p) := by
  intro p b hb
  have h := margin_after_uniform_bound (z p) (w p) (a p) e (he p) b
  have hp := hm p b hb
  unfold margin at h hp
  linarith

def productRegion {P : Type*} {H : P → Type*} (E : ∀ p, Set (H p)) :
    Set (∀ p, H p) := {h | ∀ p, h p ∈ E p}

theorem productRegion_open {P : Type*} [Finite P] {H : P → Type*}
    [∀ p, TopologicalSpace (H p)] (E : ∀ p, Set (H p))
    (ho : ∀ p, IsOpen (E p)) : IsOpen (productRegion E) := by
  have he : productRegion E = ⋂ p, (fun h : ∀ p, H p => h p) ⁻¹' E p := by
    ext h; simp [productRegion]
  rw [he]
  exact isOpen_iInter_of_finite (fun p => (ho p).preimage (continuous_apply p))

theorem product_ball_safe {P : Type*} [Fintype P] {H : P → Type*}
    [∀ p, MetricSpace (H p)] (E : ∀ p, Set (H p)) (h : ∀ p, H p)
    (r : ℝ) (hr : 0 < r) (hb : ∀ p, Metric.ball (h p) r ⊆ E p) :
    Metric.ball h r ⊆ productRegion E := by
  intro k hk p
  exact hb p ((dist_pi_lt_iff hr).mp hk p)

theorem product_rho_exact {P : Type*} [Fintype P] [DecidableEq P]
    {H : P → Type*} [∀ p, MetricSpace (H p)] (E : ∀ p, Set (H p))
    (h : ∀ p, H p) :
    rho (productRegion E) h = ⨅ p, rho (E p) (h p) := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro p
    apply le_iInf
    intro k
    let y := Function.update h p k.1
    have hout : y ∉ productRegion E := by
      intro hy
      have hp := hy p
      exact k.2 (by simpa [y] using hp)
    have hd : dist h y ≤ dist (h p) k.1 := by
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro q
      by_cases he : q = p
      · subst q; simp [y]
      · simp [y,Function.update_noteq he,dist_nonneg]
    exact (rho_le_of_outside _ _ _ hout).trans (ENNReal.ofReal_le_ofReal hd)
  · apply le_iInf
    intro k
    have hex : ∃ p, k.1 p ∉ E p := by
      by_contra! hn
      exact k.2 hn
    obtain ⟨p,hp⟩ := hex
    have hd : dist (h p) (k.1 p) ≤ dist h k.1 :=
      (dist_pi_le_iff dist_nonneg).mp le_rfl p
    exact (iInf_le (fun p => rho (E p) (h p)) p).trans
      ((rho_le_of_outside _ _ _ hp).trans (ENNReal.ofReal_le_ofReal hd))

theorem finite_common_radius {P : Type*} [Fintype P] {H : P → Type*}
    [∀ p, MetricSpace (H p)] (E : ∀ p, Set (H p)) (h : ∀ p, H p)
    (hp : ∀ p, 0 < rho (E p) (h p)) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball h r ⊆ productRegion E := by
  classical
  have he : h ∈ productRegion (fun p => interior (E p)) :=
    fun p => (rho_pos_iff _ _).mp (hp p)
  have ho := productRegion_open (fun p => interior (E p)) (fun _ => isOpen_interior)
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho h he
  exact ⟨r,hr,fun x hx p => interior_subset (hb hx p)⟩

theorem parameter_open {P : Type*} [Finite P] {H : P → Type*}
    [∀ p, TopologicalSpace (H p)] {Θ : Type*} [TopologicalSpace Θ]
    (E : ∀ p, Set (H p)) (Φ : Θ → (∀ p, H p))
    (hc : Continuous Φ) (ho : ∀ p, IsOpen (E p)) :
    IsOpen (Φ ⁻¹' productRegion E) := (productRegion_open E ho).preimage hc

def attainable {Θ H : Type*} (Φ : Θ → H) (E : Set H) : Prop :=
  ∃ θ, Φ θ ∈ E

theorem attainable_iff_image {Θ H : Type*} (Φ : Θ → H) (E : Set H) :
    attainable Φ E ↔ (Set.range Φ ∩ E).Nonempty := by
  constructor
  · rintro ⟨θ,hθ⟩
    exact ⟨Φ θ,⟨θ,rfl⟩,hθ⟩
  · rintro ⟨x,⟨θ,rfl⟩,hx⟩
    exact ⟨θ,hx⟩

theorem jointly_attainable_iff {P Θ : Type*} {H : P → Type*}
    (Φ : Θ → (∀ p, H p)) (E : ∀ p, Set (H p)) :
    (∃ θ, ∀ p, Φ θ p ∈ E p) ↔ (Set.range Φ ∩ productRegion E).Nonempty :=
  attainable_iff_image Φ (productRegion E)

theorem choice_pullback {H H' A : Type*} (B : H → H') (D : H → A) (D' : H' → A)
    (hD : ∀ h, D' (B h) = D h) (a : A) :
    choiceRegion D a = B ⁻¹' choiceRegion D' a := by
  ext h
  simp [choiceRegion,hD]

theorem strict_pullback {H H' A : Type*} (B : H → H') (s : H → A → ℝ)
    (s' : H' → A → ℝ) (hs : ∀ h a, s' (B h) a = s h a) (a : A) :
    strictRegion s a = B ⁻¹' strictRegion s' a := by
  ext h
  simp [strictRegion,hs]

theorem choice_transport {H H' A : Type*} (C : H ≃ H') (D : H → A)
    (D' : H' → A) (hD : ∀ h, D' (C h) = D h) (a : A) :
    C '' choiceRegion D a = choiceRegion D' a := by
  rw [choice_pullback C D D' hD a,Set.image_preimage_eq _ C.surjective]

theorem stable_transport {H H' A : Type*} [TopologicalSpace H] [TopologicalSpace H']
    (C : H ≃ₜ H') (D : H → A) (D' : H' → A)
    (hD : ∀ h, D' (C h) = D h) (a : A) :
    C '' stableRegion D a = stableRegion D' a := by
  have he : C '' choiceRegion D a = choiceRegion D' a :=
    choice_transport C.toEquiv D D' hD a
  unfold stableRegion
  rw [C.image_interior,he]

theorem frontier_transport {H H' A : Type*} [TopologicalSpace H] [TopologicalSpace H']
    (C : H ≃ₜ H') (D : H → A) (D' : H' → A)
    (hD : ∀ h, D' (C h) = D h) (a : A) :
    C '' frontier (choiceRegion D a) = frontier (choiceRegion D' a) := by
  have he : C '' choiceRegion D a = choiceRegion D' a :=
    choice_transport C.toEquiv D D' hD a
  rw [C.image_frontier,he]

theorem strict_transport {H H' A : Type*} (C : H ≃ H') (s : H → A → ℝ)
    (s' : H' → A → ℝ) (hs : ∀ h a, s' (C h) a = s h a) (a : A) :
    C '' strictRegion s a = strictRegion s' a := by
  rw [strict_pullback C s s' hs a,Set.image_preimage_eq _ C.surjective]

theorem margin_transport {H H' A : Type*} (C : H → H') (s : H → A → ℝ)
    (s' : H' → A → ℝ) (hs : ∀ h a, s' (C h) a = s h a) (h : H) (a b : A) :
    margin (s' (C h)) a b = margin (s h) a b := by
  simp [margin,hs]

theorem minMargin_transport {H H' A : Type*} [Fintype A] [DecidableEq A]
    (C : H → H') (s : H → A → ℝ) (s' : H' → A → ℝ)
    (hs : ∀ h a, s' (C h) a = s h a) (h : H) (a : A)
    (hn : (competitors a).Nonempty) :
    minMargin (s' (C h)) a hn = minMargin (s h) a hn := by
  have he : s' (C h) = s h := funext (hs h)
  rw [he]

theorem rho_transport {H H' : Type*} [MetricSpace H] [MetricSpace H']
    (C : H ≃ H') (hd : ∀ x y, dist (C x) (C y) = dist x y) (E : Set H) (h : H) :
    rho (C '' E) (C h) = rho E h := by
  apply le_antisymm
  · apply le_iInf
    intro k
    have hk : C k.1 ∉ C '' E := by
      rintro ⟨x,hx,he⟩
      exact k.2 (C.injective he ▸ hx)
    simpa [hd] using (rho_le_of_outside (C '' E) (C h) (C k.1) hk)
  · apply le_iInf
    intro k
    let x := C.symm k.1
    have hx : x ∉ E := by
      intro he
      exact k.2 ⟨x,he,C.apply_symm_apply k.1⟩
    have he : C x = k.1 := C.apply_symm_apply k.1
    simpa [← hd h x,he] using (rho_le_of_outside E h x hx)

theorem rho_bilipschitz_lower {H H' : Type*} [MetricSpace H] [MetricSpace H']
    (C : H ≃ H') (E : Set H) (h : H) (L : ℝ) (hL : 0 < L)
    (hd : ∀ x y, dist x y ≤ L*dist (C x) (C y))
    (hn : ∃ k, k ∉ E) :
    (rho E h).toReal / L ≤ (rho (C '' E) (C h)).toReal := by
  have hn' : ∃ k, k ∉ C '' E := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨C k,fun ⟨x,hx,he⟩ => hk (C.injective he ▸ hx)⟩
  apply (ENNReal.ofReal_le_iff_le_toReal (rho_finite _ _ hn')).mp
  apply (rho_ge_iff _ _ _).mpr
  intro k hk
  let x := C.symm k
  have hx : x ∉ E := fun hh => hk ⟨x,hh,C.apply_symm_apply k⟩
  have hr := (rho_ge_iff E h (rho E h).toReal).mp
    (ENNReal.ofReal_le_of_le_toReal le_rfl) x hx
  have hb := hd h x
  have he : C x = k := C.apply_symm_apply k
  rw [he] at hb
  exact (div_le_iff₀ hL).mpr (by linarith)

theorem rho_bilipschitz_upper {H H' : Type*} [MetricSpace H] [MetricSpace H']
    (C : H ≃ H') (E : Set H) (h : H) (L : ℝ) (hL : 0 < L)
    (hd : ∀ x y, dist (C x) (C y) ≤ L*dist x y)
    (hn : ∃ k, k ∉ E) :
    (rho (C '' E) (C h)).toReal ≤ L*(rho E h).toReal := by
  have hn' : ∃ k, k ∉ C '' E := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨C k,fun ⟨x,hx,he⟩ => hk (C.injective he ▸ hx)⟩
  have hi : ∀ x y, dist x y ≤ L*dist (C.symm x) (C.symm y) := by
    intro x y
    simpa using hd (C.symm x) (C.symm y)
  have hh := rho_bilipschitz_lower C.symm (C '' E) (C h) L hL hi hn'
  have he : C.symm '' (C '' E) = E := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,he⟩
      have hz' : z = x := by simpa using he
      exact hz' ▸ hz
    · intro hx; exact ⟨C x,⟨x,hx,rfl⟩,C.symm_apply_apply x⟩
  rw [he,C.symm_apply_apply] at hh
  have hh' := (div_le_iff₀ hL).mp hh
  linarith

theorem stable_pullback_inclusion {H H' A : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] (B : H → H') (D : H → A) (D' : H' → A)
    (hc : Continuous B) (hD : ∀ h, D' (B h) = D h) (a : A) :
    B ⁻¹' stableRegion D' a ⊆ stableRegion D a := by
  apply interior_maximal
  · rw [choice_pullback B D D' hD a]
    exact Set.preimage_mono interior_subset
  · exact isOpen_interior.preimage hc

theorem attainable_transport {Θ Θ' H H' : Type*}
    (g : Θ ≃ Θ') (C : H ≃ H') (Φ : Θ → H) (Φ' : Θ' → H')
    (E : Set H) (he : ∀ θ, Φ' (g θ) = C (Φ θ)) :
    attainable Φ E ↔ attainable Φ' (C '' E) := by
  constructor
  · rintro ⟨θ,hθ⟩
    exact ⟨g θ,⟨Φ θ,hθ,(he θ).symm⟩⟩
  · rintro ⟨θ',x,hx,he'⟩
    let θ := g.symm θ'
    have hh : C (Φ θ) = C x := by
      rw [← he θ,g.apply_symm_apply]
      exact he'.symm
    exact ⟨θ,(C.injective hh).symm ▸ hx⟩

def correctRegion {H A : Type*} (D : H → A) (B : Set A) : Set H :=
  D ⁻¹' B

def strictCorrectRegion {H A : Type*} (s : H → A → ℝ) (B : Set A) : Set H :=
  ⋃ a : B, strictRegion s a.1

theorem correct_union {H A : Type*} (D : H → A) (B : Set A) :
    correctRegion D B = ⋃ a : B, choiceRegion D a.1 := by
  ext h
  simp only [correctRegion,Set.mem_preimage,Set.mem_iUnion,choiceRegion,Set.mem_setOf_eq,Subtype.exists]
  constructor
  · intro hh; exact ⟨D h,hh,rfl⟩
  · rintro ⟨a,ha,he⟩; simpa [he] using ha

theorem strictCorrect_stable {H A : Type*} [TopologicalSpace H] [Finite A]
    (D : H → A) (s : H → A → ℝ) (B : Set A) (hg : Greedy D s)
    (hc : ∀ a, Continuous (fun h => s h a)) :
    strictCorrectRegion s B ⊆ ⋃ a : B, stableRegion D a.1 := by
  intro h hh
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hh
  exact Set.mem_iUnion.mpr ⟨a,strict_stable D s a.1 hg hc ha⟩

theorem stableCorrect_inclusion {H A : Type*} [TopologicalSpace H]
    (D : H → A) (B : Set A) :
    (⋃ a : B, stableRegion D a.1) ⊆ interior (correctRegion D B) := by
  intro h hh
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hh
  have hs : choiceRegion D a.1 ⊆ correctRegion D B := by
    intro x hx
    change D x = a.1 at hx
    change D x ∈ B
    rw [hx]; exact a.2
  exact interior_mono hs ha

theorem correct_measurable {H A : Type*} [MeasurableSpace H] [Finite A]
    (D : H → A) (B : Set A) (hm : ∀ a, MeasurableSet (choiceRegion D a)) :
    MeasurableSet (correctRegion D B) := by
  rw [correct_union]
  exact MeasurableSet.iUnion (fun a => hm a.1)

theorem event_complement {Ω H : Type*} (Ψ : Ω → H) (E : Set H) :
    Ψ ⁻¹' Eᶜ = (Ψ ⁻¹' E)ᶜ := rfl

theorem event_measurable {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (Ψ : Ω → H) (E : Set H) (hm : Measurable Ψ) (he : MeasurableSet E) :
    MeasurableSet (Ψ ⁻¹' E) := hm he

theorem stable_event_inclusion {Ω H : Type*} [TopologicalSpace Ω] [TopologicalSpace H]
    (Ψ : Ω → H) (E : Set H) (hc : Continuous Ψ) :
    Ψ ⁻¹' interior E ⊆ interior (Ψ ⁻¹' E) :=
  interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage hc)

def allowedMass {H A : Type*} [Fintype A] [DecidableEq A] (K : H → A → ℝ)
    (h : H) (B : Finset A) : ℝ := ∑ a ∈ B, K h a

theorem allowedMass_bounds {H A : Type*} [Fintype A] [DecidableEq A]
    (K : H → A → ℝ) (hK : Kernel K) (h : H) (B : Finset A) :
    0 ≤ allowedMass K h B ∧ allowedMass K h B ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => (hK h).1 a)
  · unfold allowedMass
    rw [← (hK h).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => (hK h).1 a)

theorem pointKernel_allowed {H A : Type*} [Fintype A] [DecidableEq A]
    (D : H → A) (h : H) (B : Finset A) :
    allowedMass (pointKernel D) h B = if D h ∈ B then 1 else 0 := by
  unfold allowedMass pointKernel
  simp [eq_comm]

end LTIntRelease.LTabs.A07
